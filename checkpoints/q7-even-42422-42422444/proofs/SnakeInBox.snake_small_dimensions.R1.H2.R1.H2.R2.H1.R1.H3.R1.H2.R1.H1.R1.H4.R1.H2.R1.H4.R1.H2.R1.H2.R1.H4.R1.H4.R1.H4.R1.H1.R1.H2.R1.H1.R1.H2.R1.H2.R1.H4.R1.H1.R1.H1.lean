import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s37866 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227973) (lf 90117) (lf 90117)) (node (lf 12148121769) (lf 126458199326806) (lf 12148121769) (lf 12148121769)) (node (lf 1035941177349128326) (lf 8634103152771341254720) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61029942616103) (lf 8781541973183208931348) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 92368641532036) (lf 3473785) (lf 92368641532036) (lf 92368641532036)) (node (lf 1417261) (lf 9371864809538799108124) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 8634085144969901506636) (lf 7449731143) (lf 7449731143)) (node (lf 1630361895557480490) (lf 8781559997477323096102) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 11879587985) (lf 116557561364552) (lf 11879587985) (lf 11879587985)) (node (lf 1466419) (lf 8634085125178692206632) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 9150666049822886068324) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175194289) (lf 8560262138778398425162) (lf 16175194289) (lf 16175194289))) (node (node (lf 88521223348365) (lf 105565196386356) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819325087) (lf 8855473082258443518004) (lf 12819325087) (lf 12819325087)) (node (lf 12913288357932668928030) (lf 6124985642184786214924) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3178773))) (node (node (node (lf 1138823) (lf 3293521) (lf 1138823) (lf 1138823)) (node (lf 56628003282983) (lf 128658296356966) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535120437257) (lf 1144026463994478664) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407143297191) (lf 6272613645666841002010) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112710479126669) (lf 11543830572) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449485359) (lf 8855446047466539712540) (lf 7449485359) (lf 7449485359)) (node (lf 62127843434569) (lf 9372062994310682837068) (lf 62127843434569) (lf 62127843434569)) (node (lf 1974445) (lf 8191264189316566958122) (lf 1974445) (lf 1974445))) (node (node (lf 14161240211) (lf 1117009265149542484) (lf 14161240211) (lf 14161240211)) (node (lf 12819259559) (lf 8412553061706957799468) (lf 12819259559) (lf 12819259559)) (node (lf 972895731106496662) (lf 7453160220494521352200) (lf 972895731106496662) (lf 972895731106496662)) (lf 1728691)) (node (node (lf 6375858207) (lf 117660227125306) (lf 6375858207) (lf 6375858207)) (node (lf 12953452704) (lf 7896125300132025040954) (lf 12953452704) (lf 12953452704)) (node (lf 17114587295) (lf 7969687071156861091852) (lf 17114587295) (lf 17114587295)) (lf 3211553))) (node (node (node (lf 4630618117) (lf 3539301) (lf 4630618117) (lf 4630618117)) (node (lf 57727649128487) (lf 810733699665920028) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893214411) (lf 1053965465221333064) (lf 13893214411) (lf 13893214411)) (node (lf 57731273269289) (lf 7453232291282698944544) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1187975) (lf 15033491552) (lf 1187975) (lf 1187975)) (node (lf 16040583343) (lf 7084387486198430908456) (lf 16040583343) (lf 16040583343)) (node (lf 132506252353681) (lf 8634112170965712289876) (lf 132506252353681) (lf 132506252353681)) (node (lf 110621361574202983892762670) (lf 8560199074089963962416) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 954862087049461892) (lf 125354795368476) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 34638576050203) (lf 8265105209906579554348) (lf 34638576050203) (lf 34638576050203)) (node (lf 136904298930391) (lf 8560054936911655288840) (lf 136904298930391) (lf 136904298930391)) (lf 69826975227999)) (node (node (lf 87046201075363972919820304) (lf 131954281152576) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8338874188302428700867) (lf 9371972912422530613306) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709958062240) (lf 8781541968785162420236) (lf 123709958062240) (lf 123709958062240)) (lf 3391789))) (node (node (node (lf 1237127) (lf 3309935) (lf 1237127) (lf 1237127)) (node (lf 15637749897) (lf 954848888547246108) (lf 15637749897) (lf 15637749897)) (node (lf 14027432139) (lf 1117024657037197384) (lf 14027432139) (lf 14027432139)) (node (lf 136905372803303) (lf 7453250308979743342630) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 2214731789) (lf 1116978478823964700) (lf 2214731789) (lf 2214731789)) (node (lf 132503030849705) (lf 1053934678895558696) (lf 132503030849705) (lf 132503030849705)) (node (lf 1728707) (lf 9371981935014948159574) (lf 1728707) (lf 1728707)) (node (lf 9372026984762366017710) (lf 7969885260326791331908) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10404224882845061103626) (lf 128654135607336) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 69823216705583) (lf 1144013269854912564) (lf 69823216705583) (lf 69823216705583)) (node (lf 122059885199514) (lf 8191246156226359771144) (lf 122059885199514) (lf 122059885199514)) (lf 3178761)) (node (node (lf 1335331) (lf 125358016593996) (lf 1335331) (lf 1335331)) (node (lf 1026937276495052932) (lf 8855355995265201438784) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15772442787) (lf 6272613642368306118676) (lf 15772442787) (lf 15772442787)) (lf 3227961)))) (node (node (node (node (lf 155659) (lf 3260743) (lf 155659) (lf 155659)) (node (lf 15369412777) (lf 139652339056726) (lf 15369412777) (lf 15369412777)) (node (lf 44535120453701) (lf 8855473088855513284672) (lf 44535120453701) (lf 44535120453701)) (node (lf 108203214782563847118798886) (lf 8781623037976501747732) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 352267) (lf 3416479) (lf 352267) (lf 352267)) (node (lf 164929965760524) (lf 8634031075386093895708) (lf 164929965760524) (lf 164929965760524)) (node (lf 14966989007) (lf 8486529206778466173004) (lf 14966989007) (lf 14966989007)) (node (lf 15772246187) (lf 8560262118987189125158) (lf 15772246187) (lf 15772246187))) (node (node (lf 1204243) (lf 126453166161992) (lf 1204243) (lf 1204243)) (node (lf 12148170915) (lf 8486529186987256873000) (lf 12148170915) (lf 12148170915)) (node (lf 122610110882003) (lf 9372063008604333998182) (lf 122610110882003) (lf 122610110882003)) (node (lf 16175145169) (lf 8781695128555888640080) (lf 16175145169) (lf 16175145169))) (node (node (lf 86321998758028) (lf 117659824472116) (lf 86321998758028) (lf 86321998758028)) (node (lf 9371810785588751483038) (lf 864793387868880954) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15101321423) (lf 7231790286609372577804) (lf 15101321423) (lf 15101321423)) (lf 3211543))) (node (node (node (lf 1204363) (lf 3359063) (lf 1204363) (lf 1204363)) (node (lf 10847144907794660253702) (lf 131957099724906) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 57730333810761) (lf 1035944469373550664) (lf 57730333810761) (lf 57730333810761)) (node (lf 1071984270166769830) (lf 7453232287984164061210) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 7527046286980775231620) (lf 12483387450) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228243495) (lf 8634103132980131954716) (lf 4228243495) (lf 4228243495)) (node (lf 62128917192781) (lf 8634040113371674230868) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080992568731861164) (lf 8781587021274110623786) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 10182836931262867980292) (lf 1053968765970890854) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12752142502) (lf 9150449846254446313516) (lf 12752142502) (lf 12752142502)) (node (lf 53332287348821) (lf 6272640657369000624136) (lf 53332287348821) (lf 53332287348821)) (lf 8121147479)) (node (node (lf 14966595743) (lf 128655343566906) (lf 14966595743) (lf 14966595743)) (node (lf 5033746499) (lf 8633995063081749282874) (lf 5033746499) (lf 5033746499)) (node (lf 1843297) (lf 7969714092754625363980) (lf 1843297) (lf 1843297)) (lf 3162407))) (node (node (node (lf 13221568645) (lf 3457383) (lf 13221568645) (lf 13221568645)) (node (lf 3288670217) (lf 9150395794262824747036) (lf 3288670217) (lf 3288670217)) (node (lf 13893198019) (lf 1035953265466703944) (lf 13893198019) (lf 13893198019)) (node (lf 66527500738633) (lf 7453367399271520305184) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1302667) (lf 15436144742) (lf 1302667) (lf 1302667)) (node (lf 35737416605737) (lf 864783492264230952) (lf 35737416605737) (lf 35737416605737)) (node (lf 8855446076609906966672) (lf 8855491114249139077204) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507192058063) (lf 8781587024572645507120) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10256777031044682629126) (lf 136349911810076) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1414162721943142426) (lf 9150666019036560490540) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1117015867454570708) (lf 7674638242969750470664) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 1720444884563509310)) (node (node (lf 123705863954589) (lf 14227767368) (lf 123705863954589) (lf 123705863954589)) (node (lf 55530505183301) (lf 9372062984415078187066) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859683) (lf 8560199054298754662412) (lf 1859683) (lf 1859683)) (lf 3211569))) (node (node (node (lf 40134926016521) (lf 3441009) (lf 40134926016521) (lf 40134926016521)) (node (lf 32438747504683) (lf 1035913683047874588) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027432077) (lf 8412670172889455689804) (lf 14027432077) (lf 14027432077)) (node (lf 136904835899561) (lf 8560081975002093977638) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 3288473609) (lf 954855489308098600) (lf 3288473609) (lf 3288473609)) (node (lf 106114751766673) (lf 7822338313941447966760) (lf 106114751766673) (lf 106114751766673)) (node (lf 12544182333624451366932) (lf 9150621011627589025888) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 9372022478413690945710) (lf 7969930296323065118788) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 12550660251) (lf 98967589650476) (lf 12550660251) (lf 12550660251)) (node (lf 11732696719620923834398) (lf 9150503893848021368884) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 696397) (lf 8560199052099731406856) (lf 696397) (lf 696397)) (lf 3293449)) (node (node (lf 1466531) (lf 136353133035596) (lf 1466531) (lf 1466531)) (node (lf 56630151028807) (lf 8265096213702441074752) (lf 56630151028807) (lf 56630151028807)) (node (lf 195720049893474) (lf 7453232284685629177876) (lf 195720049893474) (lf 195720049893474)) (lf 3391803)))) (node (node (node (node (lf 548883) (lf 3162443) (lf 548883) (lf 548883)) (node (lf 15369412741) (lf 131956428636256) (lf 15369412741) (lf 15369412741)) (node (lf 48933703852103) (lf 9372062987713613070400) (lf 48933703852103) (lf 48933703852103)) (node (lf 128108608643271) (lf 7453250300183650320406) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1400971) (lf 3441023) (lf 1400971) (lf 1400971)) (node (lf 11879686285) (lf 8265105201110486532124) (lf 11879686285) (lf 11879686285)) (node (lf 16040714443) (lf 8634112166567665778764) (lf 16040714443) (lf 16040714443)) (node (lf 129207851638955) (lf 7453367404769078444074) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10134659219) (lf 139647305891912) (lf 10134659219) (lf 10134659219)) (node (lf 1466515) (lf 9150620980841263448104) (lf 1466515) (lf 1466515)) (node (lf 122610110881943) (lf 5460866824533992112136) (lf 122610110881943) (lf 122610110881943)) (lf 1085498367650955440)) (node (node (lf 2214846487) (lf 128654940913716) (lf 2214846487) (lf 2214846487)) (node (lf 35738356162593) (lf 918836583665827898) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202833862871) (lf 7969660049559096819724) (lf 140202833862871) (lf 140202833862871)) (lf 3326231))) (node (node (node (lf 1597587) (lf 3342687) (lf 1597587) (lf 1597587)) (node (lf 127005338443943) (lf 139654083887216) (lf 127005338443943) (lf 127005338443943)) (node (lf 99135754527527676485877828) (lf 1144030862041055304) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66527500755045) (lf 7453367395972985421850) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 647185) (lf 1105992) (lf 647185) (lf 647185)) (node (lf 11879702695) (lf 8634112140179386712092) (lf 11879702695) (lf 11879702695)) (node (lf 101553901283135817486237712) (lf 8634085149367948017748) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 69826572574823) (lf 7453367408067613327408) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 117110136283283) (lf 98966515908636) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362510377) (lf 1116987273641525292) (lf 4362510377) (lf 4362510377)) (node (lf 66526963769431) (lf 7453232278088559411208) (lf 66526963769431) (lf 66526963769431)) (lf 2039929)) (node (node (lf 12819095703) (lf 12885491776) (lf 12819095703) (lf 12819095703)) (node (lf 13624713411) (lf 8265105217603160948794) (lf 13624713411) (lf 13624713411)) (node (lf 53332689952801) (lf 8560054939110678544396) (lf 53332689952801) (lf 53332689952801)) (lf 3309863))) (node (node (node (lf 1220741) (lf 3359083) (lf 1220741) (lf 1220741)) (node (lf 11879653543) (lf 9150422815860589019164) (lf 11879653543) (lf 11879653543)) (node (lf 1679437) (lf 1144039658134208584) (lf 1679437) (lf 1679437)) (node (lf 66528037642281) (lf 7969903254934091546656) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1433735) (lf 16107266160) (lf 1433735) (lf 1433735)) (node (lf 91880723694654925561987088) (lf 8486367057400671240232) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5839167571) (lf 9372026969911710318676) (lf 5839167571) (lf 5839167571)) (node (lf 140203773485287) (lf 7453367415764194721854) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10671546515) (lf 105564391079976) (lf 10671546515) (lf 10671546515)) (node (lf 104466155454634) (lf 8412580087702768582708) (lf 104466155454634) (lf 104466155454634)) (node (lf 14967005387) (lf 7453367386077380771848) (lf 14967005387) (lf 14967005387)) (lf 17114579134)) (node (node (lf 123708011454621) (lf 15435874376) (lf 123708011454621) (lf 123708011454621)) (node (lf 117111747289283) (lf 1008911876090298432) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504023779) (lf 8560262104693537964044) (lf 15504023779) (lf 15504023779)) (lf 3326257))) (node (node (node (lf 9740205152082650513412) (lf 3391859) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 90068884532267570048622602) (lf 7822338307344378200092) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436465227) (lf 9150539935839179931724) (lf 5436465227) (lf 5436465227)) (node (lf 1080992019110461608) (lf 7674728331454972461094) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 5436219409) (lf 1053934681110429736) (lf 5436219409) (lf 5436219409)) (node (lf 132503030800529) (lf 9150503887250951602216) (lf 132503030800529) (lf 132503030800529)) (node (lf 119311307415701) (lf 9372063005305799114848) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856716849) (lf 7674755370644922777670) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 18143888236565) (lf 116559775957036) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691405471) (lf 9371900851529957670964) (lf 106115691405471) (lf 106115691405471)) (node (lf 1826911) (lf 8560226073697495678984) (lf 1826911) (lf 1826911)) (lf 3244301)) (node (node (lf 15235080355) (lf 125358553464916) (lf 15235080355) (lf 15235080355)) (node (lf 98531217785703672605851654) (lf 9150539929242110165056) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241507) (lf 7453277320681902964756) (lf 15638241507) (lf 15638241507)) (lf 3244351)))) (node (node (node (node (lf 1138821) (lf 3342667) (lf 1138821) (lf 1138821)) (node (lf 1026919682362589316) (lf 128658162139236) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 48933166964745) (lf 1026932871938015304) (lf 48933166964745) (lf 48933166964745)) (node (lf 128108608413863) (lf 7674755344256643710998) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 80999653353768227677749252) (lf 10470121500) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 9150548916650155622428) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 8855491109851092566092) (lf 1712209) (lf 1712209)) (node (lf 1925325) (lf 7674737340853250474026) (lf 1925325) (lf 1925325))) (node (node (lf 10403111059) (lf 1053954472319729740) (lf 10403111059) (lf 10403111059)) (node (lf 3557187605) (lf 8412526040109193527340) (lf 3557187605) (lf 3557187605)) (node (lf 118211661586583) (lf 7453151213295266594824) (lf 118211661586583) (lf 118211661586583)) (lf 811059)) (node (node (lf 4228112411) (lf 105565599039546) (lf 4228112411) (lf 4228112411)) (node (lf 106115624206496) (lf 1035930175722291258) (lf 106115624206496) (lf 106115624206496)) (node (lf 14967038159) (lf 7453160222693544607756) (lf 14967038159) (lf 14967038159)) (lf 3277083))) (node (node (node (lf 872488965) (lf 3391845) (lf 872488965) (lf 872488965)) (node (lf 8486285992611741450374) (lf 7527028272577902870556) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12175202411205714526218) (lf 1117010363385823304) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 62129454243913) (lf 8191264180520473935898) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 647199) (lf 14228185172) (lf 647199) (lf 647199)) (node (lf 12819226795) (lf 9372026939125384740892) (lf 12819226795) (lf 12819226795)) (node (lf 132506252353743) (lf 8486529211176512684116) (lf 132506252353743) (lf 132506252353743)) (node (lf 110621361578709332567834670) (lf 7674737344151785357360) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 117110136283269) (lf 112160655638556) (lf 117110136283269) (lf 117110136283269)) (node (lf 171528109326376) (lf 9371864818334892130348) (lf 171528109326376) (lf 171528109326376)) (node (lf 66526426865737) (lf 8781397851398063046664) (lf 66526426865737) (lf 66526426865737)) (lf 2040040)) (node (node (lf 53328528777233) (lf 123158187999296) (lf 53328528777233) (lf 53328528777233)) (node (lf 14161600707) (lf 9150593969139103825978) (lf 14161600707) (lf 14161600707)) (node (lf 123710025179297) (lf 7674728317161321299980) (lf 123710025179297) (lf 123710025179297)) (lf 3244331))) (node (node (node (lf 188423) (lf 3162479) (lf 188423) (lf 188423)) (node (lf 128104984289447) (lf 7822284264148849655836) (lf 128104984289447) (lf 128104984289447)) (node (lf 42336231399437) (lf 1144040757645852744) (lf 42336231399437) (lf 42336231399437)) (node (lf 108807751488355205487591464) (lf 8781587015776552484896) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1695919) (lf 17046790270) (lf 1695919) (lf 1695919)) (node (lf 91882494649641645356941328) (lf 963862685005971496) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 14295916691) (lf 9371954913417183887446) (lf 14295916691) (lf 14295916691)) (node (lf 140203773485231) (lf 8191264200311683235902) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1269787) (lf 117659019165736) (lf 1269787) (lf 1269787)) (node (lf 855786745484361882) (lf 1008905279020531764) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14899888330) (lf 8781532959386884407304) (lf 14899888330) (lf 14899888330)) (lf 3195139)) (node (node (lf 1008911880453079196) (lf 17046683720) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 125908377182341) (lf 7822338327135587500096) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772475619) (lf 6272586620770541846548) (lf 15772475619) (lf 15772475619)) (lf 3473717))) (node (node (node (lf 79174032212100) (lf 3375481) (lf 79174032212100) (lf 79174032212100)) (node (lf 8633859947400709554314) (lf 8486421093999130017820) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5302214727) (lf 8855401037858544992332) (lf 5302214727) (lf 5302214727)) (node (lf 1925227) (lf 7674755353052736733222) (lf 1925227) (lf 1925227))) (node (node (lf 14026940557) (lf 864793392365174842) (lf 14026940557) (lf 14026940557)) (node (lf 8855234388183685070992) (lf 8412670153098246389800) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 117112082825364) (lf 9371981942711529554020) (lf 117112082825364) (lf 117112082825364)) (node (lf 1657386792661942320) (lf 8781587036667273412678) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 18143888187405) (lf 126455380754476) (lf 18143888187405) (lf 18143888187405)) (node (lf 17114341567) (lf 9150593965840568942644) (lf 17114341567) (lf 17114341567)) (node (lf 69825498701855) (lf 8781695088973470040072) (lf 69825498701855) (lf 69825498701855)) (lf 3244303)) (node (node (lf 12148088995) (lf 136353669906516) (lf 12148088995) (lf 12148088995)) (node (lf 127007486173379) (lf 8634085138372831739968) (lf 127007486173379) (lf 127007486173379)) (node (lf 15638241477) (lf 7453367392674450538516) (lf 15638241477) (lf 15638241477)) (lf 3408193))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 155653) (lf 155653)) (node (lf 11611218053) (lf 128657222615126) (lf 11611218053) (lf 11611218053)) (node (lf 1035945575395639430) (lf 8855464081656258527296) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 57731273252903) (lf 7674755343157132083220) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1138699) (lf 3506553) (lf 1138699) (lf 1138699)) (node (lf 26941055131661) (lf 8265096193911231774748) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 8855446073854818779212) (lf 7449862223) (lf 7449862223)) (node (lf 16040943819) (lf 8191291208715307974694) (lf 16040943819) (lf 16040943819))) (node (node (lf 14027071633) (lf 123154631229512) (lf 14027071633) (lf 14027071633)) (node (lf 3959857203) (lf 8855446054063609479208) (lf 3959857203) (lf 3959857203)) (node (lf 52232641372183) (lf 9372026978707803340900) (lf 52232641372183) (lf 52232641372183)) (node (lf 132507192074449) (lf 8560262142076933308496) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 720662262378037388) (lf 12080185396) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 17114325179) (lf 9371981916323250487348) (lf 17114325179) (lf 17114325179)) (node (lf 105785658228184424395685918) (lf 6272559594774731063308) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3195157))) (node (node (node (lf 1204359) (lf 3342673) (lf 1204359) (lf 1204359)) (node (lf 10846892702916925472774) (lf 131956831289446) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 57730333745221) (lf 963886874261880904) (lf 57730333745221) (lf 57730333745221)) (node (lf 1071984270166999238) (lf 7305631313796454940698) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 6346382602072256233604) (lf 11543863340) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 9150593952646429409308) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192783) (lf 8265105231896812109908) (lf 62128917192783) (lf 62128917192783)) (node (lf 1876173) (lf 8560199070791429079082) (lf 1876173) (lf 1876173))) (node (node (lf 7748434236364146507923) (lf 1008923970718318599) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819259543) (lf 9150422824656682041388) (lf 12819259543) (lf 12819259543)) (node (lf 999917878962077846) (lf 8191029983444245594120) (lf 999917878962077846) (lf 999917878962077846)) (lf 15168323762)) (node (node (lf 10805829787) (lf 123157785346106) (lf 10805829787) (lf 10805829787)) (node (lf 1597507) (lf 8265060181606887161914) (lf 1597507) (lf 1597507)) (node (lf 140202699579599) (lf 6272613637970259607564) (lf 140202699579599) (lf 140202699579599)) (lf 3244321))) (node (node (node (lf 9463472261) (lf 3359079) (lf 9463472261) (lf 9463472261)) (node (lf 2751782921) (lf 7527082315773431414812) (lf 2751782921) (lf 2751782921)) (node (lf 13758980291) (lf 1080987063388209224) (lf 13758980291) (lf 13758980291)) (node (lf 66528037642341) (lf 7453250305681208459296) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1302673) (lf 15033524320) (lf 1302673) (lf 1302673)) (node (lf 8781505959783715651750) (lf 8264979106917989695528) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1080987069898670284) (lf 8855473099850629562452) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132507192090855) (lf 8781560002974881234992) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 954862087519248516) (lf 126454307012636) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 32439015923739) (lf 9150611975841031946284) (lf 32439015923739) (lf 32439015923739)) (node (lf 136904298930389) (lf 8781415865796572561416) (lf 136904298930389) (lf 136904298930389)) (lf 69826438225983)) (node (node (lf 10625756967207516225552) (lf 136352327729216) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1613893) (lf 9150620990736868098106) (lf 1613893) (lf 1613893)) (node (lf 123709957996704) (lf 7674755338759085572108) (lf 123709957996704) (lf 123709957996704)) (lf 3440941))) (node (node (node (lf 1368199) (lf 3342703) (lf 1368199) (lf 1368199)) (node (lf 128104984289417) (lf 963856087936204828) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912724082829) (lf 1144046255204073544) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789404841) (lf 8560054953404329705510) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 3288473613) (lf 1144000076588236828) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607919) (lf 1080956277062434856) (lf 132504104607919) (lf 132504104607919)) (node (lf 1728659) (lf 9150666042126304673878) (lf 1728659) (lf 1728659)) (node (lf 8855513644349823500462) (lf 8560181070686570725444) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10671595675) (lf 131952670539816) (lf 10671595675) (lf 10671595675)) (node (lf 11732417495893935505438) (lf 7822338320538517733428) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 794709) (lf 8560181037701221892104) (lf 794709) (lf 794709)) (lf 3211529)) (node (node (lf 2886000675) (lf 126457528238156) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172895966150788) (lf 9150503900445091135552) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8634112179769926238370) (lf 7305631310497920057364) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3277113)))) (node (node (node (node (lf 286731) (lf 3293511) (lf 286731) (lf 286731)) (node (lf 15369314437) (lf 125359358771296) (lf 15369314437) (lf 15369314437)) (node (lf 48933166964805) (lf 9150620994035402981440) (lf 48933166964805) (lf 48933166964805)) (node (lf 108203214755541699262988326) (lf 7453178242589612261398) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 614411) (lf 3359103) (lf 614411) (lf 614411)) (node (lf 11879686315) (lf 8855392004271011168284) (lf 11879686315) (lf 11879686315)) (node (lf 16040730831) (lf 8634103159368411021388) (lf 16040730831) (lf 16040730831)) (node (lf 131407411962059) (lf 8781695105466144456742) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1543675923) (lf 128652189450312) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 8855464068462118993960) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748167) (lf 9150666053121420951658) (lf 119311441748167) (lf 119311441748167)) (node (lf 16175145137) (lf 8781695132953935151192) (lf 16175145137) (lf 16175145137))) (node (node (lf 87971467526284) (lf 123157382692916) (lf 87971467526284) (lf 87971467526284)) (node (lf 1581121) (lf 7822284280641524072506) (lf 1581121) (lf 1581121)) (node (lf 17114603743) (lf 7305577262904345001996) (lf 17114603743) (lf 17114603743)) (lf 3227927))) (node (node (node (lf 1335435) (lf 3178845) (lf 1335435) (lf 1335435)) (node (lf 10847144907794593103878) (lf 136355146301546) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933703852041) (lf 1053958868151468104) (lf 48933703852041) (lf 48933703852041)) (node (lf 1071983720075411622) (lf 7453250302382673575962) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 139275) (lf 12886007872) (lf 139275) (lf 139275)) (node (lf 7449468967) (lf 8855464061865049227292) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192777) (lf 9150548947436481200212) (lf 62128917192777) (lf 62128917192777)) (node (lf 1957999) (lf 8560262121186212380714) (lf 1957999) (lf 1957999))) (node (node (lf 10182981046450943836164) (lf 1080992562758418538) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12752142486) (lf 954857684640268332) (lf 12752142486) (lf 12752142486)) (node (lf 48934106603593) (lf 6494001586253917896712) (lf 48934106603593) (lf 48934106603593)) (lf 8523800679)) (node (node (lf 10671579287) (lf 131953878499386) (lf 10671579287) (lf 10671579287)) (node (lf 5570617411) (lf 9150503897146556252218) (lf 5570617411) (lf 5570617411)) (node (lf 6510338129) (lf 7453232280287582666764) (lf 6510338129) (lf 6510338129)) (lf 3211559))) (node (node (node (lf 10000375941) (lf 3228009) (lf 10000375941) (lf 10000375941)) (node (lf 7046832169) (lf 7084387479601361141788) (lf 7046832169) (lf 7046832169)) (node (lf 15772278987) (lf 1053967664244621384) (lf 15772278987) (lf 15772278987)) (node (lf 66527500738601) (lf 7453376406470775062560) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1433739) (lf 15436177510) (lf 1433739) (lf 1433739)) (node (lf 62125695672361) (lf 7822284270745919422504) (lf 62125695672361) (lf 62125695672361)) (node (lf 1080987069898670224) (lf 9150639019429028773972) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507192058031) (lf 8560262124484747264048) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1252047976952643590) (lf 139648446742556) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 105015911276715) (lf 9372062976718496792620) (lf 105015911276715) (lf 105015911276715)) (node (lf 136354006221012) (lf 8560081958509419560968) (lf 136354006221012) (lf 136354006221012)) (lf 140203773386943)) (node (node (lf 123708011454623) (lf 14362001480) (lf 123708011454623) (lf 123708011454623)) (node (lf 55531042054213) (lf 918839882200711232) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040483) (lf 8781559983183671934988) (lf 6913040483) (lf 6913040483)) (lf 3244337))) (node (node (node (lf 9740061023700435124228) (lf 3457393) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 58827026571307) (lf 1053928081825792028) (lf 58827026571307) (lf 58827026571307)) (node (lf 13758931085) (lf 8486457149184428113996) (lf 13758931085) (lf 13758931085)) (node (lf 136905372803241) (lf 7453340380972290916390) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 5435957257) (lf 963862688294420520) (lf 5435957257) (lf 5435957257)) (node (lf 132504104607917) (lf 8265060171711282511912) (lf 132504104607917) (lf 132504104607917)) (node (lf 119311307530437) (lf 9371981940512506298464) (lf 119311307530437) (lf 119311307530437)) (node (lf 1974385) (lf 8560226106682844512324) (lf 1974385) (lf 1974385))) (node (node (lf 12550627475) (lf 105564659515436) (lf 12550627475) (lf 12550627475)) (node (lf 11732696719070832476190) (lf 9371864822732938641460) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 696349) (lf 8781559980984648679432) (lf 696349) (lf 696349)) (lf 3326217)) (node (node (lf 1859747) (lf 139651667968076) (lf 1859747) (lf 1859747)) (node (lf 56630687899719) (lf 8486457142587358347328) (lf 56630687899719) (lf 56630687899719)) (node (lf 195719848542276) (lf 8560036929110215540756) (lf 195719848542276) (lf 195719848542276)) (lf 3473723)))) (node (node (node (node (lf 548899) (lf 3195211) (lf 548899) (lf 548899)) (node (lf 810742502202294404) (lf 136354475212896) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 57729796874311) (lf 954875276826345544) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108608643239) (lf 7453277321781414592534) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1663115) (lf 3473791) (lf 1663115) (lf 1663115)) (node (lf 1450157) (lf 8412679153700431380508) (lf 1450157) (lf 1450157)) (node (lf 14966972615) (lf 8855473095452583051340) (lf 14966972615) (lf 14966972615)) (node (lf 1071985919098699946) (lf 7674728333653995716650) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10403094675) (lf 954875280517398604) (lf 10403094675) (lf 10403094675)) (node (lf 12550824099) (lf 9150638995239772962856) (lf 12550824099) (lf 12550824099)) (node (lf 119311441649815) (lf 7453115184498247565320) (lf 119311441649815) (lf 119311441649815)) (lf 974947)) (node (node (lf 4228128799) (lf 131953475846196) (lf 4228128799) (lf 4228128799)) (node (lf 4362477601) (lf 954865381221662778) (lf 4362477601) (lf 4362477601)) (node (lf 123710025162911) (lf 8191020978444014092300) (lf 123710025162911) (lf 123710025162911)) (lf 3162395))) (node (node (node (lf 1597603) (lf 3490145) (lf 1597603) (lf 1597603)) (node (lf 15503532199) (lf 139654620758136) (lf 15503532199) (lf 15503532199)) (node (lf 99135754527523827993837576) (lf 1008923970718318664) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 57731273498697) (lf 7453376403172240179226) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 253963) (lf 1138760) (lf 253963) (lf 253963)) (node (lf 12819243183) (lf 9150620974244193681436) (lf 12819243183) (lf 12819243183)) (node (lf 101553901350691461298487312) (lf 8855446078252865290324) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 69826438324327) (lf 7674728336952530599984) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 99516339626117) (lf 102265050841116) (lf 99516339626117) (lf 99516339626117)) (node (lf 8120705077) (lf 8412634126500250615852) (lf 8120705077) (lf 8120705077)) (node (lf 66526426882121) (lf 7674593206973476683784) (lf 66526426882121) (lf 66526426882121)) (lf 8121032793)) (node (node (lf 14966579351) (lf 112163071557696) (lf 14966579351) (lf 14966579351)) (node (lf 14161584323) (lf 8486466146488078221370) (lf 14161584323) (lf 14161584323)) (node (lf 53332287299617) (lf 7453277316283856453644) (lf 53332287299617) (lf 53332287299617)) (lf 3326247))) (node (node (node (lf 13221666949) (lf 3391851) (lf 13221666949) (lf 13221666949)) (node (lf 11342766217) (lf 9371783744745506291740) (lf 11342766217) (lf 11342766217)) (node (lf 44535388921925) (lf 1053968763756265544) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129453998121) (lf 8191264183819008819232) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1695879) (lf 16644104312) (lf 1695879) (lf 1695879)) (node (lf 91882494649641645491191848) (lf 9150449844055423057960) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 14430150867) (lf 9372062998708729348180) (lf 14430150867) (lf 14430150867)) (node (lf 131407411994831) (lf 7453376422963449479230) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14429642899) (lf 11274879016) (lf 14429642899) (lf 14429642899)) (node (lf 104466155454618) (lf 9150449850652492824628) (lf 104466155454618) (lf 104466155454618)) (node (lf 14967005339) (lf 7674728314962298044424) (lf 14967005339) (lf 14967005339)) (lf 140203706269886)) (node (node (lf 123708011454609) (lf 15704342600) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377182403) (lf 1026926274868215872) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772459235) (lf 8781695091172493295628) (lf 15772459235) (lf 15772459235)) (lf 3375413))) (node (node (node (lf 9740205152083120300038) (lf 3473779) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 90068884532267569981440010) (lf 7896125283639350624284) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465223) (lf 9371900864724097204300) (lf 5436465223) (lf 5436465223)) (node (lf 1117020816129425576) (lf 7453376409769309945894) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 9731940489) (lf 1080956277062172679) (lf 9731940489) (lf 9731940489)) (node (lf 132504104607889) (lf 9371864816135868874792) (lf 132504104607889) (lf 132504104607889)) (node (lf 118761551708356) (lf 8634112179761805312100) (lf 118761551708356) (lf 118761551708356)) (node (lf 62129454063665) (lf 7969930297422576746566) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 18143888236557) (lf 117659287601196) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200686117051) (lf 8486466143189543338036) (lf 140200686117051) (lf 140200686117051)) (node (lf 53332690001999) (lf 8781587002582412951560) (lf 53332690001999) (lf 53332690001999)) (lf 3293453)) (node (node (lf 12013887651) (lf 126458065109076) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821732469624815622) (lf 8265105220901695832128) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876195) (lf 8560081965106489327636) (lf 1876195) (lf 1876195)) (lf 3277119)))) (node (node (node (node (lf 1204357) (lf 3178833) (lf 1204357) (lf 1204357)) (node (lf 1026919682631024772) (lf 131956697071716) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 57729259986953) (lf 1035940071326974024) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407143526599) (lf 8191327228716233981974) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 81000833945388945089052676) (lf 11275395112) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719403) (lf 8412724189696705167388) (lf 3288719403) (lf 3288719403)) (node (lf 44535523156041) (lf 9150639015030982262860) (lf 44535523156041) (lf 44535523156041)) (node (lf 1925293) (lf 8781541985277836836906) (lf 1925293) (lf 1925293))) (node (node (lf 12013723795) (lf 1080976070084001868) (lf 12013723795) (lf 12013723795)) (node (lf 169328347856916) (lf 9150395803058917769260) (lf 169328347856916) (lf 169328347856916)) (node (lf 122609976533143) (lf 7674512142180183867400) (lf 122609976533143) (lf 122609976533143)) (lf 1666396739890462770)) (node (node (lf 6375596059) (lf 12482838586) (lf 6375596059) (lf 6375596059)) (node (lf 12953567408) (lf 1080966172667084858) (lf 12953567408) (lf 12953567408)) (node (lf 17114587351) (lf 6272586616372495335436) (lf 17114587351) (lf 17114587351)) (lf 3293467))) (node (node (node (lf 1409359877) (lf 3424613) (lf 1409359877) (lf 1409359877)) (node (lf 1384489) (lf 7822176177757792567324) (lf 1384489) (lf 1384489)) (node (lf 99740291179273090748661770) (lf 1144031961552699464) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129454243881) (lf 8560199061995336056858) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 647215) (lf 14228217940) (lf 647215) (lf 647215)) (node (lf 16040452267) (lf 9372062967922403770396) (lf 16040452267) (lf 16040452267)) (node (lf 132506252353741) (lf 8634103163766457532500) (lf 132506252353741) (lf 132506252353741)) (node (lf 110620845065368920025317422) (lf 7674755358550294872112) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 810733704834072708) (lf 116558702215196) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1405189058732654632) (lf 8486457131592242069548) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 66526963769417) (lf 7231889363602151653384) (lf 66526963769417) (lf 66526963769417)) (lf 2040024)) (node (node (lf 53330676293661) (lf 125357211287616) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235342531) (lf 9371954898024021098554) (lf 15235342531) (lf 15235342531)) (node (lf 123710025113761) (lf 8781532961585907662860) (lf 123710025113761) (lf 123710025113761)) (lf 3260715))) (node (node (node (lf 319495) (lf 3244399) (lf 319495) (lf 319495)) (node (lf 128104447402121) (lf 8265006121918684200988) (lf 128104447402121) (lf 128104447402121)) (node (lf 5167996941) (lf 1080992560946430024) (lf 5167996941) (lf 5167996941)) (node (lf 108807751488355205353373736) (lf 8191327234213792120864) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 7600842271574581133446) (lf 85771235688476) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 97318524526761) (lf 1008898681950765096) (lf 97318524526761) (lf 97318524526761)) (node (lf 1761491) (lf 9150611998930776129622) (lf 1761491) (lf 1761491)) (node (lf 140203773452495) (lf 8781560010671462629438) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 85231410240267290920763402) (lf 123156577386536) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 1035926877187407924) (lf 1564735) (lf 1564735)) (node (lf 14899888282) (lf 7453376393276635529224) (lf 14899888282) (lf 14899888282)) (lf 3252619)) (node (node (lf 8265006124671624773776) (lf 116561923440716) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1026937276964839618) (lf 7896125303430559924288) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15504007363) (lf 7305604288900155785236) (lf 15504007363) (lf 15504007363)) (lf 3522869))) (node (node (node (lf 756683911430455428) (lf 3408249) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8633913991695816810634) (lf 8633995046589074866204) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 6375989323) (lf 9150548943038434689100) (lf 6375989323) (lf 6375989323)) (node (lf 61030076604459) (lf 7969903258232626429990) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10805715081) (lf 102263910105146) (lf 10805715081) (lf 10805715081)) (node (lf 8855301943827497320592) (lf 8634031081983163662376) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 118761551593620) (lf 8855491123045232099428) (lf 118761551593620) (lf 118761551593620)) (node (lf 1657386792259289136) (lf 8191327255104513048646) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 88521223397525) (lf 128654404042796) (lf 88521223397525) (lf 88521223397525)) (node (lf 140200686117039) (lf 9371954894725486215220) (lf 140200686117039) (lf 140200686117039)) (node (lf 69825364418639) (lf 5534689831825006821388) (lf 69825364418639) (lf 69825364418639)) (lf 3260687)) (node (node (lf 15369314467) (lf 139652204838996) (lf 15369314467) (lf 15369314467)) (node (lf 127008023044291) (lf 8855446067257749012544) (lf 127008023044291) (lf 127008023044291)) (node (lf 1876165) (lf 7674728321559367811092) (lf 1876165) (lf 1876165)) (lf 3473729))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 286725) (lf 286725)) (node (lf 15369347241) (lf 131955757547606) (lf 15369347241) (lf 15369347241)) (node (lf 1035945575865442438) (lf 9150611986836148224064) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 61029808136231) (lf 8191327227616722354196) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 106507) (lf 3187075) (lf 106507) (lf 106507)) (node (lf 164929965760554) (lf 8412670146501176623132) (lf 164929965760554) (lf 164929965760554)) (node (lf 14027448523) (lf 9150593979034708475980) (lf 14027448523) (lf 14027448523)) (node (lf 16040943787) (lf 8781587019075087368230) (lf 16040943787) (lf 16040943787))) (node (node (lf 14027202705) (lf 125353654517832) (lf 14027202705) (lf 14027202705)) (node (lf 1482931) (lf 9150593959243499175976) (lf 1482931) (lf 1482931)) (node (lf 103367511432038939215151174) (lf 9150639029324633423974) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507192074417) (lf 8781623070961850581072) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 87971467575444) (lf 112162266251316) (lf 87971467575444) (lf 87971467575444)) (node (lf 17114325167) (lf 9150666023434607001652) (lf 17114325167) (lf 17114325167)) (node (lf 12913288357382309134366) (lf 6493920523659648335884) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3227925))) (node (node (node (lf 1335431) (lf 3473749) (lf 1335431) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 136354877866086) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933166948361) (lf 1008922871206674504) (lf 48933166948361) (lf 48933166948361)) (node (lf 1071984270166999206) (lf 7453205266386399789082) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 7526974222789667537028) (lf 12080701492) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228243499) (lf 9371954881531346681884) (lf 4228243499) (lf 4228243499)) (node (lf 53331750395977) (lf 8412679184486756958292) (lf 53331750395977) (lf 53331750395977)) (node (lf 1876141) (lf 8781559999676346351658) (lf 1876141) (lf 1876141))) (node (node (lf 1220629) (lf 1008923970718318603) (lf 1220629) (lf 1220629)) (node (lf 12013854871) (lf 7822284272944942678060) (lf 12013854871) (lf 12013854871)) (node (lf 999917328870719638) (lf 7453178234893030866952) (lf 999917328870719638) (lf 999917328870719638)) (lf 8523817079)) (node (node (lf 10805829783) (lf 125356808634426) (lf 10805829783) (lf 10805829783)) (node (lf 4765294659) (lf 8412634134196832010298) (lf 4765294659) (lf 4765294659)) (node (lf 140202699579551) (lf 7305631306099873546252) (lf 140202699579551) (lf 140202699579551)) (lf 3277089))) (node (node (node (lf 10000343173) (lf 3408231) (lf 10000343173) (lf 10000343173)) (node (lf 7046766631) (lf 7822230220953321111580) (lf 7046766631) (lf 7046766631)) (node (lf 129206375243971) (lf 1117015860944044104) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129454227529) (lf 7453277327278972731424) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1433745) (lf 15301927012) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 8633913988392851816488) (lf 1450033) (lf 1450033)) (node (lf 1008921229322190992) (lf 9150621005030519259220) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 140203907735787) (lf 7969930285327948841008) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1237015) (lf 128653330300956) (lf 1237015) (lf 1237015)) (node (lf 1414164371814629418) (lf 9371972904725949218860) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1117015867454570708) (lf 7305703361494888349704) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 1720444884563640414)) (node (node (lf 10625756967207516209168) (lf 139650862661696) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 46734143692867) (lf 9371981919621785370682) (lf 46734143692867) (lf 46734143692867)) (node (lf 1013431976446263456) (lf 7969903243938975268876) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3522861))) (node (node (node (lf 1630343) (lf 3375473) (lf 1630343) (lf 1630343)) (node (lf 1044931881915957384) (lf 1008892084880998428) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 14027432133) (lf 1144050653250650184) (lf 14027432133) (lf 14027432133)) (node (lf 136904835915945) (lf 7453277330577507614758) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5435957261) (lf 92368037019688) (lf 5435957261) (lf 5435957261)) (node (lf 106114751766697) (lf 1116985074618269736) (lf 106114751766697) (lf 106114751766697)) (node (lf 1744981) (lf 9372062999808240975958) (lf 1744981) (lf 1744981)) (node (lf 9372026984762365821102) (lf 7674755369545411149892) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10537361555) (lf 136350717116456) (lf 10537361555) (lf 10537361555)) (node (lf 11732696719620923932702) (lf 8265060178308352278580) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 794701) (lf 7674755336560062316552) (lf 794701) (lf 794701)) (lf 3227913)) (node (node (lf 1368227) (lf 128656551526476) (lf 1368227) (lf 1368227)) (node (lf 1026937276964839556) (lf 9371864829330008408128) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1876069) (lf 7453205263087864905748) (lf 1876069) (lf 1876069)) (lf 3309881)))) (node (node (node (node (lf 548875) (lf 3342663) (lf 548875) (lf 548875)) (node (lf 12148121733) (lf 126458870415456) (lf 12148121733) (lf 12148121733)) (node (lf 57729259987013) (lf 9150639008433912496192) (lf 57729259987013) (lf 57729259987013)) (node (lf 108203214782563847118569510) (lf 7453205264187376533526) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1155211) (lf 3383707) (lf 1155211) (lf 1155211)) (node (lf 11879686315) (lf 9150539909450900865052) (lf 11879686315) (lf 11879686315)) (node (lf 13893198023) (lf 9150611993433217990732) (lf 13893198023) (lf 13893198023)) (node (lf 131407411962027) (lf 7453277332776530870314) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1812111379) (lf 131950724382792) (lf 1812111379) (lf 1812111379)) (node (lf 1532083) (lf 9150611973642008690728) (lf 1532083) (lf 1532083)) (node (lf 119311441748119) (lf 9372063010803357253738) (lf 119311441748119) (lf 119311441748119)) (node (lf 16174948529) (lf 8781695136252470034526) (lf 16174948529) (lf 16174948529))) (node (node (lf 1302559) (lf 125356405981236) (lf 1302559) (lf 1302559)) (node (lf 4362592305) (lf 8412580091001303466042) (lf 4362592305) (lf 4362592305)) (node (lf 15101321375) (lf 7453151215494289850380) (lf 15101321375) (lf 15101321375)) (lf 3277079))) (node (node (node (lf 1597579) (lf 3277151) (lf 1597579) (lf 1597579)) (node (lf 11342766243) (lf 139653681234026) (lf 11342766243) (lf 11342766243)) (node (lf 57729796874249) (lf 1080980466318344264) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908841) (lf 7453277323980437848090) (lf 1908841) (lf 1908841))) (node (node (lf 253969) (lf 12885426187) (lf 253969) (lf 253969)) (node (lf 7449600047) (lf 9150611967044938924060) (lf 7449600047) (lf 7449600047)) (node (lf 62127843385361) (lf 8412724220483030745172) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856929895) (lf 8781695107665167712298) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 99516339626131) (lf 92369446043676) (lf 99516339626131) (lf 99516339626131)) (node (lf 11946737814) (lf 1008900880974020652) (lf 11946737814) (lf 11946737814)) (node (lf 66526426882133) (lf 7231871349203642138632) (lf 66526426882133) (lf 66526426882133)) (lf 8523800663)) (node (node (lf 12819095707) (lf 136351925076026) (lf 12819095707) (lf 12819095707)) (node (lf 6644359235) (lf 9371864826031473524794) (lf 6644359235) (lf 6644359235)) (node (lf 53332690018385) (lf 7231889365801174908940) (lf 53332690018385) (lf 53332690018385)) (lf 3227943))) (node (node (node (lf 1155205) (lf 3309929) (lf 1155205) (lf 1155205)) (node (lf 57727649128457) (lf 837755297430192156) (lf 57727649128457) (lf 57727649128457)) (node (lf 15772246211) (lf 1080989262411497544) (lf 15772246211) (lf 15772246211)) (node (lf 57731139051561) (lf 7674737335355692335136) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1695883) (lf 15704612970) (lf 1695883) (lf 1695883)) (node (lf 62126769446957) (lf 8265006128515753967656) (lf 62126769446957) (lf 62126769446957)) (node (lf 1080987069898653840) (lf 9371999948313946046548) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 140203907735759) (lf 8781623053369664536624) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1252047977422446598) (lf 98967321215016) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 105015911276699) (lf 7084387492795500675124) (lf 105015911276699) (lf 105015911276699)) (node (lf 136354476007638) (lf 7453340364479616499720) (lf 136354476007638) (lf 136354476007638)) (lf 17114710238)) (node (node (lf 106113677893777) (lf 15033172040) (lf 106113677893777) (lf 106113677893777)) (node (lf 55531042086981) (lf 954868679756546112) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181475939) (lf 8781587004781436207116) (lf 7181475939) (lf 7181475939)) (lf 3260721))) (node (node (node (lf 9740205138888510980100) (lf 3482023) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 58827831877675) (lf 1116978477548503068) (lf 58827831877675) (lf 58827831877675)) (node (lf 936861435992506508) (lf 8634031101774372962380) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1117024664621465828) (lf 7305793449980110340134) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 3288604689) (lf 1008898684836642856) (lf 3288604689) (lf 3288604689)) (node (lf 106114751733905) (lf 8412634124301227360296) (lf 106114751733905) (lf 106114751733905)) (node (lf 119311307530389) (lf 9150639026026098540640) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129856913489) (lf 8560262135479863541828) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 6862900449933387776138) (lf 11543314476) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953575611) (lf 8265096207105371308084) (lf 12953575611) (lf 12953575611)) (node (lf 630813) (lf 7969930263337716285448) (lf 630813) (lf 630813)) (lf 3178765)) (node (node (lf 11476983971) (lf 117661971955796) (lf 11476983971) (lf 11476983971)) (node (lf 56630687948871) (lf 8634031095177303195712) (lf 56630687948871) (lf 56630687948871)) (node (lf 195720049893444) (lf 7453250299084138692628) (lf 195720049893444) (lf 195720049893444)) (lf 3162431)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244363) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026919682631073954) (lf 139653010145376) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 44535120453641) (lf 963882476215304264) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407277777095) (lf 7453340372176197894166) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1155085) (lf 9060286475) (lf 1155085) (lf 1155085)) (node (lf 11879686285) (lf 8486466129995403804700) (lf 11879686285) (lf 11879686285)) (node (lf 16040714439) (lf 9150621000632472748108) (lf 16040714439) (lf 16040714439)) (node (lf 1974507) (lf 7969876238833885413418) (lf 1974507) (lf 1974507))) (node (node (lf 12013707411) (lf 1008918473160097799) (lf 12013707411) (lf 12013707411)) (node (lf 12550824083) (lf 9150666016837537234984) (lf 12550824083) (lf 12550824083)) (node (lf 122609976631495) (lf 7231790284410349322248) (lf 122609976631495) (lf 122609976631495)) (lf 974899)) (node (node (lf 6375612447) (lf 136351522422836) (lf 6375612447) (lf 6375612447)) (node (lf 1441187619047604256) (lf 1008908577555415098) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 140202833862863) (lf 8559955859918876213260) (lf 140202833862863) (lf 140202833862863)) (lf 3195163))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15503515811) (lf 7084306414808068325404) (lf 15503515811) (lf 15503515811)) (node (lf 99135754527527676485861384) (lf 1035945568885194824) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 57731273498665) (lf 7674755346455666966554) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 385035) (lf 13691314252) (lf 385035) (lf 385035)) (node (lf 16040468655) (lf 9371981903129110954012) (lf 16040468655) (lf 16040468655)) (node (lf 101553901350691461298454544) (lf 9150593983432754987092) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 69826438324303) (lf 8560172052492199690288) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 117108525670533) (lf 105563585773596) (lf 117108525670533) (lf 117108525670533)) (node (lf 8120606761) (lf 8486421102795223040044) (lf 8120606761) (lf 8120606761)) (node (lf 53332287332425) (lf 8191102041038283653128) (lf 53332287332425) (lf 53332287332425)) (lf 1693419988264484952)) (node (node (lf 14966841503) (lf 116561118134336) (lf 14966841503) (lf 14966841503)) (node (lf 15235326147) (lf 9371909862027747311674) (lf 15235326147) (lf 15235326147)) (node (lf 12986944728738332016672) (lf 7453340366678639755276) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3162411))) (node (node (node (lf 1613957) (lf 3441003) (lf 1613957) (lf 1613957)) (node (lf 15637749927) (lf 864776895194464284) (lf 15637749927) (lf 15637749927)) (node (lf 5436448843) (lf 1080990361923141704) (lf 5436448843) (lf 5436448843)) (node (lf 66527500509225) (lf 8560199065293870940192) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1433759) (lf 16644137080) (lf 1433759) (lf 1433759)) (node (lf 91882494582086001678942224) (lf 918826688061177896) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1745107) (lf 8486511197877514797142) (lf 1745107) (lf 1745107)) (node (lf 131407411994799) (lf 7674755366246876266558) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14429708439) (lf 112161460944936) (lf 14429708439) (lf 14429708439)) (node (lf 104466155389082) (lf 918833285130944564) (lf 104466155389082) (lf 104466155389082)) (node (lf 14966939803) (lf 7969876220142187741192) (lf 14966939803) (lf 14966939803)) (lf 140203706269886)) (node (node (lf 864779649745649808) (lf 16107044936) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 125908377247941) (lf 1035933474257174592) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789635) (lf 7453160227091591118868) (lf 15369789635) (lf 15369789635)) (lf 3391797))) (node (node (node (lf 92918464454789) (lf 3539315) (lf 92918464454789) (lf 92918464454789)) (node (lf 129205167038635) (lf 8265060165114212745244) (lf 129205167038635) (lf 129205167038635)) (node (lf 6376005711) (lf 8265105227498765598796) (lf 6376005711) (lf 6376005711)) (node (lf 1117024664621465768) (lf 7674737338654227218470) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 10805715085) (lf 1080956277062172683) (lf 10805715085) (lf 10805715085)) (node (lf 7084346957107568115856) (lf 7896161319033439420456) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 118761551708308) (lf 8855473108646722584676) (lf 118761551708308) (lf 118761551708308)) (node (lf 1657386792662138960) (lf 8191291226307494019142) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 2214830107) (lf 123156845821996) (lf 2214830107) (lf 2214830107)) (node (lf 12953575599) (lf 9371909858729212428340) (lf 12953575599) (lf 12953575599)) (node (lf 69825498701911) (lf 8191327221019652587528) (lf 69825498701911) (lf 69825498701911)) (lf 3162383)) (node (node (lf 15235113123) (lf 128657088397396) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821735768226848774) (lf 8486466149786613104704) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15369789637) (lf 7453340371076686266388) (lf 15369789637) (lf 15369789637)) (lf 3309887)))) (node (node (node (node (lf 1335429) (lf 3211601) (lf 1335429) (lf 1335429)) (node (lf 1026919682631073924) (lf 136354743648356) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 48933703852101) (lf 1080976068271767624) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407143526567) (lf 8560262110191096102934) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 112709673787525) (lf 11274616843) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288719399) (lf 8486511165991677591580) (lf 3288719399) (lf 3288719399)) (node (lf 53331750412365) (lf 9150666036628746534988) (lf 53331750412365) (lf 53331750412365)) (node (lf 1974501) (lf 7674755355251759988778) (lf 1974501) (lf 1974501))) (node (node (lf 14161207443) (lf 1117004867103031372) (lf 14161207443) (lf 14161207443)) (node (lf 12148170901) (lf 837764093523214380) (lf 12148170901) (lf 12148170901)) (node (lf 999917878962176198) (lf 8559955857719852957704) (lf 999917878962176198) (lf 999917878962176198)) (lf 1859795)) (node (node (lf 4228112407) (lf 112162668904506) (lf 4228112407) (lf 4228112407)) (node (lf 12953567392) (lf 1116994970222919738) (lf 12953567392) (lf 12953567392)) (node (lf 14967038111) (lf 7305604284502109274124) (lf 14967038111) (lf 14967038111)) (lf 3326235))) (node (node (node (lf 4630585349) (lf 3457381) (lf 4630585349) (lf 4630585349)) (node (lf 3288670247) (lf 6862963500321660567580) (lf 3288670247) (lf 3288670247)) (node (lf 12175328513094859710474) (lf 1026943867054456904) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 66527500755017) (lf 8781587012478017601562) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 81605370723245044590002182) (lf 14362402902) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 8264916056523206393896) (lf 12819226791) (lf 12819226791)) (node (lf 123709085556881) (lf 9150611997831264501844) (lf 123709085556881) (lf 123709085556881)) (node (lf 110621361578709332567638062) (lf 7969903263730184568880) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 954848892909928580) (lf 117658213859356) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 171531867521064) (lf 9150539918246993887276) (lf 171531867521064) (lf 171531867521064)) (node (lf 123709622509781) (lf 7453250292487068925960) (lf 123709622509781) (lf 123709622509781)) (lf 16712007896)) (node (node (lf 10625612834976808796176) (lf 126456722931776) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14161633475) (lf 8486529196882861523002) (lf 14161633475) (lf 14161633475)) (node (lf 123709622460577) (lf 7453376395475658784780) (lf 123709622460577) (lf 123709622460577)) (lf 3309867))) (node (node (node (lf 581639) (lf 3260783) (lf 581639) (lf 581639)) (node (lf 11879653513) (lf 8486367050803601473564) (lf 11879653513) (lf 11879653513)) (node (lf 44535388872717) (lf 1117021358502264904) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835916005) (lf 8560262115688654241824) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1187857) (lf 1053928084040663068) (lf 1187857) (lf 1187857)) (node (lf 106114751783085) (lf 1026913080728682536) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430134467) (lf 8634112172065223917654) (lf 14430134467) (lf 14430134467)) (node (lf 140203773452463) (lf 8781695118660283990078) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10404098780955983101962) (lf 125355600674856) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 69823350956091) (lf 1080962874132201524) (lf 69823350956091) (lf 69823350956091)) (node (lf 14899822746) (lf 7674737322161552801800) (lf 14899822746) (lf 14899822746)) (lf 3318163)) (node (node (lf 1008911880453079184) (lf 117661435084876) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 954875284410613892) (lf 8265060184905422045248) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15504007331) (lf 7453178241490100633620) (lf 15504007331) (lf 15504007331)) (lf 3178809))) (node (node (node (lf 92368171745412) (lf 3424633) (lf 92368171745412) (lf 92368171745412)) (node (lf 8633913990596238000266) (lf 8855355975473992138780) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7449731147) (lf 8412724216084984234060) (lf 7449731147) (lf 7449731147)) (node (lf 1630363545429098570) (lf 8191264187117543702566) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 11879456905) (lf 1080969471201902599) (lf 11879456905) (lf 11879456905)) (node (lf 8855301943827497287824) (lf 9150539916047970631720) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1761367) (lf 9150639028225121796196) (lf 1761367) (lf 1761367)) (node (lf 16175194345) (lf 8560262136579375169606) (lf 16175194345) (lf 16175194345))) (node (node (lf 88521223397517) (lf 136350985551916) (lf 88521223397517) (lf 88521223397517)) (node (lf 140200686117023) (lf 8486529193584326639668) (lf 140200686117023) (lf 140200686117023)) (node (lf 69825364418591) (lf 5682263784414951669772) (lf 69825364418591) (lf 69825364418591)) (lf 3293455)) (node (node (lf 12148121763) (lf 123159664394326) (lf 12148121763) (lf 12148121763)) (node (lf 127008023109831) (lf 9371954901322555981888) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892455) (lf 7674737328758622568468) (lf 1892455) (lf 1892455)) (lf 3522881))))) (node (node (node (node (node (lf 548869) (lf 3227975) (lf 548869) (lf 548869)) (node (lf 12148088965) (lf 136353804124246) (lf 12148088965) (lf 12148088965)) (node (lf 8486466157489704943750) (lf 9371972915721065496640) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214782563847118798918) (lf 8560262109091584475156) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 221195) (lf 3219847) (lf 221195) (lf 221195)) (node (lf 164929764409356) (lf 8486457122796149047324) (lf 164929764409356) (lf 164929764409356)) (node (lf 14027448519) (lf 9371954907919625748556) (lf 14027448519) (lf 14027448519)) (node (lf 15772442827) (lf 8191327237512327004198) (lf 15772442827) (lf 15772442827))) (node (node (lf 7674638256168252833928) (lf 126452897726536) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12550840499) (lf 9371954888128416448552) (lf 12550840499) (lf 12550840499)) (node (lf 103367511405016791359471638) (lf 9150666050922397696102) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 132507191877809) (lf 8781650092559614853200) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 87971467575436) (lf 116560312827956) (lf 87971467575436) (lf 87971467575436)) (node (lf 17114325151) (lf 9372062981116543303732) (lf 17114325151) (lf 17114325151)) (node (lf 15101321431) (lf 7010429357724455305228) (lf 15101321431) (lf 15101321431)) (lf 3162391))) (node (node (node (lf 1597575) (lf 3490133) (lf 1597575) (lf 1597575)) (node (lf 10847144904496058220550) (lf 139653412798566) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 57729259970569) (lf 1026937269984591944) (lf 57729259970569) (lf 57729259970569)) (node (lf 1044962122311188646) (lf 7969714100451206758426) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 7527046280383705464964) (lf 12080734260) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468971) (lf 8486529180390187106332) (lf 7449468971) (lf 7449468971)) (node (lf 62127843418185) (lf 8486466160781729382484) (lf 62127843418185) (lf 62127843418185)) (node (lf 1679533) (lf 8560226092389193351210) (lf 1679533) (lf 1679533))) (node (node (lf 46732801187861) (lf 1080989264223535204) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819161239) (lf 8412580083304722071596) (lf 12819161239) (lf 12819161239)) (node (lf 1777753) (lf 7453205256490795139080) (lf 1777753) (lf 1777753)) (lf 8121147495)) (node (node (lf 12819112095) (lf 126456320278586) (lf 12819112095) (lf 12819112095)) (node (lf 5033730115) (lf 8486421110491804434490) (lf 5033730115) (lf 5033730115)) (node (lf 9371954918370892693662) (lf 7453205258689818394636) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3293473))) (node (node (node (lf 1122437) (lf 3424615) (lf 1122437) (lf 1122437)) (node (lf 57727112241161) (lf 8264952078723155656732) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772262603) (lf 1144037459110920264) (lf 15772262603) (lf 15772262603)) (node (lf 62129454227497) (lf 7453340377673756033056) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1695889) (lf 15301959780) (lf 1695889) (lf 1695889)) (node (lf 62125695688749) (lf 9150422822457658785832) (lf 62125695688749) (lf 62125695688749)) (node (lf 1080978823360118928) (lf 9371981933915436531796) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 140203907735783) (lf 8560226095687728234544) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1252017190627065862) (lf 131951865233436) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1414164371814629402) (lf 9150620983040286703660) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123159866687700) (lf 7453277314084833198088) (lf 123159866687700) (lf 123159866687700)) (lf 1720444884563640382)) (node (node (lf 106113677910173) (lf 13690830920) (lf 106113677910173) (lf 106113677910173)) (node (lf 46734412161093) (lf 9150666026733141884986) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709555343520) (lf 8191264172823892541452) (lf 123709555343520) (lf 123709555343520)) (lf 3178801))) (node (node (node (lf 1122313) (lf 3408241) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 1026906483658915868) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 8265096220299510841420) (lf 114912724033677) (lf 114912724033677)) (node (lf 136905372803301) (lf 8191147093527231856678) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 2214731785) (lf 92368305455144) (lf 2214731785) (lf 2214731785)) (node (lf 97318390276241) (lf 1144006672785145896) (lf 97318390276241) (lf 97318390276241)) (node (lf 5704818709) (lf 9150612004428334268512) (lf 5704818709) (lf 5704818709)) (node (lf 9372026984762097385646) (lf 8560199085085080240196) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12550643867) (lf 139649252048936) (lf 12550643867) (lf 12550643867)) (node (lf 96114251527134608856825886) (lf 8412634130898297126964) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 794653) (lf 8191264170624869285896) (lf 794653) (lf 794653)) (lf 3260681)) (node (node (lf 1400995) (lf 131955086458956) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 7896161332227578953792) (lf 1630279) (lf 1630279)) (node (lf 1603338648727339076) (lf 7969714097152671875092) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3359035)))) (node (node (node (node (lf 286739) (lf 3490121) (lf 286739) (lf 286739)) (node (lf 15369412781) (lf 128657893703776) (lf 15369412781) (lf 15369412781)) (node (lf 40136939708425) (lf 9150666030031676768320) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407277777123) (lf 7453232285785140805654) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1269899) (lf 3408255) (lf 1269899) (lf 1269899)) (node (lf 1417387) (lf 9371900838335818137628) (lf 1417387) (lf 1417387)) (node (lf 14966972619) (lf 9371972922318135263308) (lf 14966972619) (lf 14966972619)) (node (lf 131407411765419) (lf 7453340383171314171946) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1812127763) (lf 136348770959432) (lf 1812127763) (lf 1812127763)) (node (lf 1466531) (lf 8855473075661373751336) (lf 1466531) (lf 1466531)) (node (lf 122610110881991) (lf 9372063014101892137072) (lf 122610110881991) (lf 122610110881991)) (lf 132506789224625)) (node (node (lf 2214846491) (lf 126455917625396) (lf 2214846491) (lf 2214846491)) (node (lf 4362592289) (lf 9150449853951027707962) (lf 4362592289) (lf 4362592289)) (node (lf 123710025162959) (lf 7674512144379207122956) (lf 123710025162959) (lf 123710025162959)) (lf 3293463))) (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (node (lf 11745435815) (lf 136355548954736) (lf 11745435815) (lf 11745435815)) (node (lf 57730333745161) (lf 1117009263874179144) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129454243941) (lf 7453340374375221149722) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 385041) (lf 12886040640) (lf 385041) (lf 385041)) (node (lf 11879702699) (lf 9371972895929856196636) (lf 11879702699) (lf 11879702699)) (node (lf 101553310987325458780586000) (lf 8486511196778003169364) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 69826572574827) (lf 7453340386469849055280) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 117108525670547) (lf 94568469331996) (lf 117108525670547) (lf 117108525670547)) (node (lf 12752044182) (lf 1026915279751938092) (lf 12752044182) (lf 12752044182)) (node (lf 53332287348809) (lf 7305658325498614562824) (lf 53332287348809) (lf 53332287348809)) (lf 7986798679)) (node (node (lf 14966579355) (lf 139650460008506) (lf 14966579355) (lf 14966579355)) (node (lf 13356277955) (lf 9150539925943575281722) (lf 13356277955) (lf 13356277955)) (node (lf 53332690018337) (lf 7453250294686092181516) (lf 53332690018337) (lf 53332690018337)) (lf 3260711))) (node (node (node (lf 13221601413) (lf 3342697) (lf 13221601413) (lf 13221601413)) (node (lf 7046766601) (lf 8486340029205837201436) (lf 7046766601) (lf 7046766601)) (node (lf 8634004080183119200394) (lf 1117018059967332424) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66528037642313) (lf 7674755349754201849888) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1302663) (lf 16107233392) (lf 1302663) (lf 1302663)) (node (lf 62126769446953) (lf 8412580081105698816040) (lf 62126769446953) (lf 62126769446953)) (node (lf 1728595) (lf 9150666041026793046100) (lf 1728595) (lf 1728595)) (node (lf 140203907735727) (lf 8781695110963702595632) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10256777031044682629126) (lf 102265856147496) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015911211163) (lf 8412553066105004310580) (lf 105015911211163) (lf 105015911211163)) (node (lf 136354476007636) (lf 7305793433487435923464) (lf 136354476007636) (lf 136354476007636)) (lf 17114710206)) (node (node (lf 123705863938193) (lf 15301640264) (lf 123705863938193) (lf 123705863938193)) (node (lf 97926681079912863791333380) (lf 963875879145504832) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7181492323) (lf 8191327223218675843084) (lf 7181492323) (lf 7181492323)) (lf 3309873))) (node (node (node (lf 79791760605864921497911300) (lf 3359091) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90068884478223274941366282) (lf 1144000075715379228) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 8855392030659290234956) (lf 1695823) (lf 1695823)) (node (lf 9150666052579048063144) (lf 7453367402570055188518) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5436088337) (lf 1035920282600914984) (lf 5436088337) (lf 5436088337)) (node (lf 132504104607913) (lf 8486421100596199784488) (lf 132504104607913) (lf 132504104607913)) (node (lf 117112149942421) (lf 9150666047623862812768) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129856913457) (lf 8781695121958818873412) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1286173) (lf 112161729380396) (lf 1286173) (lf 1286173)) (node (lf 106115691405487) (lf 9150539922645040398388) (lf 106115691405487) (lf 106115691405487)) (node (lf 1567305452520833052) (lf 8191291192222633558024) (lf 1567305452520833052) (lf 1567305452520833052)) (lf 3195149)) (node (node (lf 12013854883) (lf 123159530176596) (lf 12013854883) (lf 12013854883)) (node (lf 98530627489893313900199942) (lf 8855392024062220468288) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108474425541) (lf 8560054943508725055508) (lf 128108474425541) (lf 128108474425541)) (lf 3211583)))) (node (node (node (node (lf 1106053) (lf 3260747) (lf 1106053) (lf 1106053)) (node (lf 1026915284316078212) (lf 126459138850916) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 57730333745223) (lf 1008918473160097864) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407277777063) (lf 7674737329858134196246) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 42334217805837) (lf 10470088732) (lf 42334217805837) (lf 42334217805837)) (node (lf 1417357) (lf 8855401011470265925660) (lf 1417357) (lf 1417357)) (node (lf 16040845519) (lf 9371981929517390020684) (lf 16040845519) (lf 16040845519)) (node (lf 1925349) (lf 7453376411968333201450) (lf 1925349) (lf 1925349))) (node (node (lf 14161191059) (lf 1008918473160097803) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 9372062974519473537064) (lf 1482805) (lf 1482805)) (node (lf 122609976631447) (lf 7305577260705321746440) (lf 122609976631447) (lf 122609976631447)) (lf 811091)) (node (node (lf 2080595991) (lf 139650057355316) (lf 2080595991) (lf 2080595991)) (node (lf 106115691323553) (lf 1026922976333332538) (lf 106115691323553) (lf 106115691323553)) (node (lf 140202833862815) (lf 8781316788803793485836) (lf 140202833862815) (lf 140202833862815)) (lf 3244315))) (node (node (node (lf 1089541) (lf 3375461) (lf 1089541) (lf 1089541)) (node (lf 15503581351) (lf 756690504137375772) (lf 15503581351) (lf 15503581351)) (node (lf 1663051) (lf 1053959967663112264) (lf 1663051) (lf 1663051)) (node (lf 66528037642343) (lf 7969903251635556663322) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 385055) (lf 13691347020) (lf 385055) (lf 385055)) (node (lf 11745452199) (lf 9150638988642703196188) (lf 11745452199) (lf 11745452199)) (node (lf 123709085573325) (lf 9371954912317672259668) (lf 123709085573325) (lf 123709085573325)) (node (lf 69826438291535) (lf 7453376415266868084784) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 117110136348821) (lf 10469572636) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120705065) (lf 9150503889449974857772) (lf 8120705065) (lf 8120705065)) (node (lf 66526963769429) (lf 8560036922513145774088) (lf 66526963769429) (lf 66526963769429)) (lf 16712007896)) (node (node (lf 1318945) (lf 117660629778496) (lf 1318945) (lf 1318945)) (node (lf 13624729795) (lf 8486511182484352008250) (lf 13624729795) (lf 13624729795)) (node (lf 123710025179345) (lf 7453367388276404027404) (lf 123710025179345) (lf 123710025179345)) (lf 3195179))) (node (node (node (lf 73735) (lf 3457387) (lf 73735) (lf 73735)) (node (lf 97318121824393) (lf 7527136358968959959068) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535388921869) (lf 1117019159478976584) (lf 44535388921869) (lf 44535388921869)) (node (lf 108807456308923179341512744) (lf 8781559994178788212768) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1695903) (lf 17046757502) (lf 1695903) (lf 1695903)) (node (lf 91882494649641645491159056) (lf 954855485617012776) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14295916739) (lf 9150593984532266614870) (lf 14295916739) (lf 14295916739)) (node (lf 140203773485263) (lf 7969903271426765963326) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 963857191810515078) (lf 116559507521576) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 102816283967642) (lf 954862082686779444) (lf 102816283967642) (lf 102816283967642)) (node (lf 14161633435) (lf 8560172030501967134728) (lf 14161633435) (lf 14161633435)) (lf 3187075)) (node (node (lf 1008894837821505680) (lf 16643981384) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 117111747289221) (lf 1080969471201968192) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789603) (lf 8191029990041315360788) (lf 15369789603) (lf 15369789603)) (lf 3424565))) (node (node (node (lf 756683911430455428) (lf 3252619) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 6862972516324592599178) (lf 8412634117704157593628) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449747535) (lf 8486466156383682871372) (lf 7449747535) (lf 7449747535)) (node (lf 1117024664621449384) (lf 8191246172719034187814) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 11879456909) (lf 1144006672784883723) (lf 11879456909) (lf 11879456909)) (node (lf 8855301943827497320616) (lf 8265096200508301541416) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 972894631594852500) (lf 9150621013826612281444) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1657386792662138928) (lf 8560226107782356140102) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 15944730714125) (lf 125355869110316) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575583) (lf 8855446060660679245876) (lf 12953575583) (lf 12953575583)) (node (lf 53332690001951) (lf 8560262102494514708488) (lf 53332690001951) (lf 53332690001951)) (lf 3211535)) (node (node (lf 11611218083) (lf 131955623329876) (lf 11611218083) (lf 11611218083)) (node (lf 98531217821735768159698950) (lf 9371909865326282195008) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1908965) (lf 7305793440084505690132) (lf 1908965) (lf 1908965)) (lf 3350935)))) (node (node (node (node (lf 1597573) (lf 3244369) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 139653278580836) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 1117004865827602504) (lf 57729796874309) (lf 57729796874309)) (node (lf 127008828350631) (lf 8781695096670051434518) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 95118293082253) (lf 11275427880) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228259887) (lf 8634085118581622439964) (lf 4228259887) (lf 4228259887)) (node (lf 53331750412361) (lf 9372026965513663807564) (lf 53331750412361) (lf 53331750412361)) (node (lf 1974477) (lf 7969903260431649685546) (lf 1974477) (lf 1974477))) (node (node (lf 12013756563) (lf 1026937272601968724) (lf 12013756563) (lf 12013756563)) (node (lf 12148162708) (lf 7822257251347178405932) (lf 12148162708) (lf 12148162708)) (node (lf 999917878962176150) (lf 7305586267904576503816) (lf 999917878962176150) (lf 999917878962176150)) (lf 1859763)) (node (node (lf 6375596055) (lf 116560715481146) (lf 6375596055) (lf 6375596055)) (node (lf 106115624206496) (lf 1144016568389795898) (lf 106115624206496) (lf 106115624206496)) (node (lf 17114587343) (lf 7453178237092054122508) (lf 17114587343) (lf 17114587343)) (lf 3178785))) (node (node (node (lf 1409392645) (lf 3506533) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663433) (lf 9150359765465805717532) (lf 26940786663433) (lf 26940786663433)) (node (lf 12175328513094792527882) (lf 1035951066443415624) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 66527500754985) (lf 8560262112390119358490) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1187979) (lf 14362435670) (lf 1187979) (lf 1187979)) (node (lf 16040452263) (lf 9150359772062875484200) (lf 16040452263) (lf 16040452263)) (node (lf 132505178579089) (lf 9371972926716181774420) (lf 132505178579089) (lf 132505178579089)) (node (lf 110621361578709332299202606) (lf 8191264192615101841456) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 954862087519248530) (lf 123155772080156) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1531963) (lf 9371900847131911159852) (lf 1531963) (lf 1531963)) (node (lf 136903762043093) (lf 7674611221371986198536) (lf 136903762043093) (lf 136903762043093)) (lf 2089087)) (node (node (lf 10625756950164884652048) (lf 128655746220096) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15235375299) (lf 9150611983537613340730) (lf 15235375299) (lf 15235375299)) (node (lf 123709958062288) (lf 8191246158425383026700) (lf 123709958062288) (lf 123709958062288)) (lf 3375405))) (node (node (node (lf 1122439) (lf 3285391) (lf 1122439) (lf 1122439)) (node (lf 15637815465) (lf 918820090991411228) (lf 15637815465) (lf 15637815465)) (node (lf 114912724082885) (lf 1144042956669141064) (lf 114912724082885) (lf 114912724082885)) (node (lf 128108608659625) (lf 8781695102167609573408) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1140957193) (lf 1080949681804935196) (lf 1140957193) (lf 1140957193)) (node (lf 106114751783081) (lf 1035920280117641256) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430134419) (lf 9150621006130030886998) (lf 14430134419) (lf 14430134419)) (node (lf 9372026984762366017742) (lf 7674737355146901635140) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10404224882845128286218) (lf 126455112319016) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 69823350956063) (lf 1116991671688036404) (lf 69823350956063) (lf 69823350956063)) (node (lf 14094516378) (lf 7969885227341442498568) (lf 14094516378) (lf 14094516378)) (lf 3482023)) (node (node (lf 1008911880453062800) (lf 123158993305676) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1026932878448541828) (lf 8412634137495366893632) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15772442819) (lf 7969687075554907602964) (lf 15772442819) (lf 15772442819)) (lf 3211577))) (node (node (node (lf 92368641532038) (lf 3449251) (lf 92368641532038) (lf 92368641532038)) (node (lf 8633913991695749628042) (lf 9150503880653881835548) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6375989319) (lf 8486511192379956658252) (lf 6375989319) (lf 6375989319)) (node (lf 1630363545429098538) (lf 8560199068592405823526) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 14026940553) (lf 112159514787912) (lf 14026940553) (lf 14026940553)) (node (lf 8855301943827363070096) (lf 9371900844932887904296) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 52232775720983) (lf 9371999957110039068772) (lf 52232775720983) (lf 52232775720983)) (node (lf 16175194321) (lf 8781695123058330501190) (lf 16175194321) (lf 16175194321))) (node (node (lf 86322065875085) (lf 102266661453876) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819325103) (lf 9150611980239078457396) (lf 12819325103) (lf 12819325103)) (node (lf 12913153249393488019486) (lf 5903624713299868942348) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3326223)) (node (node (lf 15369412771) (lf 125358687682646) (lf 15369412771) (lf 15369412771)) (node (lf 963883583311200390) (lf 8486529200181396406336) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 61029942616135) (lf 8191246162823429537812) (lf 61029942616135) (lf 61029942616135)) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p37866 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x200c3b0509d82de075284dc10301b540b6031902ca13313c409e48718c0e21c44225037a06e070a84bc3a920e53f6e7ed80bca12b0a8c7d05093820a4242402c8051027221c409509181220abc06d508f8486423602b80bd0eea22143b0806f000a41922c2c7430b09201e288832c8ef302f43ba8779110a21dc3b0880700da001c1f74ba78d662e9a845c0630562036a844c073201a070a843c199010e4216087814ea10709cc007815aa1031ab462f507f8b52160a83dc47100ae0ea483d507d80ae41ee20a83f0a0ef41dc05e5079903612c27d6cfad017941de3bc900700dd1dfe3bf80bca0eb015c0a450738cf610fa797c5b11e5d41c6803881e8eb7015c3ad506f8ace1602836c775017941ae05e8775110a41a63e3906787260b5a832cfa3044921c644488710e35418e38782fca0c30d041b14f9b9f3601ca82fc3af07fd4176073823f053a1ec282dc057007a109c036505987220b5a82bc38f06d141562d884b49f73063406180d50e861afc1b486eb07160bf23d8c0571fd620bc3d88223001e00147dc4feb80ae1da43c78fea9fb73f6c11450538e860da23f9c85f0fe54146148904f8e1e0be2826c5b11f7702f47dd81c2a0970a0417a5049821e065c044834102b6411e81e8fe10f2d411641787bca08701840d9851102ad1e6e0cc80870f35200643b8800901b1fdc406479b86c6056c3fa882f0f351dde3bb80bc9e5f02f425a8f2f0ee9410680681bca07f015c06f809900da401c3b8503d821e051a81dc2b307111fa644487e8a073015c0738191037a051c81bcfe10f4540d642f87baa0671ef44178772a06303dc817c29105e940b630c8404a057023407b82911ffd40a64c8902793ea049c4a2487d90fe21f23bec77d0179409618183469eaf1ed47ab82d0a04708bc19447498e5a15d43a450218e5a1d2280fcf8b074140760218f9981e63cfa7c5c0f51f31222e446888b1f15406e023807ca033122c06d5017808a01f23aec0f30eb93f2605e8fc90f6d405644287b49ec7011c7b1501383c618141155011817a3f6c7d0500f90ee1eb2806c7a3200f21dc3b24fdd80b608fc803414f80b202f47ee814ea0171f1c16b500981e202f23f3c88d0fcd401e01d806a8edf221c3b750059f3a0b52801cf19106d3ec638d8fb1106d400607c8fff809a028a7fac08900b6078c7fa826f0f563ff644387b69fb73f6c3d64fd783a20e823d4c05b1fe91d76046804301451d5e3d487b10eae1d743b0880b1fad3fee3bc80bc8eb702f43ba87790eae1d6c3b088071faf3f5c0374ff990ee201a7fbc7b1105e202a7fac1e3044901e603080789fe703747d7c05f1f5d3fc61d4850307ed3fbe0228f409fdb016407482490f1702f43ba87790eae1d6c3b0878b1fd701ac00181469e6b011c79a4fe981320b443b788870f913f9e02280fb01013f96049848501b53f8e7ec80bc9fc321dc3c54fdf81da0e4c7cf4fdd8f163f6e43b87789fb31dec7a781468f9f1d743e74fd7800e0fc27ccc08d03023e623c3c8850f0d3f560358f9b817a3e6c3b04fd390be1e627dacfb50f513f460cb81469f9f0e4c1684fcd910a1ea203bc05f00ed3f2e4438794900722144014fc9910e1dda7e3c7570f3e06fa7e2c08905360e4c0768fbe9f5b3eb43be4fc380b608f41c98223037a1ea4442879e9f8311bc7dfc1bd1f7b02f47ddcf9b0f3d1e363c6885f0f5d3ee60a3806b1f6f1e1c7dac8850ec13ece44387829f632234437421d812208727d7c04300f13eb61118fab8eba1ec27d4c1d10b853e9e15e832c9f4b223c429c88910a53e8e3d880bd0eba1df210ec2b904f5085610a801d04393e860f182229f3f0b447cec0bd0f8e3e6e44287749f33012c0514f6d9eda1d1a03ec05f00f921ae03182bd03ca08e23afc75f10d53e5e39287471e373c6c39a4f95803e00cc1094f93875e3cac20084930b7d3e46363874e9f1f14fc39d41f183de07c43914f8d8e4e18f439a4f8b8e4a1d223eac8890fa93e2639783eb0a093e1e182831e9f0b1abc7824f8383d200d27c0c6610e711cde33087369eff07442e34829911a20a27becf790e451f5e43f87d69ef70bcc17180da9ef300bc01885e29eef02840e781869eeb07d415d82789ee70ae413b4f71856e09e27b7c7451edb1bd4266c88b111a2192261c4c3018e13327b5c01b00620f727b4c35306ae3d9e04881e7057209e27b2c51b0a2a048a7b1c05f04c201f27b0c31d022a04ea7afcf5f1ada104c6af4f5f9ea635c420b8d5c9ebb04ec01782189eb70b547acc7a91eaf22143e347ed910a1fb27aac0c701ae075a7a9c4290822358a7a8c8091e9f217c3c64f4d88023d2e30887229e930334069803483d307a40f587229e8f019424683fe9e8b03ec7a1c1a503a9381624b80da9bff1c7428f4dd79c0a375c2808dfe9e8303ec79fc05f00f1077e088813c83b3077c06181d89e7b16ec79dc48909953ce639d86769e6f017c07e825d00f53cd602f826100f53cce08082fa9e63200c797c88510353cb615a86e69e57121c794c065075e1002793c05f090e1002792c05f01fe01e2791c48707fd3c8610881ff00693c7e0f682769e3b21ec41cc88910713c6e43c8f19911a222a78bc4d709b200d278ac52f094a3c3a5e7cbcf0a6214cc5e84bcf979e14ec5f94f13859a0a12788c4a709563212787c3eb0861) (ReplayFast.packedGroup 6 0x42546fa87ab0f5e3eac7fe87a50ed21df4137804b208e05bc07484b300e606fc07c849f1da902f60f1829d017a08fc6938d25072241661a090e304e63ff43f740bd83c60a7484a87ab0f5e3ff43d282730682349471280e9017a0e440c98ddd20ab411c0b781bca08f3d84194503f83c60a7481f8d4d047e42543d58fab1ffa1da413782811f1643546fa503fa012078c14e90950f563eac7fe876904e609bc1a082811a4a3e2c86a8ddca0270c5c82f4fff89463a723cdc10d1f251e667148e6b1cc239941a082a50f3236ac14182710f761fcc1c690e28f3338a473581991cc20a941a08e65011a407469880e9208e383c03087991c820e441b1903f0fe21fbc6f487e11ffa012c088827304e207840078281006a1e6c0b780a920260c5c12483388f3338a48238e0f034a06641a08fff0f3206046f447999c520d040cc90471c1e06943cc8fff81ea0a940ea8fff07161eec3f983628f3338a408680f5208e383c0cc82a5068205bc3cc879a8967015c2594fb989063ee281fc18f21ad3f0e0768fc2a003015c800478385361e0a3b9c2a50ee5404e00f90b29fd302147f44ff580b641927edc05b1fb53d360328f4c9fe3011479f475780ba1d5a7c9c2a521913d7e23a90549ebb0a7c82c4f53811641ca446c08b212d1616241858491130aa4843488780ba404a442c47b1fe121fe042903e90ef01947c948758c5a3d7a439c0511eb901ee032807a90df0194856486d832241d2431c19120b92186239907c90bf0a8c7fa485988563d4a037c05700dd01ae02b806a80e3015c038406d80ae01b2039c05700e5056e043815a8447016c111426f811209ba0aec08702b90586043816087e701741f943f180ba0fc204cc085013110ee045843a87df01741f743f780ba0fda1fac05d07e9057e043815e844f016c113422580b60892114c05b0451052602c8148829701640a5414d80b205320a3c059028d10e60458438887b022c21e409b810a026a139c08904e510fe045843e84e30224138484790fe211a41dc87f10751f0644487c0909721dc42547e190ee1f823c2c8770f0920d6442906c9023221442c47ff910a20423fec7ff0ff91f6e3ff87da8f8b1ffc3e24833906a20ca413c835104d203e41a880e90af21b442b484990da212241ec86d10791d66446875890a322344284843911a210a3fbc7f710c5213e3fb884e90631fdc41848238fee208a417c82f10c12136417884c8fcb20bc3f2482d90be20b23f1c85f0fc51e9642f87a4802b221c00a471b90ea1c6a415c8730e351d66437871a8adf20ac2b740158eb20052820c0e700ae4102871c34103320a941b150e180ae063c074823f007605c4820509580b642527e8c10f00b23f42844c18f211103ce079804300ed40b6243902c9eeb02447ba4f7181223dc27b9c0911ee53d860288f609e4701947914f3d82063cf2054c08d0151029e04680a6889f024c227423980c608e213fc09104fd09de048827684f3024413c427b812209ea78fc0911e3d09f6048827c88030194200407f80be01fa052c08d0149028e04680a282af01840ab416d811e05b2201c06508051016032840487ff01941ff4f47876e3d1a86fc0ff1e693d060248f40a1bb06048694fdd8dde1bcc7408e791eaf0b0480c47839eae09ba3b2c0ed031e04340b8803b1fba1d8c3b2888710ee1e0c3d1812b0ac606fa820d04100d5436e6e285131b79436668c81771a251dd6746808706820aa40f18774a113021c086817102b540062d9842b21111ed62ef80348f5b119c263477584e61ee443b87ac817b0e440c9823f01d2078c02d8089053e02347ee87610eca221443b87750f6a1e8c3e580bd04de070c0de90590502128c0b790011c69435e0b88fa18f2a06f23d6c7ad00b640247d050d581d23f723ccc03b01d2015c0d28089071607540b7815b0f2e1e6443b885f0eca1eec13882c900d5434e07a808d014a1a9c05147bd8f7a05cc0b88d8c8f7b369c0bb8de48ee702241a082730f7a20bc3b990c90006026284ec29f01da0e4416847b784de1edc3de8887105e1f243b982d101320e2c84e50c9811206641a090c902b5420e2d88e7c8f2b02243d287a110be221c3dd8795210543460238f40a0bf0b4416b82810c6e3a8c1308212a07b066402d903c896703a4035803d1da201cc0468281014e11442338ed5096610542158ed91da63b5c03284930a1e417a859c0330d46086a82fc06b007a417c76844b3a16611d42d88775110a1e7c40d81c3059a12ca867c023006210027ffc089011a09c41408ffea08f043c0cc83410112058402b9046a19b06a42dc81d6880f019420350c1847e4302865cfe10fe1432681a8272a18f169c862c4db0abd40d681a8798a187040c26347f5905e1fd2860c0e90f614186154805b0332418485e8fa0a01308f480450bf832e1ec285ec7ad10ee1fc2804c2431a8d20663fb88188f2722143c94fc781da022c80485b31f8e1dd285dc08f035e42aa85cc0fd00ed3cde0238f36a16f069406d50b583ca085a7e4cfc904e508ae02d822aa16703c423a80bca16318e47b750af808e3c923bdc77b017940262389008a093016c82450ad820a121c06d50ab820a42a624480da80f7098c03d50a780863d02040c04904c602027ecc057017a015c7ec50a58de212c2851c0f9031542862dc8520a13f)) (q (ReplayFast.packedGroup 6 0x35ac3a58d669ca342643cf42978ee208f414b47b7875e101a2fac281014d0a5e3b881e305360a5c0748e510bea369c141803904de425c3dc45f59ca20a5c3b880bd0bea040c0d380e903c60a6c3db910121b701ac039803921ea370c088842b082a436c0ab47b785361edc881c7612133078c87f47b781d2435403580391b1917d672882970ee202f484c81e3034e1edc074805121ea04441918157212a3eac3b4806b00e600f46db905d2206371428684f10e4617d41f05103885e10ac20c8dc91b8636f424390ad8a323d3284cc0bd034e394414b877103c61edc6c68e55a12a3eac3b490d48f6f03a414d8089050600e43db4e51a15a0a5c0748771017a440c3d68e0d221203e47278111009a42547d5876900d601cc72a803d0856028472490991ca144263d68e0d022203a414d81b100c2013404681e302ae0c8c84a87ab1f563ff43b4826f00d601cc140803d014e3924233905d1c9e00d4215841503d239442858e4a9cab01ac039803d085610b47248e511caa17e427883e4a06b056c81a8272a20742b414b877103c60a6c8818de4a15b0a5c8568770a20f07a410d51059f6a4252874d00700dd42b607a90ad05023e2c8828fab0ed21e6c874510583c60a6c11150e981d24354035803d1bf142b607490e9071642b2881d0d522031d8487fcfcd044543c63a583889fff41543dc4ff38582036c23784970efa066c6b34f998c0611cc7fa42978ee23e6406e80e3052e344c023807921e91f261d283f0852f3e6406e82971f5e349a14bc0f101ba3fcc6b2804d052e0a0487e42978ee23fcc06e81e3053609bc7fe87c9052d0b4e35e8d6a852f3ffc1c582d3052e43c287ec469014d43ee05287ad1c3143e606e8f3e9f331dc40f1829b1f3243ec87c8da6a1f7078c14d90d11a2643e614190eca1ef1ebc3f18338a1eb1eb46cc50f385823f7624a80da9f331dc405e8fdd009643cc7cc8d26a1e7078c04481a701ea3e2c0c082810f060e2c0ea4fdd9fba349c14b8798a1df1eb47064fdd8ee2429c87780f51fb943be8778281215a43c602680f50146029c0e884690d32359450784ab13a543be0f1829b21db09bc3dc90eba01e088a856c0f51ffd421e017811b063e086a70cc4691c311eb684a878d1fa11dc63b887ad210d3fa62fc83e08f5b092c7b18e7e8ee31dc472080ed215a34c47f4805701da063c14d8089072601348738de921d20a04875803d1cde1eb40b780a301f239e473d80730ec21d9c3b488350f4a1f3c0e184a305ad1eb61c9805701da0a6c7e281bd08de1e8c3d387cf05ae1bac3d6900700e51eb60268e7b0f5943ae02b80ed0536022403590410ec21d9c3b4816f106a1e943e780a303860b5c07c84a31cf143a614d808905a21e0c3e58005212d439e0c7817100764102872c3af07bd437623380a69cf710ac21684151cf639fc73990c989e217e4859c3af07c11eb673c80f90f5942b63b88e4101da40747f4cdab02e60e4c141829b01123fa40028782a0670264819826e8f3306143ae4771817a1e643b89087047603ec03f47719b56038c14190ad1bd205dc01f80990ee2401c868806b1a6142b66d58fef1a6200e40718283034e42b41c590c9017e030486b8e0f0222055c859811100a23d840ec81df09a614f40f4872309e60ed401a50d780723aba864c03903aa42ce0b78099212e1dc2856c03901c60a0c14d82d10f96425e803806a8f331e6411d824901e634c2843c2491a611e663cc80bca0fb1e6c737505d876a0ecc391479b809a0a5c23580a68f3312cc6f4804d01ea434c0b790a71a62015c074803b0f3201ac70787610ed20c8c3e7831f0f363ffe02682971fba029c34c897b059a26fa3cdc061034e03d4046829b01120dd43cd80db005e07a42378157106a145c0cd8e7c9fbb013414b80a70d3e1a645144eaf80d63edc7e8479b809a03d404681a707160b5c1688fdd050239fc2fb821a8f3300ec074806b021a1d843c9819702b907062c8874c817b1e6405e81c11d5e38b47468db3054a0d040cc81e304e61eec7e9879b1c8a05cc0af479b9d5e078c3ba8df1054a0d0413987b9201e088c11d8fe720111dd60bb879a838302f43cc905d0eea38ac7478daf1c8606641c88173073208f40e08d3d007241020e0cdaf1c8638ac0b980e30332021c02381c11ffe05cc11e829d001e066411490758f563f2c0ae4fff847a0e440de89510f461e9c13087e10f9e3a8c19e86371eb9070611e8391053a016c11187af1f563f3479f87a50efa1f1c07f81c11ffe3d7282ec799047a1e643ba8e2b017a36bc07190d11a7a00e482e90739f561da4035506d8206131282ece8f1b5e34f414e8223001e4174823c16f02ee411c6f6505d8072038c0cc905d00d541960238f3e8eeb1e6414e80bd03c61dd46cf905f8506417c137477583c60a743ba905f8f72403c11e8222a0ab403c84a477584e609bc1a082831b6902f63cc901d017a3abc3ba8e2c817b40743cc80bd1c563a3c69e819920be390c1c890e11bda3a3c1c8823f053a4154111800520ca410282ace8f072203a43d787a520a941960b79046a0bf12cc6f6804d21a605bc0868e8f0332435482ec761207f1e4c0ae476588d2131a259c04b21b9127e074823f21aa01ac6f6803721b902f63cc829d203a016c04481e3207e02f46a68e2f1c8e08fc074818f0eca) (q (ReplayFast.packedGroup 6 0x3a7e1a0819902b53a5e03c8e8d82de40aa732c397034e0752722c389061a0d5a716c2a506820e3c415437186e2036a709c2b3036a42aa6f8c29105f236ce34f80a69a8f06d4702482b831e3e823b2c4fd02ad1d0605384698d3e0bea1d5cf3700f10d0e7a2832e817b1fdc3d9407980f238b47468e65054602f474b8d4720121eb470983431c8a039c1d58db3075b00e488f43ab81ce063c0d880870546016c1d580f91d76448c6f8811102ae11a480843ab811a039c0c781b100c2021c151805b07563adc74f88350ec201ac0398eb1082a3aea1d5c08d01ce063c04382a300b60eac75d8eb11d8201ac76187611eae20d21d5c0e7031e021c151805b221a40421a1ce8d0f5a384c0f180870546016c7cc80dd016203ac06f8ebb1b6602347608ec30eca3adc302885f0f520a043d587b31f563e2c7fe87f70ed237c413986bb0d82043401d83430dd600540388f3d075a0eac8928ebf0df61d043af882a8ecb02347608ec31d1a0a8c2438fc50bfa1ea43d987f70d761bac3b24fc5890e10041dd83b91c153e667cc8db31f8700e48904f99836201840f182a300b6023407a8f990bfa3f0c75f8e05052e3b0c3028eb69f8703d4046808703363f0c237848322153f0e3bb88351ffa1d84137806b050200ec7c58df09f330a8c42f87a905023eac7c587691be200ec0354f57854602e42418eb11d7e01ac14b87610bfa3f343d44ec1836201847ab4e979d2e08ec80d4e9780f243447228e8d017a3a5c06e80e11f5e36ca75ec5fd08013a7e237848122153a5e7328e2d0f5a384c0d88e45031e078c04382a300b640746d98173008e3cfc06380ff1d7601f41308ec11d2e3e6475b4e979c7611a428d8513106a3afc75e879f0b5e06fa71dc15700620ffa3b8c1bf013617d63b787a088d311cc23a8eb70a363afa0bad05d07c101e63b88175047a38ac03c8e43031e0e4c2348d3d0bea36bc719c03902e641022fac05b053a021c11e80ed031e0e4c85f8e1121c237b47198e9d009a17d2719c11120023a7c8218ea108ea41322fac0ed01f238cc0b781bd20821e9c01e87cf1d220b4423385f49c6703e405180a50502119c1688e910f9600f484b44699c860e4c715818f01da08f414e8469008e05cc0de87a30f4e403c3f087cf1f8608a419e833903c2404a24fc09b0ad204aa234d01d1b5d01e63b88175047a38ac14e80bd034e127c06e80f101c603a474e8daf1a7a0234021807900be11a486f8ea30c02180c75290f31d2d127e05e81a70ee205d471590d1093e36bc71980b9033638ec7504ef1844a004c1f84ee5892e44b272ac3af07fd38ee11e8d3d007201ac3b08fcd10060a7485f8e111c76006c0ab904309fa146c74f8e970446106400983ee9c7708f469e803900d61d8c7d9876f0ec23f34401829d217e384411181e10026003c71d8ded0222055c82184fd0a363a7c74b841907dd38ee69e803902ee04a404c83170502084c10d85f704c938ce02d829d010e08f469e803900d61d8441a8fcd0f2642fc70881a7044608a40078e3302ae04446f68e3982ee0572719c5fd08de018469e81a71c663a8423a848308fe3a747528e971e560b042898e911d3e1094459909a9c6717f4237851b1d2e11cc24086031d3a3a9475187032259127e0ba87711c56434424f80bc9c170c8c3914783853a180437786ba893f069c14e823d1a7a42fc7088061011a03d4026878303363a847028ea5093e1d847e682290bfa181414b8e969c0b0b04702429789260a5a3c1c49f0966434c3b08ded02de1e4c086815c8947176431344699fa207163c6822880f301e470841758ee2078c14e905f0ee205d411e8d9f03c602247e280ed07261e0c140804d094606440ca8e0b1c7240746928e3308d203e471a81c502de44ba71bd071095d11a605180a702de07142348e34838b04448218e37212a16cc3d787a5038938ce11e8e54894703b411e8393009a078c044878305023bc469284a31bba3b9407c8e352232440c8008e3b00d601cc71b803d082a38c48648e32894703b414e805b0076435482087610ece1da40b788350f4a1f3c05181c305ae03e42518e349de308f40f180ed01120e4c3c18281053a3bc43ae4fc582ea367c71284b302ea367c7128771047a429c6928e559caa3772728cfcd21290a5e28d840482eb1dc414b818f02ea08f40768393053a39440de4ef182de3f0a772c393009608fc076829d00b6028c053816f1f8a06f4820846f0f461e9c01e9007201e1f3c03987a905ae0fa42fe84a108d23b947948ef0a01b10ac2d98073201a06fa881c29d220544c624983fea25f044409d831721ef43dc84a512d8e964422895cfe11fa140ce01c80df206544a637586708ee338a43b88e60a24f146c1ff4eb181f20a8c0f1805b006e00f47588467014e0a04137885f0f723ff42fe90070eee3cac03983e91d6d448e01d9122a24b03d4213842f08363ac475e8eb708ce16f424384c48ecb03d43b2510da21a11cc0328eb6a24703ac890c2a3223f440c03551178856445a88ec3af0a1e0ffa88dc03307bd444641a877f0ec22034888511981ba0a6c2169117a20601ca88ac42b00e5444e0f48216a22301bc00383ee9eb70a7430086ef1eb60892886c475221a06d475f510f8a060522886c46f08ee442e06d82c11d8541e641a9078a2130b04373510188ea) (ReplayFast.packedGroup 6 0xa0417c87050e1e35ac23b8d648ebb0e2c3ae81bc8f0b1adc15982a303c6233484a87ab0f5e3ff43d2826f037a0a041c587738d2a0bea3b6c08d0d6d1d7689587a28d6f036c237849c893f063c0cb8e0c893b0a8c0f1808900b63eb2233c28104dd057e0ad82a303c6022402d807902be03f407b8101020a34946a68d271a260d0c6b2834102e61e5481a82730f2e06fc0018ffd0eda1ddc24e809a82bf01e40af82699e6e34920afc15b0546078c03c815f04d20d0c2338f371a9a349c1a08f930f2e1e54001876d1c1d119e0b98f371a4d09a615181e30112016c1348f371a9a0d040cc877304e60a043dc87bb1ffa403c3f9877704561e141b590950d6e08ec6b582b505e90b6e15a870505f109a615181e302de05dc1348d4d068209cc3dc87bb1fc21fcc81e87851e863482134c2691bea01147f3823b0f5a38547a2838b225d09a615181e30682066413987b90f763f8480787f3207a09a47a2838b06c509a66ea82db1fcd057e0ad82a303c609a42338343093e35341a082730f763f4c0af449f9f5e36d47168da688cf09a40ad82a303c60eac6a68d1306823e4c8248273021a34843dd8d19034a1fcc0c08eba81e708ec0794271847601da134c07904d2119c689829504e1119e7d7846685b708ec84a426984d205bc0ad82a303c6022402d82db1a9a344c1a08199011a09cc3dc8ffd1fc21ddc81e846f1a42126e03090b685b7056c15181e30112016c03c805f205636d41a0819904e61ee47fe8fe10eee40f42378d99034a036c1aa88a884d305bc0ad807904d20b6c8158d1285b70b6c233cff10f790b6e0b782da868706640c78e4684e305bc3ae80a31a4e012c0b88d1884d301e415181e300b6119c13480d503b616ec2ae426980f20ad4044834304e20b6c6a682691ad50b6e3ae804305b601da1a1c3431ac9119e15181e3071640ac82c8db484e302246da8dcb04d30d040cc84771f91056e03c8e291cc20eac69884671b5600e406f8271056620ac24f8e41031e126c0ad82a71d0239ec06381051cf239bc036887f0ec209a43c9815e9cdf10b421084151cfe39bc73983af0c2a100273dc2a71d02063c06f80391d6e1d8c3b3876f0f4a383e04d8de98aca06fa0adc0791c5239841d58d3108ce36ac138849f1c82126c0c7882b0566037c01c8057010e383c06181051cf2056c03687610ec61d9c41a876f0f4a026c24e81be82b7037c01c80571cf610b421084151bd239fc7378e73021a01542fc83af02b60f7c3b684510135383e73080791c520eac69884671b5609c441580df093e39040c7803900ae021c70787610ec61d9c41a876f0f4a11bc04d81bf08a216a424e84c51cf1383e24d818f10560acc06f803900d608ec17a828120660264007903f0ed9126e0c7882b0566037c01c8057010e0e2c82081bd04761e8c3d087a5049e401c3b78fcb1cfe01b404c809b0502126c3bd82a704d23a0484487051bd20be473d81051cf1126e228846f093639e4082870f098d127e03c83ab08ce36ac138849f072e04047148d3110560acc06f80391d621d8c3b5876f1046026414082f505f608ec3758e0f0e1a39e2707c1a701be38a486b8e7b1c1e0444191815703ba0d5c2d48389096a164423a8e7c9d6f01ac036823b05fa1c143838e7f085a39e224fce291a6237a4086882b01be00e475b87630ede3ecc24f415b8f26021c41a815b08ee11d419f8e8121e239f275bc0df072e0acc01c81011d6301ac735c23b0fdd20ae0b781731c821dd60808e6484e30eac69884671b56037c01c8e611c5201e473582a50682066413887971d3e1e543b687610476026404d806d050211443ba8de91cf639e475881051c8220ac0df838b0b520bd406c84c49d630eac6988e611cd60a942338dab01be09c401c8e290f2e1d840368e9f04761db404d809905021dd46f48e7b1cf211440cc8057010e01e40808eb101b211bc17a877b0fe61e12758c1010e1a131a73dc051084239ec73747758f2e1e040868775025204ac0f08317078e084c02a8e6e84e338a473083ab1a62119c6d580df007201e40b781731c82040475b806b04763ac413887ef85260bd2138ce291b5605dc6f48051047601e40b98e41020239847358341054a1e143f78ffd04e609c40f082811d7f085c34e82f89d63040473580d51d623aee3c281d49d6339ac0cc8341054a1fbc7e58ffd1d613ade735819906820a943b08793202a3ac61398e97801e05823c2c38b21c5119e03c80f708ce08ec3c282b3009a37c23c2ce291cc21e147208e6b1d2e0eac69880e71c591e1674b8467047601e407b83ab1a6239847148785030237a401d8eb11cd60acc1cb902e9d6304343cb8f930f02078409483171d611e16815807888cf01e407b808d075634c47148e6108ce390407387851d3e39ac1598eb7007a41f275bc0e7031e015c043806b0ec21d9c80387930f4a06fc75b8e0f021e057275bc0610362036c2378ffb054e3a047608e05210639e274fc7970ec201ac00180051f251e5e1a082a50f26405474f800f04e51e1607b816f02e237a402582950145119e03c83ab1cc238a474b84671cd61d061cb82b301ee0134148874088cf03dc698902b030237a4086803b1f263a7c0f08797200e1e14026829100d601c409480a701d60c5c73c821308ce097c73784271cfd3ac602682910425)))) (q (q (ReplayFast.packedGroup 6 0x78c0ee8595212a1d343d586cd1ffa119c17d41bf80f2056c0f1809b015e3cdc6a681bf068209cc19487bb060a0c343f9897f0662438a1d6c0dd00963cfa148c1e3025106fe0f18d4d02530d047ff8272817b34640b88d268137056c03c80bd1c560eb40948243052237b43ae81bf1b5e00e403587610ec61d9c3c3876f0f4a3f4404c809b1c220a043b98e43031e37a23b9c11103620acc080839705f61dcc0ab81dd0d7239142c887758d9a1d320dfc75d052237b412182b31c56023407b902b0302390c0df806b007a1e6c74841bf831e021c02d87610ece401c3c387a51fa206fc708806103621ae42378ffb05563a947608e051d3a16c4750475d9c5605bc8158daf02e61dd47214291848638ac086803b00d61d8c3b78fb30eba04ac1488daf0ad2026a148ce2b048600ec03587610f0e3f4470881b1200e0acc043805b011a03dc14887410d72390c237818f21ce3fec1c582ab05f639143668ea48ebb05bc0bb902b1b5d04a61d680bd1c56056c03c8e8f05520664121875d1d46097c3cb82a904860664086803b00d61d843c98fcd044607843ca8243007601ac3b18fb3021a0134148902b042605bc18b81288ebb3a3c154824303321d743cbcded0f2e36bc01c806b0ec21e4c7e68223001e411c0ae47978552090c148902b1f1605bc721838f208206f400290eb0f451d761548243217e38440cc808700b6043401d806b0ec21e4c7e68835045211bc3008ea5056a1d743cace391b5d1d76030808d01ee40ac06d816f034a390c1c7904088d3125420043ad817a01e479b8d3c82bf146c71d40bd82b601e405e815f075a11a43ae449f820a418a234c24301ee0eb4728876100d600f43cd8e30875b090c1d6818f08d2127c7e18da68d6f124c203449f88d20eb40cd818d0546040484c876100d600e401d90f51b8e363403087731c26436a234c3ad0e8203dc046819b031e02e40c682b30546127c72980610d72381470984931cae393c7258605082a1d5c3d443ad84861adc151808900b611a40618105075a448401c803b1b86363488b81111b8a410c86d8dc70ec211d441a43ad85460eb487a446983c60a8c234826f05020acc882806b00e600f401c8db721ea1db46e4825f0f0b1c2c17c476d883610bc2168dbd1b8a370c1d785131e451ade12191050d6d1ae603081b101b51ade12180f7056601ac0398037007a37c407b82b30522097c05386b70f363b9a35bc08d085a1adc15190bf1c311ade03081b10d6d057e05e815f00f2056c35c875d84863f0c6cf46b99c5e1ae412181931c4a39443b0806b007640ac0c08ddc8d7338bc35c8e25048603dc15181e3071e42543d587af1f563ff43d2876904de06f4035828102de00dc05146b98546078c12190950f563eac7fe876904de01ac140803b1f1637721a1c5910ea1057e05e815b0546022402d807902be03dc080810506861ae46da8e471daa00e40b982430f5a1d74806806b1c2a37d476b87610222410c41a84751db11ae61a182a303c60d04139824308d1057e05e815b048602f40ad807902be06643b6819906860a447c5875d1be9057e0ad80bd0546078c0af846904e60d043b644698546022402d87b91ffa401c807877700d601cc3d4846f007a00e41f485fd1b6e3ca46de415f80f2056c05e86b902be0a8c044805b0f0a0a443ae8df50096029c3ca87611f9a20d43d485fd08d23b6c24184811db20a5c7694469856a11a23cac06b007a1e6c768475d807644820afc38b0eba057c8308db51c66391a0afc38b0f0a391c8738df50522057a3c2ce8d1d3d1d761c5875d20c21db67e18db48ebb069403082a303c6016c3ae8291009a029c34c89608ebb023404482e505be3e2c06d846f0efa3fec822900704e601ac1a0803b1be91ae615181e30eba38541a08e9f04e605bc3dc900700d600e435c475d854642fa35cd02b1b31057e02580a3014e05bc820803d08d63b4205ec15b00f2057c05e826885e70a0487640bd85660a8c0f1808900b602f406180c701fa03dc08081051a26349c6b28173031e1ae4690875d04760bcc1228d690eda1ddc3be8ffd105e09cc137833f05020e2417b873f0dd61c14169476d88ee11cc23a8d6b1ab6359c30a87050ed90bce07e81051aca040469380c70546022402d838b05e606f43cf8245106a35a423b847308ea35ac6ad8d670c2a1db63a58f2c8ebb063c1519099093a1e7c23b847308ea06fc6b58d5b1ace16a428d874b0b4d1ae60c782b30546078c044805b021e40d419f86b907123f447a7877b08ee440235cc18f0eb902f615982a303c6022402d8f370f2e348403081b1017a349c0c786b9047609146b4876d1a2605cc3c281bd07160bd417e82810e0a1c3c1378d6b1aca3ff423b87768f0b02243d0879f1ffa1e5441a476d811a40c481580db071605bc7e046b99e6e02f4693818f0f2e34840d8806105661ae468981730f091ae60c7876c817b0acc1cb8e6b1e6e0e5c15980bd1ad2097c3f740bd9e6e1ef40cd8d6705460acc1cb87971a4206c40f180610112016c05e86eb05f60a04137885f208a1dcc3008ff31ad502f61518e450e7e1d2c6b586010d7202f43d447bd85663cdc3cb8d210362018424e846f01b61dce1cb82b3119a0a4c3b9479785660a8c0f1808900b6065c7e887ad048a1e247a7823b1ad23ff43bd879584de) (ReplayFast.packedGroup 6 0x20ec434404f809e01ba80ac4a70de9404e049808f0ab940362a3873aa013150439d4fff89a6164428f4ff39e321d1a7f3c6930d2a1b9a3ecc83d0fb13f06046808f1f813f2629e8dc89f8b20bc3be4fc38b9a17a26f0c26d1b453766049808f0b1615726d1c0911bb2368c0b981771bc1368e6ec808d0122360c0b88da29f8307440c34fb58c8e17a27d7c093011e3eba7d9c899114e049c45d4faf89aa157a7d0c03900d53e6630787229c4309b41a4867f0fd7215c3f54dd9811a02440478d9b1c4205e46ec4f8b9f160ce27c9c093011e136c2cd85609f171f943b44f579e6e0e827a2c093011e43127a1c08d1e5b023c0c34ee7819a02fc2654da982ee36a276dc2b703da08e276cd05b1daf3edc0a34ed5820209440f282b11d7d2be615881e504a208e20facaf915d20f2456b41f383e607d43914ed38e4607d41ab4ed181120a6c3be4ec383ca095411c4ebb88f20ea41fb8805087d3ade2dc85a69d6318141fa4ea5811611ec41a4ea1855206847fd45838b5a160a74fc1ad069e05b274ec72b0e8d3a460808e8f834e036a746c1010352036a740c495080939f63878487098d39a6157828b03ce09da6a5c0311c8e3c5c09e4d379a6e352c1218e689a6f092c11e82491a6d39ee324864318a939e631b863d0c623132445c88b10f1148e03085229ce7136c6da4e6f8b9a17aa735ce4f01b6023c1ab445788ae114c6c44e658ebe22023cac79507dd148e03285229cc312543a64e57820603d46c74e538a1e0eec3a6861b0801394633d86bc9c9f024415c80da9c97042c0878d7c9c93015401a4e478bb61c8a721c0c7018a1d2c3724e41890217fc1f84e3981b2031c11c801d00ed38d637882d69c67143c718c493080938362468e0c9c5f0d3c7b94e2d8cfe0d6c133835085ff0a5407b80a685ef0bfc06282f69c570db418683509c270e8470985c69c53172c2f44e258c12386642188369c2b20e42f44e1189b6156a0a1c11302d904fe0a1801b027d383e35787469c1b0edc2004e0589aa13ca6fac5e707cb20ec42a43db87b6007c1f24df18f82219a6f6c0f9014d37a626a84f49bcb111c2334ddd860e0d5a6eac4d509f1372e183831e89ef134c27b4dc989a613d26e3c4470abd37160e8839c9b87111c2ac4db582ce156a6d7c2ef074136ae15c83889b4f0f0c2f34d9f826a13e26ccc5d70baa00d26b5c4d50ab1359e0e485c29acb1b3c36680db039213042e14d4d8d9e036a0e4c1cf0392036a69ec2c10dc5349e17583a09a4b199c39c4d21860e0d4268cc1e704f1344e43e885490ff0b941cd485f836e0e7a42dc4890982036a415c5cd0d011ef624886e28f77016c4058ff91f563fec00582248beb022c23e8834813306f42fa80988f730fc484f806e8f6b06a408190a88f5b016428188851ea205223d0c29f07220d8a3cdc03d01d20934213806e8f330a7c1c8877d0fea0d8a3cbc03d081e0fc43cad09f00d91e4e15a87070f03122c37145998b321dce26d85588edf06ac08c816c8edb031c06291090bb21b923b1c6ed0bfe1aea3aec25f209d1d0608f830702d9020607e80808aff06740a3446789b6161c2ac43c58226068c0bd816c8757085410b8309063d0bce21487330cb10b4e0b681210ab10a4617c80d9098d09ce043805b055206647d6426989fa160a0dfc5e10f69060630d872282b701440a0412b8bc61c8a094c77b105a15fa079c51b02ad02f62c885be81570eec1dc8722813720341f7407981120a941a08fc8802b01e404d80dd002a0eac69e80eb01be3a740798dae809f3ed41124043a07a1e3411140158136037403c804301d6037c00a8e3501e6367a00ac09b0086037c07580e7015602c405680af01ba056c03c804f1b4e370c00a80bd1b6a0acc1cb8243034e43d4088815703ba13f484a8e450b5216ec3d7873f1b8e20b42c1410d8486425200ac0bd1b6a0acc1cb80150476091c24f8dc8802b363408680bd1b6a0e5c159803b03c6016c84c87610f0201c487a8e6502de04ac84a87ab1ffa005413783c5050236dc17a876d04be372205ec2430521013e04d804301d6039c06e815b00f2013c0258243017a04a41698e4e8253012c0c082f321f5013e04d804302b601e409482430566023407580e703c602ac05780dd00b61d046f28e4f021a00ec87781b11d8221bc72b8e4b0c0a1ea442f87ab050200541d28e49009e4372094c04302b6090c05ec09b008603ac05780dd02b601e405e80f3809a0b4a072c487080102f60f181291da9010e03c82690136056c03c81bf0566010c13984671a2603940708d651a4e0e5c05e804304e6119c68980e11a4e069c1cb80e51aca0acc0f190951c8a403c39f80f288cf011487c43ad89a613ca139c043056603741d6846704e6359407787411a4d119e02580dd0f5a34841798d2701de0b4c6b242f383620e5c0c081d485a70a5487e40438566078c05680af00863cdc68c90d91a26043407280e1206a3594693833f072e069c1c4873f01e6403c84a80bd8476091424f8d6880870acc05680af01ba02340218d19021a1d0405e8d2701de359413987ad1a4206c4760886f1ad6356c30290750f5109ce11d824520a235a2079c0b1015e03743dc885b04de0a0417d86eb0e0e0b4a021c0dd008609c406e80af01e6078c179879881e703cc1cb81a70566391402f808d01b6)) (q (ReplayFast.packedGroup 6 0x39f60828e7c9d230acc7484eb783523ada3aec1050eb93d7e0778f5e9ebb03b47ae4f5388fa3d4a446c479111916160d08584910f0a9c443488580ba22128b4c05522d1456e238915aa37306940ab514f8c5e38a203dc0fd00f53dd6309914e9e3f1a347ba4e99856e3c7a749c05507bd34fe74c8e93081e34fa8d3d1a7235e029a8dbc663080146d622784d523670ec427c51b187be13ca8d7c01d003e46b613c80d9089d46ae3028756a353059c2ad872106ad469e06280c704f200cc227511d892644728d2c16722c9468e1868328a3431ca439a519f8cca1ce28cec62d0e71466e32e8738a3330de43a751978c6a38a23bcc779000200343ca47b9906a00341f742278f72089a8cac71f0c4d41ce074875682170e9401e824300e21d844018fcd07e202ec114403b8486042c01d9195028e02dc05690730451465601d82430f1e3d3c7d58767045202bc03551939f6e01b28c8c7210659463e1838352a31b124415d868f0dc51d5e3dc8756a1a7078c8694e278b3638426d4c33312fd05c60b88da91c4d462e46a88bb0a5a22fa8c4c72f0e521cb468451798c8a45e28c3c6450c72193c67b5081882a451a62cd185210231628c2c6b10d5e314a8c1c5d10c4518ee31d86370ca22b7a31dcae50c76315a8c0c63713a121d68978874a2ff0d5c1458f68a27326c4199898290b344bc6b888591aed44be89c912ea2fb146c196517ba2f2313c3288adca2f3194c3278b0ca2ef0f341e58ad4a2eb32441e48c52a2e718bc322864318ad45c66278e79189145be2f6901d0ded45b646b8f9711a545ae3c6814ca2d3097c14585f922cf079c10b516589aa156a8b1c1af02854586391905d22bf177401a4f1b8e4a3c6c3a2515d875e3c8a8adc3a708a610e28acc61508d13dc60f68f70a2af0aa47ed515581ce01aa8a9c74d0711454608087ee8dc3024c030832503e21c8c1df80348dbf1b7c06c86e09c4b172c71486b11c49453e38e825903e20ac411c514d803e0ffa878c60521e11dc606980d10dfa1b9201fc03f0ee1452e0b78e9e9b430644076814e8133038404c417182f205c46d05149833e443a8a3d1470842109c77b51479dbe10b4771477182f21dc2896c4132259451673286f4a2871ac4303514181d208fc14e8835029e1d84001806aa27f105c2118d4ea27b44f4770842f1dc544f621284271df944ee207841b08323bb289cc419082a106c781513783c63fd23d4c2a30f513e2606980c108ca3e2426351359ac6102c6ab50fb82ce43ea899c0d301821c2423084c687bb009c00b83e10d460f72897d12f085610b477e512f9de610bc77b512d881a354a892c71d0a41447e40987aaa22f172c2f3510d85521ec2711c1911af5369601380171fd136766ce8e2302ee36926cec17902e23672842c787028d3e2601380170d3e1a741ef4f0781a6009c4724ef5832e4212472c69f0d2a113a3dcc013000a1ee245ac8e5116a22c2741c4d11f1122d64608e17094a1a7c45a4d1780ca345c6fbc415084237da68bc06500be345668b84091a2939de3b0880307dd399e35282189c2f230425588ce8f2f0e943cb4d7581a6033c03280611ade169a691c06500c2017c6ba8d230a023582472c8e50e7535be26d85209a8b08ac3c681489a6b0304069910c91cb239429f911691cb447c39c8e1701a6033c032806300be169c783866b1a8a3a0c69a8e770e1e399c12488e49a8b1ce470b911f019e034c2d38f070cd635bc38791251a8a226a6b7c06500be35bc77a824311c93c1e2fe80d301a20304032806309961b9c7418ef50c0a3c1a88fc7391c2e034c06780c100c6017c46486650cc2226c26591171f1e169c6b782431d05393600b80250d461a9c10d4e17a22e447c7c7873901a6033c060806500c6018402f823b0cca19ac265912b1dea39d470b8d5d065e0de43a581dd1df23934155819101ce1ec2895c8c9224b22c41f588bca233442c88c512380c60184890c3050659447e0318061065e0de419683052233229444d83311155445e4608563117123ae2e8862691cb23ac1f588e4a21b1c242654d4580ca017c11e82431a89442e031806106f20cba131c26300fd44163b38809082a0fbc003806c8f43064c3d05103871a08f416b5101853a3fd23abc757044943f613f90fb861a0d4a87cc51302ad43d61d2840b07dd43c61558224a1df12bc874d0e9103d20064008814a1db3d2420050eb8c323b0a873c949126a0ccc49850e1818e03143a586e89f7f064c1c78fbea1bb0e3412582d6a1b7065c0878148a1b301640cf877ca1af137486ac3bf0e45434e151822aa193014c1ef50bf833a052285bc4410b313f167e286baa12f074c84b50a789221a2c1df844e9fff16440e083430a7a3ffc2df832309a6147427981811e55426e0e485c3097a036a3f5c4db0e2b1c54389855b0ab2056421b83470fd619f284cc58b20a1425e25e85c2a11326344a0812713e1420e44b88b9024e229283ec06102ae00a406d507580c608e401580daa0e31b1c3a650638e4e1cd2830c4d30e45417e1e590598b9a179a828c3790ea1413e26d85591c1a1492826c3c90c92179a824c67d1f4a1d12823c7250e6941160c381850096029a6fac5cd1bea19f281fc5cd106e214433e503d8d5a173c33e503585920a22819c5e50ce140c61cd82c50ded40be3388738a03b) (q (ReplayFast.packedGroup 6 0x159c52f8a73236629e2548d2410ada2a4454e91b314c9490663a8c7f2366305a91cc53f0a391c6638c831aa35f48e41a84f078bba1c8a051c0f70145344e0bf84f8992f0d5c1a982b904f12aee78e873495330c3483044178852108c20b8ede94af325c11b8a570d3e46946898a7f0d3a469455686a124822aec34f8f07243610dc53690c90a7a2a648d991af1565344e64b823714ae490434f92551a251f5e3eb883b063649642f552558d3e1a7478386a12436469421b8a7f0ada323460f90c90a7a31ec8d991af192946ce39685cd0d66319c1f5863310aa211c3034d138ada328264bca57046e490434f869d1e0e1a8490d8d13235e325a864c4d52191325e90991a509aa10dc4a591b3086e325c4a151b394ce2a9c633885510fa3e3429385330a3a2a4a689c23724821a7c34e8f070d42486c8d2856d236646bc26a89eb13c610dc633885510fa49541d8844f090a344c2df525589e6344e2938d131f1a30628d9c5670ada46cc643524186e61d428d9ca770ace15b421b8c97235e31fa64bc63124aa319a52cc7250e4e325a52bc23714ae46948734a57846e295c26a91a52436156c0b4869f14b1296e2b38a1294b346cc9204a57846e13548d2855b243605a492d869f09aa46cc52c833314ae296a52cc56d0ace296292dc23709aa46942ad921b02d21a7c92d525d8b9a411c70a887aa4b746cc52150c989e637a41d890c8a367496c2278033004e007c8d9525b818e12140ea85c2a4b30f0c551c12509f129fe9208a7f0aca2a8a920c56d0ace321253bd2410aca159c53b525794ae2f742b68a5a94af15942b38a56a48331f42b68a9a948f291c643856d1549291e2b285671501290e5218b650ada291a521c5650ace290a916c4d500aa488e02884f89f4b1acc6338fa51d3948761868722a37f0c341ac4d1398ce18c46894a8398ce3e94538c6b30e561d1252cc33317b929161b6882b8466468a11bd217243a1a7c3508a8324462914350869f150648744158a8f14b22a3421b869d150a49042e6869f14e229841e485eb106e2144633867d150e1aac11b4a598e6246fc1c58a58905720ac522921d0ada1a7c3508c71245a48ec5ec522d8d3e0cc48d38ae89057291490e869f0d3a3c1c350856d243648dc91684371c5646bc1338c6b105618c492ac85524a720ec7144a458d421a7c541921d16c615b4522521da42e4872927c56914fd0ef63a887750e9a113c85383bd0ab60d34391521d8d3e1a84541921d0ad648ae2b48a7aa43b15a492786a10d3e2a0c2b5869f243610dc915921d1f0229fa90ec4370d423c1c34f921d24571a7434f8a770b9a29e491588551076465c2f48a390c62469c53f521da35e4872927c6a10d3e2a0c2b4869f0ad6290a8d7c093235a38ac2ab91af03e6485401a51a98aea1d12541ca83235108de34f92130d4218a411b8f711c5508de34f92130d42188c31483bf046e08cc22780c7090a0bd438852418b9a18b433085e924822a1a52cca8d14b20cd49278a3aa4a3173c35991d4a49f0db4926c2ef0735492e2b38cb6a4930c34196524789b61472922c0d503a9490e2b18aa2a48320dc4288c66a47f3dec1d042e185e20b8406d523d8c92417a91dce2b06da48e67b891a2a46f15b463452358ad229da919c56914ad48c641d919d0bd148be02680a8a45b0ccc5ec522b9502319c53c5229889e43561de90d4a34f19ac39c4c678b9e1acc33e4a83950646bc8d38c66a35b0c341b6835298cf059c0a08188950700bc01891ac94eb29d46338a710aca2a0a633c5670ada319a53ac5690ac615ac53a40a5809a0292913ca8d0ada31c2912cbd90ada2962911cc6d0ada2a225fbc72917ed48861df85e2a43f153c28e521d8666295a90dc4e302d6156a90cc485089d485e1c18750986f14b429c8c36a42b0c347235213876e12342274a5587962952908c45f1c09483e32a863d1611483624285bea367024c01a813b2365367e1eb8d9ea4170f142e05209835a0e22903c031003e0502902c01f0431480e19989b4a403137401a51ff89321bd2623c5370a72311a8fec5370a7231028fdc63720c530261998c08988714dc29c8c42a3f31c7428e51f78c9e1cd28fac6b10c6e3e5a8f9c103099547c632186f6a3df124437251ed90a647ae43386f4a3d31cac35887449f6b17347da4cc999921ac466051e78d5e1acc62a51e5855244f28f1c6af0d66330a8f0c1271295476626f872290eb17348ec905e90b321d442c51df89be054c29251dd81e241e28edd0910735258619a8960a3b30f9434051d78d5a331a8eac3eb0c0d474e82387350e522dd28c2d18518b547463588e0187d638028e7c3ff0c5547363578f96a397215c4498746a3931ac474e51c78c063c6a689cd1320c54716322905ea38707b415b827e98730314061827f005e05b2294c5350a6e14a461c51c18a6a14a44e541db8346076a8dfc33314b146f615d86e4a1df03ac8774079833201e2800c0eb2001421e08890868217103c0854e258c5e389201fc0e1007d450e3959142a20b03ac8825103853e440a89ec2430f61437614f90dc9c6b03c471a4ea180b63a822c1c4750b053f3e0768fce8f5b067c3d6476389021d8a021c2a900853d6e1208f5aa1830a74860508189324202896c41b225944ee89d913ca377066c0b04eb189023ac273dc6311cf5) (ReplayFast.packedGroup 6 0x4a742b18569182d4d160e683a082b7062c0c3811302b54bfe7a2933500694a3e26e83c096df462497f494d96de4d14947894ca64f08449935375866e256c9b9c56312ad4c560c58187025a4c52723c3051c8d0a161368284a6e3161c708536f87d6339298ac08f0069321e98a8c86a6b7024c9ad536d836a0d4a57fc56315fd4dae24485a6a6d315c470842f5817e032c17a530182ca4c029b3c2af04f54d9626d8722a6bf03649af5363855e09da957c0c3255d4d860d58156a6bf031c17a535d83ce09f29adc3b100694d569aa8996a6b3036413b53578292002441a5355866a259a9a9c2b904fd09be33d826ea6a304dc9a7c4f90e420c7a9a6c4f91f921c8426c8f1703ca4d2e19683290362055a956ceb923b24ab29a4c0610069337e8c48cde9bdb12ec6f65347857a08e29a2d28f13014d0e944855ea6830b04374533f89261002994d32916954cf62818ef49d730c14391494f8682253a759c33712cd35266a48eb3081e3ae299dc40d1abd4ce607284690e214cd62718165266a4cde732855ea66b15642ad844f02ca3d22999c1630ab54c9e7909323264d4cc698e8722a4ef214433f4315a4ee0c52997c32d265b0474391532b818a030c1c453299a1a09b45e45327825a0c7a992c12d00694c8e184830b00694c76187931ca607018c0689302a6431434391531f818a031c374531d862200d298dc48909894c663748710a62f0afc11c5141939214dc4e64ba980b645025d3cba717514c562b1856518e54c4e97a89c2a52f137c1888722a5173c5c01a812f09e9311e9458c47252d2bf657e8bf0a6231474987c72106514a964e28a330666265a949d2930a7214dc5e8528b98ca334c29a8cf0a3834704952477980ba1de25b7c9952516270a4a6c33712992bf657e833116dd34de0b1855e9a5734dc127824b048a34aa08ac115022e1c8a986c31106514c2e19889c4a61318ec5718c550c7e3182983c113030d4c161ae91c886e312941b8530380c2033c1c4832ea603138c2ad52ff8e4e33821b8c3c70a6a3ba21b7c36f06e14bd697a852d136d4bf6270844ea5f71abc7b752f3a5e627e297cc88f1072416297bc9f50a72274a654c53913d925ce4b8852d12e530de61b8c2b0a6632a297acbcd0a662f9a979c9d70a56281a826c5cd20994bc6823873506662fda977c1670abd4bb623285c699bf1cac66f52eb886e1a02735c3af0805130625c84c11cd54ba68328264a5cf18cc68352e58c92192c3218ae2a5bb0f3496e52e3861a4b8a8eac6ad23a939ce2c38e72a3d720e48f552bd87964af2971c1671ed14b862a585c0a5bf15c47d452dd8796307a6b2cd650e9912f60db85c2896f12f425b80da9da70c3476952db8e46457e2ed915ea5b33c1c01a52d787a213e2936c05507be00cc10b4ed3a4da059c26a8ed2a5ab07e41038034a5a73da40bd831ea5531374723526da4aa4aa40b3830d24d94b462ed8034a59f190c95cd2b91e254b362d1874ca597192c7f9c7351e3a3f0a432cff310c94b2629f873ca58f17342688759106e1f4c73784e706354b162a3873c96e3158c5b852c3901e20fa801d0031f854b0612a8738a57f014485a52bd8c8a45ba8e5d1cb2577173433f52b9a5723f0a769ced3192d4ae63e28840a56f407437d52b58b3e11042ae526da4da325a7eec0651fb94ace82e83dea56302ac20352a5a54a2722953d2a713994aa60b392a88ff71d7c3fd52af81ae1312956c4dd1e414aae26e8722a5530c1c7b452a78a5627f2952c52f13d94a8e2b88524a5430b3437b526d803a00bc9364cb790862192643ccb70ad2321a8fdc56919052db616682cb15992d8e2b1856516c52d965b6856916c932168fd8c84a4ab059c8d651fb8ac615946384c85996a15a46424e65891e113a0c2d2551cca47ea07ac185031203d4053529f8ba21c8a94ecc130aca309294dc59b1ce54a6629b853913994a5e65b853b18614a561658284a5274a4c5f4526d828249b2949c53b17994a4689c89d6a51f0ccc19a8950a51b284c4eb853513f14a2e1988964a513123c2d35287811e00841aa4ca38c9e258a294cca30a5249dc4fc4ca399464a249434ca3994632d42998c24a51314b429c8c32a50f31142958cd6a50b055c197528380be018c1325281891e12443a6527f8b9e1ab433f5145894e451293ec98b0a622622936d26d06a6069c0c24b5b8c9e2d6a5bbcb590c9e2dda93dc54d09e50d561a9835501220c4a93cc08f01220d5293bc5310a76272a93ac0bf019207747a14315939a14cc4fe431386260c5401a5273811e02340c4527182ce4692937c373073949b60c2818901ea0772935c3c1006949a61c1832aa4cf159464d4e9d8762113a716c5cf0d6638b474e439f839a0e7a932c2330ba2498e32f8624a4c30db48d1525f8bae1744876525b89a614fc27952558d6218dc37a52418c4e189491cc49507fd48460f48212a35f0c348d751b38cca1cf28d2c30d07060d4a54fc30d07060d4253dca7b0ac6159c5444a91861a0e0c8d74a7b996215ac54f4a7387d6450a52bca7314ad0ef61b6839c846f08dc8d283bd128a1a7c2b689e494e7159c2b28a7a94af32042b68a9e877b08dc52b83bd0a8616fc2429211089e13541d884f2877b29cc34f83bc94e7295c7c0823709aa295c34f921324721a7421b91a514ee46945238a910aca))))) (q (q (q (ReplayFast.packedGroup 6 0x36e402580a881f33e045098ec70bb2283c2ee85db1f2241c40da86c71546282c46188c124c6256c331869f0d42277c732897504660e141c1862904f2268c249826d01b60bc44e687110c9203e46d8845b1d45498e7c094629d8f3b1c7c08a129d8f1b1ca2e895b0cc608cc3124aa38d462a8a753c56909aa27ba551c69d142251944e68aa30c9e3a9a551d46515463a9e39c8a1295472a8c4ef869d1422273425384c328ca3b1c2e89457040a25d439894670a9a153c9318a990da2268c9b38a0f04da3a9aa33c9cd11862304781929928b227bc39184f307b20f4c98e545792b6518ca32873895472a8c34e8a1128ca1ce4509864f13992a8e4e6869d1422515c43387d51546256c16586a512e92a8e4ef85d10412262c2b489ef09aa1c8c18085fb15460c6aa2bc69d0986277c50884a728ca174437a86ab0c46466c50994670e46515c932895aa8cf284ca2c8f030a161532a32c65f0cba256ca31d45d142551861ea84f2a8bf13cc4f75287a50e00d2a2ec8c311820cdc4dc945b86f241448cc839d07364e7624b939ca8b314e418a84d313dd515e19a830513154ade95b85eca8ab16943a8536d835e4db28eac63923a9347e02b805900ba347a400c0e9049a1bcca0843cf874e10ec40083cea8a70a3417b523da47a14e455d54519f9214f4a27c05309e5513624b942ea31b1c148c6544b8226045c2ad54498c5e1ac43958f6ea88f4f4c5195445855208a2a21c603280d51067b982791b961a5c10d51ab890246aaa1fc0df00dd50f636f86e3092e1d42a1dc2bb04fd50e62438404a7374e6c3a854358792179a6f3c5bf020617026edcddb1b15128e37284a30dcd378e12b94149bbf36446ef81731bcd376e6f181731bb52c26a1a943928762c2c31b8b08a87718c43218b0ea87318fc325865119e950d6a1a8ae5161a191458a5435a86a3184a1bc64d1a0150d6329863aa86719ec4855431849a01caa17c2c10dc950b611f93aea85707cc13b54298a861ceaa13c4190836381aa12c61704710b46141829b05a1508e2fc93faa84307cc7b9541f8c261c8aa0ec4650e1a0414263485f86b6217a74ec4851d39506e21b8558a83305b4a09c01b2825505e0d7816ca82b0c9c1cc4d9b8112021c6cd4f9d85423e7471a541380620f7a81bc191206e051aa08c29b05ad503e07f807ea6c304649b0540d891a0edc203540b842a42d4a04c30500a20c7aa03c7bb07e2501600680131fe9500e4db81bb127950064e28a150376252a9ffc3b11cc9498e11992628d83120c360520d8b16156a8edc589241a1562690c36f23b634829fec47109614fee02a821aa7f308c406d53f78bb60fec31353f5826e3e1a9f9c7270d661d121dfc71d0ab6157c1df8e64a7e304dc6f453ef92ea14dc4b8497392e625f29f6c6af23d63f0a818c6b11c524f4c41c835b10ce40c29f5c4a707924fa637a901d0bcd4ef69de8e0ea7cf08cc3138625092a1b9415a837507354f9632183cb0a7217b478e91f6a7c71ac48a7901d23e14f86119832ea7bf176431253dd9e2e13ca9edc37707314f661ad821f06514f5e4248892a77b0d6c9de53d5889a15629e9d3bb23914f463348738a79303c423a8f9ea3db47b433e51c780aa4d6a8dec59b0ee50d560308355023200d2839c29d20e544ae0d1816ca14b03c4852507780ae41da87ac6191e5142a6239850121e93bee07f805f036a42a2743c091056e036a70dc47907520fba6ebc1970291373e34791bc807700ec88c88bd114a442c455833311a622d439c91a70cca19a42b8862d119e44ac46488c511621d3439785cb1c2e1aac37a8cb70c0d348e074806e8077348c01d87310a99348e69188c08077034c06785a71182373c01d8d2391a64f2445a403b917a018403280630a62235c9e48d231df63a1c70d8dd7238e00ea6e7c023002e373c0a04e5b85520d8a6e7c0d3019e169c9e888bd114a22d446088d31a4614c42b384d50ab6018470d8023002e04ec0bd817f1cb6373c0c8803906660cd482053d1a79223029e7c6790dc5471e30291c6a79b103c77553cb872e09929e4c8d70aea22f29e3c7e906894f16031806127871c7c19653c186061d629dfc5030f294ef6162839aa777223c41c914ea1fb0aec0f990fca773188498b53b79f0e0862712c72b1c49441623991049c6b0a8471a53b5822246e26a5c0331a953ee61568fb89fc701647f1479983261e629d9c29f0efa1f3c86e5349a65e0cb495593489fef3fdc11453b1884200f403653af8f5e1d9c035800504491e5688284151e9e21b400880030f293bd60438ef4897712ec361844ea75b0ba416e80da9ed7014c7b5813ca7571d341608750a753162c3a853a78b161d329d2c6dd0e9d4e8e08283a0a743040c80c4d4d859a0e52366c6cd1a994e7e169855ca73b0ad4746539b86fa0dec06d53998b16170a8fecc370b0e47f4615853b1961222e4459046a72f261c19a8956a72b031406386e4a727035406b86e4a723023c049855ea67744ec6aa933b1aed4e3e0a98521267e147a9c6c2332717054c1965287a63a4762863c08f0126032486390129c8b023c04880c90196391494353898ba24e129c3c333114d4e161199240a70707446d75381918614ec459537f84a20cba9bec71f0655337e3928cdea6f707440c55379836a0e229bbc5590abe16640d780daa53b) (ReplayFast.packedGroup 6 0x35ea83cc00d05421bc4078847300ba1dfc83c88232955212e12585ff08261bc4078847310960fc47fc94ac90971bc4078841308e6212ca56c81f2959212e1d28d890026001c37882a101e252c416a82810bfe104c803900f109601bc11286571a2236042f2804904a642d2a58c5ff08260a8437880f108e61f2c3e387d11ff220444118e4107ea1d8c35f90a5096a0e8c1d485750cf211446c68e651b2552be6c282a10de211cc11d80f1082a52bc6ca94b30f9e0b5414082d721ba0e4c6c38d7f034e52c2a59c80b0ed23904003806ea96346ac6c082bd071607942ff884d105e195c35f85e50e7e1e5c1c48d891b964feaa57c2a101e208ec20a91ab04aa3602a56d0a52957159425a54a985ae0e4c6bf54a79e4a3442a52d05d0069528e156847707fe100427e851b0a2617f46c98d910e86068435f8583105a2172a50c0210dda1bbc6c78d85056621ba8dbc605074a12041fb507f89fa146c8db8d930996120c3a181a120fd42868508524813f027c0c5549f87061d3c36291aea5334a646aa84151dd14a66204840f1ad94a369469141a2824a6429d89eea93b3e1c028813ca937142c39154998a2a07c2a4bc0e70379391672289faa92b4c741954e0393d2261419989b288b3115c6fd445388a6380c22c8d8e88a711742298d8ca1d303ac87493e6a92712549dc86210066101aa48c01f0801523e2418834a91301541f1548788a64f9c33d881d102610ea9fec24300e54f9e22993fca7bf0aac123908ca70f012403b4e51854e39428f0c169231d1b0e36193dea33b0d5c0d683509c8b47844cb41bb92b625440dd892c9bc3047c0b64ddf882a10246ab4da3883e3bca457c56b0ada31aa454c91106ba23ea451c13724e5008672288a300423e1a451c8a3114d05c60b88dde91473ebc18b8029003205046d18e45233a1a54046808f030622bc69391ad113223344518de11151368e722919d11a2193c9c38651011a023c0c38317003200a409d88db0d2e023c6d188af235a233444f88a904da0814451538791a2467432188c6915f0ccc4574e79a70e22ba722c093005200640478faf1c8a04f42af8721063e032405f8e4503aa023c04981d70abe1c8438e855d0b764334014937102ae37648ce80cd005a18b4a4386a10d361a9473393e7065a101c1298e78a90f006401594870d3a086aa43c0bf1c8a03240ea81d7011e024c2ae802926e2055c2af87211f5e1c742dd90cd1bb20cac196919d017e024c00c80910c5a521c34b8d390d2608cc31080772911521e1ad80190056084c9f387311196234446c918b23e939e642c8e791211391606580c9290e074401680191bb239141c4808f0126157c3908029291b3d14a45c1570655522642c92e51209521e04780930abe1c8406480291e8a055c05f81dd218e4c561bc832a80433ebc010808d005a00a400c802b027a4c540a05485819a00b41ff50c7819a431a9c8c08d011e060c9c849218ad22482a41c56d123949de38f86228f7f0a1413692770f7d52061198264a33b467446a465b8072196ca1f884f0ed5451e316841b228d4e466d188989ccf00640158e669bb71c849c84d9d9b3a376a490cfaf12413f9e048808f070646fa69cc0cd0196024c0488fe69a5334a433d8d38a8ff3fe41f8547d8466189ca3dc71f06513776048808f1bb951e601680191f5e0f8aa3bc03109c2505e2af94170ab1490e55d9058a47b192491e4a8da4862a32a3ac5670ac62a12a39c4410b1215629f5c64527d551c62cd874ca8df16242e1546d8b6206540e1546b8ac6284a65ac567196951a62b88dc2a8cf15ac49854658c5619b2a31cf1d229d517e4a9864912b951763158672a8b30cd44a95457866a256a9a4c33512b94b4629c8982a57307442e0526384ea38aa7d8cfb10bcd458e3b0806aa237168c3ba50038a6e28327cec0f11f390d26181826d06913b1e8018e0e9d4f09b495c4ea38a1e3d1a6d8c38702ad3526194832d03624cbc830815695470de443f49a389aa13d407cc55f22c61562025c04b0d4e25d434c8a0f1b6235241e180f914222a8c505873b1426190c4d190589b63149c7518db114253a8e02586a712ea1a6450780f914222a8c50587390c5a3f0c4d1c8410f8a230c460945b13723c4c133826d153e268a6dcc1f304f1352639d8a13139a35246d8d45d12b62a8c50580f91422190c0258699141e230c4608ff30e5227f46d8898b066626e48cc837920a21b6c36e839b1d1a0e726d8c233060a3e1c0fc8207065a044496893489a93516429c945e8097012c4ef845b8ad227ba025c9df1d4e3524509804b0786277c4e68db1131603e450884a71546282c07c8a110c8617b441c88670666116c37a4db19546012c02a8e4707bd352602580551546012c21a83df20ba0c14551919f043110d600e911a8097012c04bc5dd061e1c8a025c4f309f2277c07c8aa31416012c21a8097025e02a222dc6ab233226e221ac69b141e173429389df1422273426183c90c8a129ca1a8eeb107e1994407895b202e10c421a83e704920a4c6a4409789f2277c46188c1012e00d409a80a98ada24fa04bcaa3141603e45088a130c86012c34d8a0f0b9a13cc4ef85db139a130c2a683c9094e4fac1fd8eeb0d5619dc12a862a809713e4505804b026e04d410d404b92ea277c508893f012e273426183c9094e)) (q (ReplayFast.packedGroup 6 0x3fd441a800522c51546032802101b6393c14c82bd0566360c6c08d850112078c79d822501d244043d985510fee10b43c18d8f0cf652fc6c645798556091c2378493090e123435f8d931b1e363421680eb297615e425a551b80ee3442a8cc495080d545e01080bb015e0a64082908b10de122c2428d8b1b2e36342ff83a92a2a427c68842278836091c3018226aa2b03f412b807eaa27040424d54a382ba15b421c546d81d651b28fec25704b636144258d9484bb09746c251dd803e3cfa0e2c1c50299456e7068d8ca1e7109c857c401075e36227e2c81322b53cee01086030c02362c8798d969da342bc6c74e65909e131a39bc34102c103c66cb86f108ee03c42fe829901b213f47328d7b00b206740078d81056e360c768882f0d761afc33d87431b1a1cdc6c9400f833a01646a28ffb029e403c007822a9a8b00240058d449ccb0feca514c478112078c880823b047e01fc688473787f614d46cb84fd0bfa022414c80c50a36161c2aa8d7b1afa01640cb87371b0a311c98d8e651b1e19e437880f11f89311e2fe85551afa1cdc6c28299188e11846c7473785320ac46c081e30e6d311e0788ef48e6f08ac3c690da8d6b1bc48ee45359b2e036406284770902120c6c78d8b1b26143c6c885350d2a161c26545358a1e37242c3859b1e761cdc62386b523fa317467685351995057e6bd819f1b26065c6be80b90bfa13f40f18d912a26361c1598d850582365c06c80d1019614841fd81e9006a047c7a68d9502be15442178d10aa270a640ce916b0455544679f8d10aa1f0644a87532d82364cb2a87cd7b032654361938d86a47304146c7847108e611d423b8d8d1b16364c6cb83b70a3648e2870c11f23b200c404780630c3a11a48ef8d471dca1a54870550b9afe434468855098f0e0c9c0a68d7aaa0f106c6ca55058a36364a797c4751e5d5406347855e98730d3c2a98065036a124c72780dd1872361407e8d112a02540e89e8d80aa033a641738edb064253fe30f872298733c9ca7f834f0aa6124c0da8e4f01ba0ae402c808b08e21dfc40c8c391b2244742878d8908ae0ffc1d3843b00663f1e33c827e987301641a780911f8e05bc74f8c39003600c42ec9330a9ff0164706933f1c6636340188d911d3e05bc7e354fd89fa45aca7e860121be3652a7ec2ab045153ee008801302921e3411254f99012202c7a78fab0292003c11253578476503a40dc81f10363f849ab54f7882a089c2fe86030dce1c146ca54f580be03f406d43658e7e0cfc1c18d87071e0d92a79c4150832363c2db8d90a9e30cfca77c16f02d953b60c9829f1069427e20d824f07e2427c03954eb871e064c04482a50ef63efc3f9816f21c60d8c6be833f02d953a604482a51ff5424e14e82a31b0a424c6c154e789161d2c2db85a6a9cb0edc79154e38492093c6c28f751b29392682e8e48a9c3018c035803703ca00f401a905d1b11537e0c68191031e35ec6be85110232055aa6ec3271b01536e0d98156a9b31b9c39f8580a84b0a6414d829d0542360c6c08d9703da096ca1254d788263d8c6ca54d58726070a2bbc5770969534e0f2825304715346075806ea99f0a7c6c354cd9096532e79b8d84a96303c437984b49e8310542048d111e82362283cc249071a50422bbc4150902218483d83f520f236342bb94b11b2553261278070a98f3f446be54c5874e4e1c6c454c3810e3f6a89bc089226d529602a8195032606440c78d931b0e35ec6be8061011e04642a9832303d25292a60c2291fb63f340009162a973090411f8d951a2252d486f8d8ea96b212c6ca906d1ec63442836c0f1055608fc833c41523553a7622f8e9c9eb703b40ca827a909f117c6c4415f8926057c13d80f101da363c6bf85bb29721a7c836415f892606d4377860104820a744278d7d032e057c6bd484f909e360c3d487b30fee1aec33d8f278aaa3632427c493036a017c15c8e4f069e03ec2a98d7f032235ec3b7809f28551546056860104821ea43d987f7109e19ec2a88d8c909f1bbc300824100420a743c1848108ee120c23e8d8b1b1e364c6c68065109e078c6c182b90f6a35fc7ad8228909f0edc6c986ef0c021aac120862d053a087c11287b3109e19648338d111e463c9c75185150c4a364427a85d923f9419e7e6876128613d6e80787cb20cd09ee377860104820a749ef8089010e002c6c18d7d1eb608941a782b905021ecc13d87f70cf21aea9efc29d00b63fd43be900503c2078c41782811b061aec7178f730cf20d2c64b404f8c02013c9ef45518482063405c8551093252fc72b8d7f031e0654a5a54bf891a0194377860104820a747278d830f521ecc7e687f70ec21aec33c921308be36243cd90651a21154637786010172063414e8d8f1096362c032848d076e52f46c385511c9e360c3d487b310461fdc85286bb08a219e422754bd83420664a5ad4b51b2515466c7884b1b160edc03286ef0c0202e40c68021053a52f46be8197033635ec6c9851b0aa250340ab801b266208a42ec87b3077e208c22890a4a97b180435580b90aaa155c6c9819f032a35ec6bf8119297a3a7c6c187a90f66208c3fb84b50af21afaa5ecdb5039a1d34995404f8002002c02754bb811611c484650c1a18235eaa5cc0f11e7a363aa5bc7b11af552d62aa8d7ca96315546be8199032e52b66c394ab864e) (q (ReplayFast.packedGroup 6 0x140c44447839e6e3442021c043097734440b4c0c320c903a623f87831b15010e0748d87036206b46bd8d7d00863d3c7e84043808636540748d87036a364c0d681a71afe039c25d8d8b0f0635f404380691b02016c0c681690ef51e0e241847b0c37365c30d8d8c82d301a46c080d505460a740b444bb81d2361c0d68d7d010e069c6bf80e7036a364c0d88d7b008636540348d81031a035423f850317524cf46c282a302a2360a074c0431b2a01a46c0818d01ae030c15480e91af606ac0d981a51afa364c6bf808701ce12ec6c2870f071e1e0c3cf81c30b52132a3c1c0691b02016c0c68ea5106a3634241847f1b2e362c30dc3b722b112ee0748d7b034a35fc07381ab1afa021c0d98d93008636540348d81031a035c061823f072212ec0e185a9099601a46c082a900b6063437587031eba365ca4787c6897703a46bd81a51afe039c0d58d7d010e06cc6c980691b020aa402d818d0f3e1e9441a93af08fe17f4a768d8a81d301a46c082a9031a03a47dc8d7f01ce44f2074c0691b021e3c7d5824300d236040218d95031a0354886909501d205a66c18d8502a30a2c3ae404380d23604123815101ce35fc0d281a3034e35ec6be8d871f72010c3c78f4f000a3eac3b3951d0bfa51120a8c4bb00d23604123818d02d2362c301841b280e0aa46c3815109ff3edc039416982d2363404580691b02091ca938d930976063406b80cf01921e0c6cb84ff1b22375c82d806b1b1200dc0028e55075e3cac28585fd0c361c8c7fa910106260a8ca8fcd85255f39a46c14dd7811601a46c08761200e1e1c75091051b0d13fe0348d81048e549c6c9842f00e61d8480387871d42361c0d881ad1af635f427f8e4b1bad05a60348d81048e549c31680d51c1a3d1c2fe92af1b1200f4213806f0ec23f343d48d832a3e384426d81692a4b07cc13f551f8bb21a3c31252af876e035c061845f11ca131a25dc0691b02091c06b80c3016254946cb95271b2611fc23d8d8b1b1a0edca8f84271c1a362422f92af0976131aa8fc0b12a4e364c23f8d8b2a3e1d84039552780d236040c681b3036a35ec8868d86aa4b02c405d80691b0206342418d93036652daa8fcfcd017601a46c0951f0bfa08a2a90c27f067e0582a8fc787016201a46c0818d2a3e361ca768d93036644346bd551f834e06c40d681b51afe35ec7258d9310da11ec27e940d1b1953b623d915aa2c7109c20d8d891b161884795510f84a63442456c0ed01d2542a0a8c18d036206b40da8d7b1c96443c6c9410f8542547a034c06904660544688825104aa36146ca80e9021e1d843cd94311b1210b420d91631b1d043e0a8806904aa3654a908d931a2209446c280e900ae06343f68787220a3ee46c38d7f27b60a7c1c6810f06d235ec0aa89b7115a15eca76551d80d601c407584270836363ca63cd8922c73cac6c54fb9834a068c7dc5105836206b47dcd4c71af5253e2028d8a83df15346c8415184a601a603491051a2101a60a881ef034a35fc073806900d61d9c3d287e303de06946bf81b31b2606c46c38069031a05544ac838f067a0ce40e18951062e15d4828935482a307bc06780c9007a36240f2815083df44140f747798c3208e20f7cd7b00d2063406a8d1103de039c3bc8d912a4e05347a7876700e610bc20c8d9521d6362a0f7cd7f034e361c0d48d93034635f403480d503de08e4a9285fd1b2e3f4424182ad0f1e54743fa882f01d23ee20f7cd7f034e361c0d18d7d00d207bc0f6894f1b051de603487791b2e0794a9247799a22039c0c694bf2a5200040018fe305420a9c3bc8d8522c6360aa94c06901ce0634a94806b00123b5aa94c05700d206340738eaf1faa35f415681ad1b0d549e06a8d9109fe14046c98d8b2a4243ac6ca514d81ae030c8a6807680d308ec0349105818601fa86ec24b1b091a262408d9680d30354a938d951d86549c6ca8d110bfa185c30c8d971b1612040348d7b034a35fc07387971b12033c064823502a30c940a88e4880d3549c6ca86171b2e18646c584811a2201a46c981b5035243746bf40699b16140c6cb85fd031a035c0a687911e9e2034882888521b20fdc6c78d8d00d2103c1d1800d00223f8c6c482a708be360c344844eaa4f093c688552581aa08e430b8d952772362c061807f1a22106c4a955239ea20532a90c1b3036a06a46bd810f1afd253e1ac894ea97f1204241847d1b164ede6c98ea31b193ee67dc8d84a1b3140c1fa425b8906096c12b8d951b0a0a8437780ed072643643e782d6a1bb08ec3bcc10f1b2a344407380d503ca43ac7618d8b0bfa185c6cb84810f2e3624383c0550bf24eda087cd11049e043c6cb8d1101ce361c3bc8d8b08361c1c0398d930ec206bc82bc787298d043e68880e7021e35f40d794bf049e361c6c9874301ce06347f587f520ad1de668880e7036e07946c3818d0c424ee457c823b1b0a0e647f58391137a1f3c3f2833d0c6e4372383c0e7031a030c06a841b0a0611fc3bc8795055a0a7c1528d8f1b2e36146c1870704a23b6614582f8821f52fc0878d8b09025472087c1e5021e52fca8e847708fa363c76c8d8caa3f1bbc16b4ed9876e063406b80cf0042344476c8d8900aa3cac9ad931d0c3e47641ff551d821e021c0c68fe2a97f0a9c15682a11b06361c6c29163870239a279dce551b111e0e02b82ab0c02) (ReplayFast.packedGroup 6 0xc400d802300523604154829d0546361c6c28d830f3a0c4c1a7917f1b020a8c6c182a91b0e1e741a782ab1b2e138ca80479d9b020a746c2804300520a643ce94f51a220aa46c380231d2235fc06d900b1b1e0a8c6c182ab1b2e02ec0578031005e09fc7b9868d05d236ac18891d90e963fd43688d93023a54646bd93bf1b151e766c082a31b060aac6cb8299005e1e7413f83110d1a4cba3cec2ab1b2e12446c684951b160ea424b8d9300460a8c6c1829d1b0a0aa46c380bb021200c400d8029067e0c4c1a78d7d23761e7440c843f0cf245fa805c2ab1b2e010c24590929feb1a3439145798c020aac12382250f66208c3fb85789f8b19ec6c14fbd80b2016ca6e8d7a9f7311dc240847d1b1e362c6c6809310dd3ede6bf80dd1b0a019c0838191057e010c12483931fd61fd41b28f25028e3d3c3b3807322c6365479bc6171d853c960c881090006392ca7790409a470a946c14011833a0164077876110060024008883505520a7c6c08d852a2a34446918af89c6f159c0e14d238bfa18844308d8a9873067402c80ef0f2222243b0900710061e1c0a6814709fa0024008881d1b2e524c6c5847310c253a42fe8edb1b05222607793b11b1241740368415085a10ac6c58d951b223dd430c949b08051e460ce805901de00040038003028e1e447f08af9101a17f44308d8b0c42365c40ec477055a3fea139c05b03c60224077824304e642546be900f1d4253a46c9819d1af60464821881ba22a36420a8c2af02a113fe11f8d2280f7125402182b529ea0064010807b1b29098e082826289770ad480c426f81ce01b2110c7b31f9a20343b083f1000e01c20e2c38b01de0e5c6bf81951f7a51b20d7c88d1b0506ae153826e80f317f403c81a595f2360203ccf631a2217f423980ef00ba010c3028d97092e0ad43718ee50cf2361c076909101b6360c04781e300f235f2076c2a900c235ec0ce913c80d301a400f81a51b2a3c9400f807b1b0a43446bf80ed076e363404583af1b12363c2298471035636442d9841d095e3f1440e41aba84a43446bf80ed1c66537c30a86191b2e3604378805b106a0e4c11e900a834b01a41db83af1b1206946c7846d08a6107c4e341a580d203fc8ee4069892643446bf805f00864cfc1ff84fd0a1e146c6c88d7b00d2360431086191b2e365401081a9034a363c07f93f9281d069623b81a48353010c14c82a1035506960c8805901de16cc3768429103612d2034c49307fe146c6bd851509fa4cfc02f80691b1e069407781a91b2a184430a8d9705563bd46be8047011e4cc20d4c1a500d2363c24990d11afe010c01080b503520a6414e81aba9ea36120d4d33f0bfa124c1ff84fd0a3635ec0c881691b0e03bc89b8ef51b0630e46be41a580d2363c8688d7f09260ffc28d8d7b032213f499f85fd017611dc6cb91591b2a02d40e24169a2d6511205ac241299501a68688d7f09260ffc28d8d7b032213f499f85fd00be010c07f80691b2e45646ca802101b6053415d878f1b063eac8694069a1a235fc6bd819126ae53f2021c4bb016a010c6c780ef02d2362c0348d8101ae10ac210842d1b2236246ca8f291caa44742fe861509fa144c6c98d971af603a4155800f1dea361c0d68d7c834745646ca40b58086363c05a84711b1a11d46c981691b16068c7518d908347010c6c780b508ea364c0da8d87036635ec0d48d7f035e392c07785b3071e40da05ac0431b1e03bc0d28d7f0346344405a8d87036235ec0da8d930b6206b472590370726532a05ac0431b1e03bc11081a31a2202d40d28d7f00d2360402d818d05521dec3d281ab1af606cc6c985b1071e070a0d5c0691b02010c6c780ef016a063415481691b16003c7ed84fd0476453205ac0431b1e03bc0b48d8b00d2360406b808b010e02d46c68d7d076e06ac0d68d7b1b0e003c27e83fe8347010c6c780ef0346021c00080091afa06ac0d68d7b1b0e464c2bf41a38086363c077822100d236040c684ff1b2a091c84682a9034513fe0d28d7f0086363c07781691b1601a46c080d709fe365c30a8f291b12222415482a3053a361c6c18d85036a46346c993b108a616c471b48898086363c077822100d236040c6908e89ff010c6c780ef02d2362c0348d8100b6063406b82ab1ff6401c9d8806d1b1200dc00183af0bf20ffc85984fd1b92053c2898d7a834b010c6c780ef00d236040c690d1034a069c6888d7b23ca361a077c0eb01de542a110c5fd044234440b48d8b01ae030c8ee8400844317f40b48d8b00d236040c680d70442100470683af1b1a3624045803d048641da110c0691b020aa411081a39b0e13fc882416980d236040d18d7b0362361c15480431b1e06946bf80ef02d2344420a84731bae18144448d969baf090c3ab48898086363c0d18d7b034a35fc0778473035635f4043818d00d2360402d81b11b0e0aa40d98d930b6205a468884151e5e1bac3bd882d01ae03542fe94d88347010c6c7847300d236040c681a31afe03bc44485031b2606d40d78d871afa392c15480871fc522260218d8f034635fc07784731112361c0d68d7d1dea01a46c0829d1b0a010c6c781a31afe11cc07787950f0522260218d8f034635fc23980ef0f2a34440348d8101860aa400786031e6a36520d1c0431b1e11cc0348d8121a2068c0d481a71a2235f46c98d8701d6)))) (q (q (ReplayFast.packedGroup 6 0x46408e82a71b16124c2468560854f0a9c6c7828d1b0209d40408d8308de016c08c8d7d010e095c08483ed08d3365c24b84911b2636340cd83a90ef61dfc7e9881929450fb60f1846f023235f412b801b21e218143d99137101a066c2348d930752123c6c642a784ea02046c1846f018e05746c3828d1b0204646be82570052121c76084891b16365c6c98605033644da13ac119023a03bc1f6408188de0a346c081191afa095c040819b031e364c6bf8497092612248688d971b16363c68886051e82375a040c46f018e05746c3828d1b02016c08c8d7d010e095c00d877b0efa3fec3bf8fd31f5620bc7fc881904ea365c153848d091e12146c58d931b1e18142348013074a43c46c4823b2972361439b86790ec61aec6ca86eb01020bf40e28d108e6f0424017952088d3031c4309510854f04646be808704ae11bc1468d8100b61dec7e9877f103209d46cb8ffb1ff2031c084801b005e3634153827f067e46ec6c984930912362c6c7860520f65442153cd8d08de021c12b805b0efe206433c869708de00c400d843f087a0e9c22883df1b1109d62378109005e125424b84911b16364c6c691bb075209d20aec4691fa6057408c8d7d06b6047408d802f0e6e0a9c6c147378332042439b4581808609041238d8529ea3442153d501054d12fe25f8d9308fe362c7089518897f16046c584731b1e12fc23c8d8c897f205c25f90a70e45160628d951888d305740dc81191afa06641468d8100b6021c08e811b04ae00c43bd85811b2611a423984711b16363428d8181281911a6018811b023a057408c8d7d0332021c12b828d1b02016c0dc877b0052008c021846f01b616046c987cd0f5e0d6c0178d8f1cae42ac07f8d7f1b0a34441c8823f05ae1bac2348d8b08f2363440b85fd0f52360c34782a6902f1b8c35bc68b0e45160623f8d8b08d3060423441b9804600a402180dd01de036c2458d8e82bb04646be819906b60a346c0811b04ae04240118029005e010c6cb86b701ba03bc06d8d8f090e12242428d8b1b263634302874302ba217440b86c1111a19e41538d8282bb03bc6c784891b2602c47e9882d02ba16040b785a903723d546bf46b79b2e04646be8199051a360402d808704ae3e6c7b2877d0ef63fec7d5882d1ff21adc27e90191b1618141fb80130455406627e81191afa0664018851b0a26364c6c887430b0603946c746b7823235f4043825703320a346c0805b1eca1df44178fab00621adc6c990190c0a100c6c550198e860d6c1468d810236046412b802f0d8219e415390d31b051ade1468d81023235f404381991eca00c435b8d8b0c0a455c7e3d4b904861e0c6c24f6582360464241848108fa364c6c58d8d1eca50327cdcd97023235f40cc835b051a360402d8087023a046c12b8109005e1c8c2ec82a71b060d04562879d8f3a1dea562c11b023200c424184770902364c6c78d8b1eca3c8a3cecfd302c10a9e1a9827e851b04646be8087023a046c12b83270e46361c0cc828d1b16017415382331ee617646cb9019238612046c183410f3a1df43fa90e307160e341c78d8522a235fa3ced1c31b06006c01180290086037407780db00ee363c2428d111b1a538c33d8ac4854f046408e80230052010c15380dd01de036c1f6cd8f090a12242b042a7805e08e41468d8b00ba04646be83271b0e066408d811d0e46021c12b82a71b2e0fb46c784730efa1fd43ce838d15f236123cec19904ae00bc87183631b060cfc346943a87db04646be83271b0e0a346c5802f04720a9c6cb823b00ba06640a9808704ae008c01480432742122c6bf80db071e041407f94151a2226f44db83ed07d63e6a153c23b00ba06640438257004600a4017804309021df43bd87f50f9e3f4c41682a71b1e1e7406d8e57020a35fc6c28fcf071e1e8414090e3067e09dc6c1479d9b1e12040cc81090912364c3a1906f02b90a9e240823b23fa3444a57841504b21d6c2ff8d94851b046408d811d0e46054c018861f281a101c249856084eb10fc19f8fc684af095c6cb879d062209d42718f7284eb09d46c5879d016e02bc14c8109005e08e411d8af91b0a0a7c6c383271af6443c0a38f4f0ece01cc761950684af09d46c5828d0f3a02ec0578299005e0ab415382a11b0e360c6c2908f1b1a0ea4849823904ae09646888d950bfe427a849c2330d2a1a6ca29836d04ed423e14682a71b061a4418884e30e453d4601886210d160c447a842758f3a0c448478d87064e09d48498d97054e0a84a8f509380621884a8c84df21c2048a847c311051a1e7401882ad054a365c6c186210d1a3d468ec951886270d3c6be42758f3a372c01882751b2e18842344275851a006c01782a70d2e360c13a821a851b1e741898d97054e360c1508d85051a3dc2691cf5102910c4e08483130916125424b84911b1e362c6c98d8d20b6348c6bd850322923d467a88e1a9a471e7408c811d064e361c87e8d22a0b71054a6b8d10a0330c4408c832706a53fd63d68d7a86271e7405d80af053200c400d8023005200bc02180db062609fc6c1829b054a36146c394f51a220bc42fe86170c3a18846ca8d8b26620c9c84f824f024235ec0038eaf1af90bc637182f104710c4e01482990046010c06d879d0062006c017831309c63dcc37182390dd20bc41c194cf1b093dce30e87228f3b) (q (ReplayFast.packedGroup 6 0x140c0918d7d0242047c12b81090372053c044808b1b0636341a791c30d221c8a0dcc15d1b1600bc45681b90d6e36146cb85ff0bfa365412c82388ec702040918d7d023e0caa138c7631b0a05746c5879d1b2e181413880811af6067c281825702121adc6a2814e84e305746c580811af604241578d8304e245223cec7631b0a02046bd819f02ba362c281825702120ad40dc814f0f1b048c6be802f0112022c6c1878d1b191d8e0408d7b033e05746c5850304ae042445687631a2243446bf87bb1b2e053c01780890116360c6c6879d0d1e50ea3ddc8ad010235ec0cf815d1b16140c12b87ad8c0a52e439b479d824635f40ae8d8b010235ec084833f069e361c8a490cb0f411d8e45687628f1b1a3c0b5827e8ec702046bd8257033e44f239bc7bb280a0fda091c15901020c4427181228d6f05746c580811af6042401180290086037407780db1b1e12242428d930f5a3632346c2431b01158637586f11dca365a146c03d21d23c9a0ccc34f1b0505760ae84931b2602046bd846f033e121c6c780ef0212095c2468d8d01163f8a0aec01b02ba363ca5381991b0a00c41ff84df09fa10040408d7b02120a342878d93033e05247a788ad0bfa02046bd8257285a3604a7f8621023e365c6be84831de90a360cc8d85115a00c420085fd07fe095c6c8828d1e9e1d9ca168d810c3236542179430833305746c7803108020ffc011802900860664082886f097614d20aec031080217f41ff825701de15846c9850f1b2201a4688868d051a10ac6c2878f1e9e05747d587671b0201b4002822a8d1b00c41ff85611b26143c6c88257051a1e3c7a78fab08561d9c25f82f11b0115860778031080217f41ff84df09fa02046bd82570212067c23a814f010e35146be8d81023e53fa25fc8ad276250c46c490f51b290576014802f00860664158908b10de3ee40ae8d8e86b30a9c03742f1847e13fc153c00504450a360408d7b021213f40a54199810235ec084803103320ac415982af1b02361c6c183ff080213f42fe90bf04e31e348694199810235ec12b81090062008c014804301b621bca7a80dd0202363c6888d7f0322051c7f18f4f010e00043b38d7d00da047c090842d1e9a36520aec4711b2e36343108f5105e10476a7f84008237101c27e90da8103020408d8d97056a361415f8d81047a0aec6c190950102046c6cb81191afa0b046c382bb1b060d040cc8109023a1eaa08dc0810236361415782b11b0636040ae87ab04e217f4869427182ba1eac040811b1b0a0ac46c082af1b0609c44438d8a84e3020406c90ce82bb04646be8081023636141598d87055e360c1a08199021204767e581608237020406c811d023600c40ae8d8104e2362ca7f8153080d09c608481191afa02040ae8d81057a361c15b8d8306820664456808704ae09c4688805709021e72138c1191afa02040ae8d81057a361c15b8d830682046c1ac80c5003609c46c390d11afe0e44162825307322b020aec081018a006c0ae827b847608fca8d415d915a066404080d9023235f40438257006205746c9848304f634441468d8b1d7a22b489b8d830572455c6c3428da96a3b4213dc199023235f4043825704f6362c3028fda84f7066408c8d7d010e095c04080d9023a046c018804304f63d3471d8d950a2610bc6c8427ba11a41dc2fe8275807a42ba0aec03102ba11dc2408d8f0d6e362a0aec05b115a066404081191afa021c08e811b04ae00c43be8fab02ba361c0cc81191afa021c04080d90062449c6c5860522ad057645680d9018a0ae413d8d831b2a078c79a90f11a2205746c541998102036406281191afa047408d82570062008c01480ad0172066c0c781991b2635fc6c38d4721a23a4415e8d971a2236146c0823f02ba362c8d5906d081e53cc6c78d892636117c2af415d8086154428d8d951e96101a040c1191afa00c404084bf1b1605740cd91271b25057601480230086020406d85611afe395c1538d972a263614378847704ea03740ae8d87051a360408c8d7d010e1a349ef4561854e365c56285608d6f146c791468d897e362c04080311d79158608c8d7d031e020425f8d8b00623af41468d81023235f404382570052008c021808101b6037413a8fda897f0a9c6cb82750052008c021808101b603741468d81023235f412b8605090212fc6bf818f298512fe06e90d11cae11a67a091ab1a210a9e13a80290046010c04080db051a360408c811d023600c415386b71b1a158425f87230d1a360c0a990950f56204c23445618236047415386b71b1a17f40c085611b150a9e153808102ba361c08e811b00624d0437285fd0302362c2b088e51b19158613a80290046010c04080db01ba0a346c081191afa095c23c94c3031e35fc8688e571e821d5c68842a782ba361c08c811d054d11a633c85d9087e54641d48d8a84eb00a4040828d1b02047408d80310b02365413a8f4d1b1509d6014804301020a346c082751b2e52e46c294f507d909d608c811b023a0204014828d1b0216046ca8f9902ba361c13a82a78e96156a13ac6e70e0a08f46c24081851a360402d81191afa021c12b810908de09d415380811b163f1c2344081854e08ec1468d8104ea02046c1846f018e016c08c8d7d010e095c249848d092a364c6c68d9703361dfc40c8f53298a0fb61218d10854f) (ReplayFast.packedGroup 6 0x13f428d85851b2505866bd88ad1b0a0ac46c08247056a365c30082af1b061ea47e687610f5e3d3c1598d8701de363c05681690afe13f40018071084e45746c4415d808603740778d8f004222b46c284bb1b2e21bc06d8d8b090a05141d48d8c821f0e34087414b8562052c6c582390bfa010c1d2840f007a05746cb8fb90f2e0fc407780e7101a363c6bf876b072e01c424f824f1b2905762fe80630086185c6ca815d004204246c7415d81de11cc84f414b85620c9c6bd8321047217f4031805900864ee43bc80ab29fe365c6ca95151f720084a508d1110de00d41278d8f006e03bc21688891d5e1da43b58d7d109a208c1798657096236442f28451029636242ab8452829713ac1ed41498ffe06bc1d4847d10060fc43028d810bfa0adc761414588363902091c04300c63a1c6c187690f9e1d8440880570042036c84582bf057a36146cb8d87115a0934377847d0bea043c1af8e508213041425d40819a2202c405c80bb0212047c0218081056a42aa08fc059005600640168093004236346ca84791b161854876410980c6540a040cd7f1a22361404080b1017211bc02180db0212360408f8d8707223edc09185a90b6e216c81b81c30dce000c3d186210c2e401c6c5942704dd048e6bf83911a22020405c846f0086169c09184fd09b6392c6be814d0f121e3c7e587f50f9e0584871833f1b0650ac14082492139048e23780430b4e15546c684791b161884287949904720514373411f9afe34440848d8108de010c040874b023e169c09185551b1a11e46c586210a1e526411c9109028b36446f491a72519048e021846f0e96169c27e80b100b2392c4368f4f06421d9c12494e0823f34440a280430b6e216c6c88ee50c42185c6c594270a0235bc4e54109816202e405d913c81030afc4318d8080b305746c581231afa016423f84791e4e364a02cc1231afa02046bd82570212008c01480430372364c0ed81490296365c3c6849701b601646c78e57217635fc6d08d8480b305240dc8d930296365c3c6827103b602046bd8257021201646bf8191029d01660ae8d8b023e36047a080290046052c6cb81b91b264e746c2822b21a2344483986031b2a17f40408d7b04ae01640ed814904e21e34888819d1b0e09ee37e8ee48457052c6cb811f1b0206e46c98023005208ec1158d7f21a24e74688823f1b0908ae0a481b91b2609c40ed815d1b1602046bd801b0f2a1ada0a5c1b91b26052413881db024635f40ae8d8b010235ec00d80230296361485d8d8f045608ec13d8d7f0f2a42e4688427b845608ec0a481b91b26008c0918d7d0296361485d8d8f03b602046bd811f1b0209c412b815d1b1618140078d8700523a341cb81011e82123c9af82fd1d623634375880b105e0a2c7e286ba845705240dc8d930046048c6be814b1b0a42ec6c7815d1b16047c6c0860504e2076c0408d7b04ae1cdc0c88d7f21a211a20a5c15d1b16047c6c086050372364c0a4827103b602046bd8257004600a4a5c8737032235fc86887b51a2241b46c7414983b606e46c981231afa02046bd8257021215546c6808b0292052c6cb82c11b0e06740a7414b8292048c6be81b91b2615546c681db023e36040ae8d8b010235ec12b8605001e3aec6c3867b0572360a0a4c1db0372364c0408d7b021202b44568d85056a0abc0a48d971b061e24409814a83b7047c6c081b91b2605746c581db115a09c46c282b5055e365c6c1860521a6447c0a541db82ba362c0408d7b0a02364427e811f1b0206e46c981231afa095c0118029045606440ce8d7f1b0e43443ce8d111b2e076c3da8d8f1e82090c8d541db8b72031406c8eb706f605940ed422b810235ec12b810904f61f3413d811f1b0206e46c981231afa05746c580811af6016412b80230c0a1d8c7fd8fdb1ff2403ca5c822b1b0a004c85d83f11b1e10543c1427b8372364c0918d7d0d221eec6c280c5023e36040408d7b00b2095c00d8ffb201e205c6cb82bb1b0609ec84a481782ba362c12b8605297208a23ddc11f1b0205746c580811af6016412b82b5055e365c6c1860501123e8c869411f8372364c0408d7b00b2095c08f82b7057a0ac415f8d831b0e36146cb8089033a22b43bf881902951ade03e8d108297048c6be815d1b1615544468d8c823f06e46c981231afa02046bd82570212008c014804304e2047c0a58d970f1a125c06d814f032206746bf8d870e9643842d3816b03a60e220a5c11f0d6e05746c580811af604243dd8d11082a205c2fe83f510123d3c0a548178f7634440ae8d8b005e08e457c94ae823f1adc0dc8d9304e202046bd82570212047c68890d11afe06443dd87cd9b2e1e347f147bb824635f4090815d1b1600c400d8023005200bc8fe82392662184c6ca95151096361208fc15d1b1602046bd85011b221adc0dc8d9304e2048c6be825702121d8c7f18191033a35fc6c3811f018e0594866411f89fa05746c580811af614046c8879d1b2e048c6be8121023e008c014802f1d1a3614a57884b04721c8c3098d948f3b125c3a58eb68ec706e46c981230d2235f235bc1b91b2609c40918d7d010235ec12b8109004600a40218d8f0f6a12246bf80db032203fc68885551b1a022c7ec469181163c9a138c0230052010c06e80ef01b612246c741b984e236043b182bd010235ec0cf815d1b16))) (q (ReplayFast.packedGroup 6 0x36442148f5f01e6364a25dc8ad21a252a2258c29d08e6104c30194b1103e3fe48078ef0893f0a74456823b1ec636548688d7f0322127c6c584730826510a24fd0d11afe064414e805b1ec6365437988ad0476127c2588d9120d611c423a93b68963127c8688d7f03220a7402d8f631b2a1bcc45684291e5e01a46c9449f811636348688d7f03220a747a38e0d09fa17f46a2437b915a53521b2c491056a53d21afc0590086055a138d0d11afe01642d885b304e10d6623984090f910cf68688d7f08e6125c6c98f6329ae16c4a588d94815b362c6c0829d00ba03bc23780c7296a365c24884971b1a364c045905b015a501c3be88350c063eac3b08d9506b23cd468840ad832a067c6bf8d7b21a202b46888e1b101620347d5876b06b1096e0ca8d7e829b361424c862d092a1c440f2848d1b1a022c2498d93092a365c379846f115a016411c823b0372053468890d11afe096c1c98d7b1f3a378c47e414d885a05320dcc19f034252b20a6c05701160a8423786b520ee115c01b83af1e91046e57c8e331b2210ac2498d850372101c27e851b293235ec25f87610f0e0cf411d811b1afa05340ce8d8704de15846ca828d21ea362219ec239057a05340ce8d86837338cc6c8842b01de00cc1d183af076e36246c68471037208ec76d93171b06365c378948683730ebc6c4803d076e36347198d910856124c077806f21d21bc46cb82bf03710bcea8780e700ae016402182f31b0a0ac41c794eb1f720cf46cb8d8f06824004239847108ea36446c58d8d1b261884287940c8683093c6ca861715f10cf608282b1008611bc7dc908b023e365a179c267058a06f411d82f283870cfc3d041bd9b0606dc6c281c31b0e0e441b2837b1b0a070c6c383912a1e06dc456805900860e641798233045e26644de83411afa05b40b781bd0f461e9c3f087cf06be0cf21b2cd871b06023c6be91bf06820e6447c41c385360224a8788ad00b20af4193832106ca35ec7f683930386538444f82331195070e23780430ec21d9c3c387a5028e05340e18f2509fa16a42b983830b4e364a234c2331b0a0e4c124950f115a0164021809108d2127c6c38327064235eca7089bd0ec20db43c38f25028d127e1198d8508d20e4c0db835b073226f2234c091045a08bc1198393049222b41b28d87053e0dec13b82811f9e1f2c80387e11d8601cc19e863d1b290dee4568059067e0c343d087f1200e53821b2c3930492543c0db88ad00b20c9c1908d7b1fd61f3c3f2833d06be360c9c894e10ec21d9c3c387a51fa2525c8a58d7c86bf17f41c988ad282218dc7618d9485e736141c98249036e0d6c1cc895084e336448218d9284df18b429387330e7a275a131c5012955095e14e9007201e0bc2115c3af115a52c425a8d950de245646cb42219b2a18546cb42059b1200f4215823f0ac243a48ad41db9af60674a5b41b98ed6208c3b087ff08e23ca46c48457007a43a41d390a508761bac9e78d9682d3106421294c682a33cac6c4410b9b063a7c6be40e9857e185c83a40b1821636146ca87030916126402180b1017e03040628e5701fe35fc68881511b0205a44318d7b01d2360c0dc81950326364c6c3851129cd06e61248393115a06e46c4803d22aa41043b387a51c6d06e614e88ad03ce092402b839300b201549ad80351b1a0ebc0458d8b08f253047cf877d0bfa0a043fa86e706ca09da074c10b1b0a12646ca80b11cae35fc07f8d1102a236044318d7b02d20a741248057115a022402c90431b2603a40ca901082d302c407f8d1102a236046c282491b2206e40b48d82837312640588e5701fe364424587031a2205446c08d85049235fc1c980c5037217f430a8d8b083241cc4d880e908f20e646c98d8d0d1e390a0dccd911a2235fc6c283930dce1cec33a866d03f608142fc82771b1249bc21289b082a3031479b40b19b0a1c0c245804302a236440dc822101b602446c181db1b02185c371873b016108866c8805f00ca34446c584191161076e11e8d9102d3425411e88ad02d106e645682bb057e360c6c0823d212a05a67e6876121be34440398425083236246c583af22b10546381848b0996131c6c288ad0b6e16f46c98d7f01d206540b48d8100b608f40a885fd03720b0415d8d871b064154a7441b98d321b8a0d7d0c11a2105a602182bf0c2e095483a4151915a010c14e823d188e53046c18d1101220aec02f80da82173654381848b020a05a42fe82630c2e18546888d811b16131c265810b1b2216dc2de8d931afe03a40738797283a3622085c2430832042c6c4845f1b1a11e411087a902a2360a0b4cd95091604143c987030d32131a058c6970cd902be6c3838b20a502b602c80430ec9019e01088ad1b0a03bc6c7804300ce05844378d8b083602c40578d7b015a140c6c990ab00c6093c6c08603044208a2056cd7b004222b46c280ef1b1e010c033816110de362c20d80b1015a02bc0b48d93215612240318d810b02180ca7d94f907e105a66bd8021115a36140778d8f0086019c0b0886f1b16106c058816902ba436403186031b0105a620d8809101a3d3c3b59149000653220b0cd11115a361405882b505620abc6cb8d811b06180412387a902c2362c20d822082c334444568d850562360412382b51b2e18041578d830f521ebc41682b31b0e058402c804302ae) (q (ReplayFast.packedGroup 6 0x1004706874f0d2e0e8c6c6807f1b1e1a8c73e407f88fa012468880ef08423164a43407980b6019c6c082dd00fe363c2fe8d950092344402b8671015e362c302847300f2365c6c9828b1b06022415181c50ea21a5c36f40af80b617f40338d8100fe363c0218e0d00d2124c05784951b2d02be6c98d8d08e2022c077838b0092344402b82ab038a361c3a181a10efa1fd41b4406980ca01a406d407f8bfa010c0588d970c0a362c243886f00d300b420040678bfa2be202dc05b0bfa069402d8021008618043018d971b160ad47ee405b80b6012468880651b16106c483805b00ca018c030862d232a0cb202dc0491a22093c02d8d97004218b40248d11008601fc0338d810c5201a484880db1b06058415980890f52361c8078fcd0ec201cc0248d11084e10bc6c48d91223a52fc7508d9280cf01fc02d8d97004218b4021908b08de03cc6c5927701fa363c24284892a2e36346c980491a220ea40a288090fe6022c20d82b1046606e43ad80e700ce35fc19380af22a103f60248d110836008402c81e51c9236241ac803d101a1daca6840f388de016424983f907fa364c0798037046a3d22079c0491a220ac4010804310de363c21686ed01de53443b4876b109a208c32c84b50e6216a42d681ee80ff01fc0d240b583e208e203fc05b1b2e00840248d1100860aac034909101b6360c0b087a91f9a1d8403f8d8b090201ea03fc0491a2243cc0248d1104ea01ba034c2ab00420124688804301b211bc034807b1b1621bc249848d1b1e364c6c686ed085a52ec2bc819b0342078c6be8d871b060d3c734407b88361d5a034c0491a223fdc0ae405b8042010c15a80db008600840848d8f009234442488d8d092a362c83d880d0ed6202c7d584971b2611bc21680ef00b63604034834100dd01a60248d1100b2000c01e8d8903ca39241928ff480b701241138d10809301ec2fe804900b601fc6c2405b9da2012403d85fd00d2362c02d8d971ec63654010805f008611cc20986f301e60afc06d8491067a363440f83a928fd01267b18d9501fa361412580b51b023d8c6ca80fd1b0a03fc6c786f300d2362c209847321a235fc0248d7b04e252c441087cf1eba5432024c0b51b023d8c6ca80fd1b0a03fc6c780691b16104c239807b0bfa017c02c81a92962207c7fc83f106b20ea46c48d8d009207949ad41a980f6016c6cb80b51b02187407f8d8f01fa361406e80c70bfa01a46c58f631b2a43446bf80430b5216c46c981a9053e361c3a5832126ca169a0d4c191082611cc02e81a9100620d400683f083531bcc83440b580d2362c7b18d9501fe363c209847301fa361406e80c7018a01ec2fe802121a235fc2c0829d035212c203dc0691b163d8c6ca802121a235fc03d8d810c0602d406280c701ba03f407f85811b0a363c258829d08e6104c0d4c2711c46501a05ac0691b163d8c6ca807b1b02180c02d8d97004243446bf805f008602d40798d8502120ad41b28d8f01b636342398413092e0ea46c983f11e623d7a079cd8100d2016c6cb8f631b2a008402f8043048203cc06d848b015a363a079cf631b2a09040348d8b0c06016c6cb90d11afe0aec1608d831b0e1ea47ac8f5c816b01a46c58f631b2a01ec6c0860300b6365c079802121a235fc02f804300fe361437982411b1e122c06d82c11b0e0e441cc8ad080ff01a46c5805b1b2e03cc7b18d95004243446bf805f0086042415a83651b1e036c6c680ef08e6104c24b83a91b260fc42d88ff9103e02d4257407b80b6365c15f94d280d301fc7b18d9500b6365c03d8d8500d203fc6c786f3018a534c6c0829d048206a441087cf097506a603f8f631b2a016c6cb807b1b0a01a407f8d8f0de622b424a81a908010976a828d7a80ff3d8c6ca805b1b2e01ec6c2806901fe363c37988ad0042017c02c85fd0c42360414e824100fe1f2c3e8900f104608940f08047006a06a61d783b71b12363420f93e680ff016c6cb807b1b0a3d8c6ca86211b02090414e806901fe363c37984ba80b703cc7b18d9500b617f430085ff1b02362ca6980c500ee38e4a48405b9da2016c6c58f63299a365202dc07f00b502d69c3845680ff031c034c0f300fd016e7b18d9500b6437402d8f631b2a008402180fd211602d46c0405b9ec63654010804300b636040348d8501fa422a034c05b1b0243446bf80691b2606a46c38193072209a46c7847704b909a6079940e84bb3d8c6ca86ef058a1aac0798d8f0e2223d44798f9c83533d8c6ca86ef058a1aac079802121a235fc15e8efb1b1e1c44a878fbd08ee0972034cf631b2a1bbc162802103521aac07990d11afe017c0218483032a01a46c382bd01b603fc7de8d8f0e22097647a83931f3901a624187431eba1afc40887c680b73d8c6ca8021035243446bf80691b26065412e8d8704d2361445686ef00b63d72134c0691b2609746c3874321a235fc0ca84831ec6365401081a900be010c07e90911b061ea489b87af0f6603bc41687f71b1e1afc36086eb0cf6132c6c685a904d2539212ec4831ec6365401090d11afe010c7ad8d85056653d202dc05b1ec63654010805f00b21f2c3e3900f0bea08946c681e1076e011c01a40f384ba03cc76841c3838605b2079c0f304a63602079cf631b2a1bcc11d90d11afe0164021829d093e35ec13884b11b1612ec3e8882321f2) (ReplayFast.packedGroup 6 0x11cc0248d1100b60a7411f88ad00ae3eb2037c0671b02078c04484730092344402d829d047e22b402b8fad08e60124688841500b6019c6c0829d047e0164021819d1af6088c3d98fcd0ec213fc003815709fa026a033c0491a22016c03382bf1b2e0af46c3806f1b1e01fc6c5884b1b2a0b14a5780e71b1200f4124804901fa344203fc06f1b1e019c15b8d83057e365c06c805b115a012468880e921ea18646c48e0d1b1a095403f40e980ce0afc6cb805b00de363c37882c5009234446ca8711049a10b457182311c1a03a207ec0790ed20e343e78e3481db046c6c9406f80b6019c15f8d9700de365437780491a22093415e8d87056e360c031805903ca03a407e91c71b12109c076869515c503f60248d11049a0af46c382bf1b2e22b41188e0d1b16043c20d87cf296503b60248d11115a3a746c4879b0ed21f3c83c40e983ca016c0248d11049a019c15b8d83057e365c14c80d90196018c02c8d8d0cf6048c3cd8d8900aa00d41d783b51b161a4c20d85ff15c208c4629406f80ce0adc6c18089057a361c15f8d970532016c0248d1100de362c30c902d01ca38341dd8d8d08fa4aac1928d7b033a3fb2037c25500de039e0f2870680df019c15f8d9700b622b40248d111b1200f420780e71b1a05243b0824900dd039e0248d111b12103c01e8067057e365c24082b71b06022415e8d870532016c12488ad00923444a5e9076815f03b434a8e9c80cf018c02d80491a22010c0338d8f1fca36340738d8b049202ba073c0671b1e018c021848701b600b40108d950c320392057c0671b1e018c02180af1b26122406d80e70042365424480491a22132ca79825511cd039e01087091b2902be0338d8f00b6012468880af083636540588d9703720a8423c808b115a012468880571ff61df47fc87f501ce22146bd83271b0e0e3482940af88f2022c0338d8f00c6016c45680491a2202bc6ca80b11b2e0a840dc875b01cf17f476140af8752016c45680491a22010c01080db0916365c0a2880d0ed650c2033c06300b622b416280491a22015c02180671b2a008412686f3085a036c23780af029a362c4258d97092e12446c98d8d0372022c0738d7b064e4ecc6c340e78a06348c70d8003101a1dac03c40af809234446ca842d00b61bcc1268499058a02bc6c586210e2208cc57140af8bfa11bc0248d11085a016c379824d115a010c4258d97092e12443698d931b1a41ec4058ff90f9e207ca588f5f0b5235fc0ee838b10020b646c182811ee1019e02d82c5009234448758d8b1d8617f430b8d97295e0a843788067049222b40248d1100f200dc003803d10c2362440585f903ca1f3c10b828105a9019e37884730092344420a88ad0ec21dac40188230aed016e6c2805b1b2a039c0338d810c322be2033c0491a22090c0748d8f1b0a039c03280670092344402180fd1b061ea43d58fcd1ffa1d8408480af1b1a024c06d82b50566365c6c3847704e502be07e8d831b0a019c3d487ab1ffa3f343b08109015e03a46c780e700ca016c6ca80491a22010c21b847104e6361c15980db11de184430a86931b2e19ec478410983c60a8c04480af01d2363c6c280e70092344402b80d908de124c246849504e6364c6c68d971b0e06ac0e2904a81fb02bc0748d8f1b0a039c032805b1b2a01246888043212205748b4848d0dd636246c6803d084243a2057cd8500b602ba074cd850086016c6ca80e7090e03f40748d8081fb0964158861920e903a602d8d9501ce121c0588d97008601948488d831cfa1144033846108ca36346c4847d0cf60e9c21d8815201e434a073c06700b636546c580e701d202c43878d97098e03bc07e875d08a212040248d11055e360c23084651b1a362433d840f087620141f840fd87520e947328d8c81df1a9c26340ed88be131a074c0e71b16019c0218d8f01da36340748d830122422c6c080491a2241ec406876b082a03bc9fe40e984ce03b46c68d8b009234446c7841501ce016c6ca804301fa360412c8f7501d2422c34994331b2d03f603380491a2241ec4058fab04861ea2076cd8b1b1e11cc0248d11082a03bc07380670086024c8458d8101fa03b408481611b050426157828b05f503b607380430126422c6c08d8b01de019c0248d110212365c15a80db004a06946c1868f1b9e09fc1b980ed1b0d069623980491a22105407781618546375a0aec2af1db103f607380430126422c6c08d8f1b16016c6ca80491a221c1407e8d968213012468880fd8556090c0248d1101de419a079c04907d9039e02d80af01b236541498784815f097c6ca4079882a5342033c05b1b2a097c03340698932108422990e9074e534435687610ffe10ea033c0671b02016c6ca806900f2365c3028d8b015e363c3878e7d0d4e0bda057c069015e0abc3f740af81de016c6ca806900f2365c0338d810c0a362c2fe8e0d1b1a01246888d8300fe362479480d90fdd01fe33d849908fa00f42108453074e0f3ca4385e5225101e638282b505f901a60338d810bfa016c6ca80790dd61c1438782e305d6365c6c782ab0c0a362c07780431f720e2c0248d1100ae01a470684931b1a364c04581c51b0e1d0c0d0877b0efe1fcc3fb83670d7a394419f867926ce360a03cc0671b0217f402d8d9500f20b6c17c8d9701b20acc15786051b06362c7948d890ce2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x67c6bd83fd0159003e03f800f1b1e01ec0378d8b00ca016c0338d81053a0124688823f008602bc3b08fcd212a088c1148d83000a17f4048940d0f6e036c6c68d89057601a46cb40af80fe003c6c7806f1b160124688805b00ce360411f80371e7501fe0078d8f00de362c03280491a22016c0338d81047e22b4021807f1b0e393c6c180af0bfa1ea47e6876101e2144c40d40f18092344402d80671b0208fc0078d8f008601bc6c5806500fe361c7278d83015e17f43d48fcd0ec200dc6c4804f1af6065c0cf8d7d1b26023c28a850f01b601540af40af80fe361c027800f1b1e01bc6c580491a22016c0338d81015a35ec0cf8d930a1e36447948204815b003c6c7807b00de362c0338d8100b622b40248d110a26146c6c88d93085616b470682571b1a207c257822b08ad01fe027806f1b1606740d0825c809f003c6c7807b00b6019c6c0829d0092344411f88ad009e362401e8421006e41dc3b0800b21fd013e0278d830122003c6c7807b00de362c032805b00ce360414e80491a2222b402b8043075e01fc7fd808b1b1a123472780db1b0e0aec05680f11e8d02b60378d8b011636342468f2880ff013c6c18091001e363c0378d8b00ca016c021807f0802393c06d83ff1b0e0aec078407fa01e01bc6c5848d1b1a022c05684030bfa01fa056c0491a22015c02d88ad00f6019c6c0829d00de362c2468d8d01161ddc7e5823f0926364c75287c7001e363c24a8d970de20b5c1c5804f1b06010c0568d87015e1cfc6d5833f069e088c74b8d7c815f13f402d80671b020a7445680491a22015c03d806f1b1612346c6808b0efe1fdc418823f001e363c24a8d970de2401414084931b2603640278d830b061af46c886790a1636e2056c05b00ce360414e88ad0092344402b806f1b1612346c684931b263a943e3800f1b1e12546cb86f12205013e03d805b00ce36040248d11047e22b424e4037807a1084a68400f80f601bc6c5806500b6019c6c0829d0092344411f88ad00ae010c243800f0162008406d82bb1b06022401b8ffb226e401c2fe879b02a100de007806f1b16019424380430162008406d82c1006d003e0378d8b090e01940248d1100b6019c6c0823f008602b401b8e4f1b06003c82a8814801f01bc6c58487015e17f420083a3001e36346cb804300ca02b401b8e4f1b0619ec0278d9500f610ec2288709098d03a60c88d7e815f003c6c68d9700de362c243804300ca02b401b8e4f1b0619ec0338d8100f6016c14e80491a2208fc3d487ab0f66204c3fb86bb0dd6131c228843c815b003c6c6808b00fe016c0338d81053a22b40078d8d01160124688805700f601bc6c5823f0bfa3cac6c4803d1fa901fe03d805b00ce360414e80491a2208fc4568fda809f003c6c6808b1b2e01bc6c5848700f6016c0338d81053a0124688823f115a010c30085511fb600de6c38487008606740d081931af6364c6bf82970a363cf42dd8f910b4d003e0378d8b1c1a17f4033804300de362c0328fe500b60b146cb807f0586361c1db809300f6360414e80491a2208fc45680591e8e13f40078d7b0a32144c28d81f31b22364c3aa8035034200dc0568d95085e013a056c07f1b0e01bc6c58f4700f6016c45680671b020a7427e800f1af6146c6c9874303420edc24380491a2208fc02b8fd5275e23dc416907e80ff01bc6c583b7090e01ec03280491a22016c0338d81047e22b40218e4f1b063c8c70685fd015e1ea46238d891f9a00f43b084ff084a36442898ea31af6067c6c9407b80de362c03d8d8f015a03a46cb847d22b501ee03f8d9300b6019c6c0829d115a0124688823f00f6076c6c3806f1b16019423b84711b2e36340498d4681d3010c0378d8b00ca02b46cb847d1b1a3f9429a8f46815b01fc6c9805b00ce360414e88ad0092344411f807b03b6361c0378d8b00ca047c6a3407f80b6019c6c0829d115a0124688823f00f6076c6c3806f1b1601940218475090611ec6c78d971b1a0b047f2407b80de362c03280491a22016c0338d81047e016402181570a32144c28d8d911b2611d4241847b1b1e365c6c680b1023e0edc7f2842f0576360c84a8fcd0ec213fc3cd80371b124c748b08f2a80df0164021806f017201fa037c0671b0201bc6c780e70092344402d823f053a08a47e687610f661fdc40680ad115a01ec0588d970eae103c6c484191b220164021806b000e52941fb8d7f09fa055c6bd819f1b26122479e8eb70dd61cfc35f40ad80b2010c03fc07f0eca02b2073c60501cd02b603f806101d211e423f8d8d015a364a074c06f1b1e016c0338d81053a0124688823f115a1cdc3d680e78c0602c46cb40ad80de363c24480491a22010c7f280ad081e53cc42784c4815b01bc6c7805b00ce360414e80491a2208fc45691ab1b2e02c415d86031b061ea43d98fcd101a1d841f9800709fd01fe02d80671b0201240d7406f87ce016c0338d81053a0124688823f115a010c83680ad082a11cc6cb87570bfa180c6ca806f1b06024415d80db00c235ec03f889500ae3fec83b900f054d01fe0ce80e71b0d01be0338d810092344402d823f053a11cc45684150eae180c6ca85fd20da365c1f380ad00de361c160807f01ce35ec35c808f012635f46c6819b0752364c3a5934104ae19e440a843e81cf067c13d8d9280ff019c6c081e30112) (ReplayFast.packedGroup 6 0x79400780c50092344411d8239001236141268d9521d6185c3448d8a8013003c0628043020a3ee46c78d9708e618846c54003801e079411d80c1017e01246888059064239241248d8902963612000c00f018202fc0248d1100b200240008d81000608ec19082491b0a0794002c04f02963622001c0071af60034074800d00b61d8440180071af6067c6c980090002360400280030642004c6c5800f1cae001c6bd80c5018202fc0248d1100b207940278d8908420d641d290a90bfa0fbc6c8823909fa52bc3ce8d968027003c72b80071af6067c6c981971afa0124688811b0aa653fa006c0090002360400280071af6003c06e80491a22015c3c540058112021c6c18d7d03da0d3c717869b2385000600480071af6003c06e80491a2200341c580010ec21d9c00987a51afe064471b9496800303cc00780dd00923444035805b00020012009cfcd0f0e001c6bd800f0092344402c81cd021a3f44085400d801a36140798009000e35ec00780c5009234440218013000a065c0cf81911afa364c6bf8e5700b61d847e680371b1641b46cb874b071242540cc4037801e001c6bd81911afe395c0cf8d93032e35f40798009018202fc0248d1100b2154c01b80671b120a3437986f104421582033c055075e3e0a01bc00f000e35ec0c88d7f1cae067c6c980491a22108421580371b11016e00780071af606446bf8e57033e364c06e80491a224ec40398d891e8210ac6c58037a23a3642002c00d1b0a03cc0038d7b001e037406380491a22015c41a8ffb1faa2ea43b0900f000a13f4039822507d617f44a74013800e35ec00780dd0092344405987b0801b001c6bd800f01ba012468881011afe064489e4003800e35ec00781011afe06440828d8f01ba031c0248d1100ae20d47ea8761000600f4039814f1b12105427e8e551b1500266c3800f018201640068d81002602240458d831b1a07b400491c71b11002600980090002001c6bd819d001e03740248d11006e36140828d8f08423b5c03640378026021c6be8009000e35ec0ce800f0092344402c8043006e395c6bf8391028e40e43c7816f0fea070a01bc0071af642140248d110ec2092401b4013800e35ec0ce800f01ba01246888057106a3fec3cf8fe10026001c6bd819d001e03740248d1100ae01640218d8f1cae04146bf8d851fa20e443cc8d7d29e2525a009c0071af606740248d1100263fb46c2404f83ca3922009c00f01ba01246888057000e35ec0ce8ffb1fc20164021810115f235fc1198fd1187235f418694ef1f7d0036003800b843e0cba003c05b00263f340078007020a363c1af80dd018e03140248d11009e3604006823b05ce42540338d83061a002c15582a91b2e361c78f83830e4653dc28c8d8a8017013c6c080131f9a003411d90951b06003c003806700b604046bf80dd0092344402b8223001620d48d1818f062500360278d8100923444121800c80b7003c91c8006801b013c6c080131f9a1fb40078007020235fc0828d8f01ba01246888057001a227484a90071b06016c1c58067067e01a46c38193288a0aa440e836b0bfa20d46cb873f263e11c43478d8c80d30d7c0078007020235fc1a78dcb0306253480481ba80cf013c6c080131f9a42546c18e69000d016e0278d8100263f3484a8d8306be003c00381011afe04146c780c5009234444a882e900b64d8ca1581e10a1a088c6c880b72001016e0278d8100261fb40078007020235fc19f836d1b0e064c72d404f86be004c3f6800f000e04046bf80491a222be419383252a1e08cc6c3838f009e0cfc1b182ad1b2e18847b986170682362c286942712a5013e0248d11001e001c0808d7f064e361c17992ae8027003c0248d11000e004c6c08761020a363c06e80c1017e01649d88d8903ca0c9472440138ec201246888243001b003c00381051b1e0d7c06e80491a2244546c885131b161054039400786be001c6c585131b2236140278d81053a0124688823f001e0374009842b1b1e00340b487a50bfa4eba009c35f000e362c28d8d930a2636440248d111b0a013c6c0800f01ba095c3d1881f001a363c23a85ad095e12d411594b108ae1bc430d8d94801b0d7c0038d8b0a36364c2898d911b0a003c0818d7f032a16bc1bd40079b0a013c6c0829d0092344411f835f09fa001c3b088031f9a003402d80e7044a004c1f9405b86be13f40038761100600346c2804f1b020a740248d11047e3f346c7847307de004c111400d800e1d846c2804f1b020a741af84fd0092344420a84191b1e36440738511001a364a003c0491a2236140278d81047e0d7c27e800f01ba001c6c985111b2210640394007853a0124688823f001e11fc02d81951afe395c7a0807905e2001c04d87b280b7003c06e80491a22015c39b80e71b1e105402d404f9b0a003c06e80bf0092344402c83250492013c3b094e080b744440008078809f013c6c580491a22361402c83271b0e0a7c1af84fd001e037402b880300b6365420d826f1b22410c6c9847f03721ee202dc3271b0e0a7c192835f09fa016c2fe8613001a1c8c28b8d9280b7003c0628ec2809f0c941af800f018e1464055811c801b11fc401800f01ba0124688805707ea0fdc20a800d1cae096c41a400f80b2010c0378d8b009e003c2498d93033e35ec0ab804f00de362c00784931b26)) (q (ReplayFast.packedGroup 6 0xd262b2856d15410d069258a8e867f37847be816c85b70b6c4dd433d9382258c1988992864b0d74445431393660cc44c242f18b0e0bc2173c4db0b360b9c71342fb8c260cb2179d413282d0bc626d8e1105cf1dbc28f42e3a14e156216ec2d9209d0b6e4ae833113190b66288876f1c210b5e50e82c38586263216ad3710b0e482a168c35d20490b0e19989ba857f1c84a9242bb8b4639820fad2c30861040e08181f4837b1cac0de41af8c5e06ba05dc31101750ade23f90d8855f1cb48d442ad8826377a154c44328ed038e07182d0851700bc14542a78e965132150c039287d0a7e39f8cde84eb1cc413a4085810a366a14ec4d328a10a660168d4a852f136c9bb428d86224cba145c01b26690a1e18392d284ff006c843427b9cf2235213ac72516dd09ce0d292f284e3175492f426f8c92483a134c3af077213e2131c0511f05097609d813f00a63812034c06925321064208840b1aa501a6034825d084a10746ae425d9dbe10ac6a7406980d23b82076c71f01d9096e355926484af135493d424d87ce087c988424b85da4d12120c59b20a108fe2cf877484571ac47b64229a77647a2113ce131b89089611782330dc5088e24b86e484431d1c26686f8840b0e1c25b41f5891600120f8c87b03df20e42f641ed8b9618cc30341e3886a4fea008c3c9002101a60348ef283c31354916911283b7379c26385be833717a43ec819a838b071468386b31a15071635786b11a09070e6848d0f0d5a34320dec5cf0d6618220ddd3770896036c0dcc59d266506d61948db1065906be2e591e927ae450a0d5c6af23d641620d4c6b100b106960d28533195106964e4852d1395068e8e092a713dd067626a8faf1f9214f42c3937108ce514408985230a3e1dbc28e830d22c238320cdc3030635019e186836d00ce46b20ccc167192d065e39d90430ea102d6195832d057a02d20cac5430e79064e9d587bc83130de40564177860a4ab20b4c59b09b6370a0afc8390faa1c642f4415d86ba1d220a7c51126c101160af814f036a1d2c0c3815d0316044c04784970aa605440228723060a48fc1d0944d05da4eb434b821482c304d4278926a82bf1d2c0ae835b0d56057c316816102ee05a46ba417782ba1d2c0af81610c5a03041ad84970d561bf43b88699098e171c0b4c52722d90586060874b02a21dc48cf869b05b60e820afc06500c61d2c160849707421c04251415d858206d43a5818702ce0e220a8c74b092e3b9434a9340808b457c3b680450dfe1c04083414f9e5a351a00ec0870bc63de400e813a829b172c397871a8297135422380f909f1047e2ca86db0e99043e087811f15d90526029920707c1051e05583fe828b0074017813c82470314922411f83ea043c1e38adc823b04cc096915e8237014c0ba410fa2ee07d2086c6af2575042e23d843880f301e42398e7682130144026818881fb09b493f40f3822e4802078c3051c8e4b62076c0ab0805039e27184e11e41000e001918701ce192431e8cf481cf461c0738d0081d3163499940e78bca461c97340118022192455d40dd805e006c10b40bb86da46b405cc119065502de26984d7270902ce1eb84f881630c14195820d02a600d2057cf73065902b61828f8707360e7419480511da9026e1bc834281170b346a687fb0ded021e018801f0275020680189f280ff276c4ef853713d101ee19a899280e71c84195406f894e0612036c3eb0c1901ae06a823880d34a642108d5e80cf1ce439d832906560e6c7ba932126c1016e12c839a80b318bc2e593e8809f018c027405789aa1c946f484f90a4e0f0c921404986060d24136828702ee0c6a021c4d328c1004e1868012806f09b475540139b6a4bbc9b69288802319242f6400f803604b407a400d951a15ac65a40098d321a9c76940078d5a173c3df400585823a3a001d1711cf645cc63040018026360400180071af60124688800d0002003c06e8059000a361408382a105360a7c0048d971b06361c6c580b103da106ca18803720ae1d82002c0131b02003c06080bf0092344402c80111b0e079412883210009004600781051b1e004c6c08003000e35ec0248d11000202ec05b80dd055a1e446cb806b0ec2004484240379d3e027c7174013801a000402c82a90546361c6c180131afa062c74f4013800e35ec00082a31b06003c060900b1b1e0a746c280030092344406e8fd11d5e3d3c01e87671b1201cc8b4842d1b29000e0248d110d1a00040248d110006361c14f82ad1b0a0d046cb400d8002003c0808d85053a0a7c6c08d870006000400781011b0a0a7c6c382a11b2e0a746c080b7000e35ec0048d8b001a1d84a8484fd04c6140c6c8879d1b2500360078e57009234440808d850012362c20a80dd00e50026000829f1b0e0a846cb829d1b0202dc00780dd018e02fc0248d1100b2188419092b109fa5384a848760800300040068d8b0172001c6bd800f01ba031c06280bf009234440048d81002611dc2388d971b1a0edc3d885810345004e0038d7b001e01246888d8f1cae04146bf88631b0900260068d8b001e012468880090026094411980371afe395c23a80ec806f012468884690379004e00780c5001a362c8758d95001207940248d11047218846cb94bf1b2210bc4a9400d800e35ec007804908e6120423f8d8f1cae365c0408d928013) (q (ReplayFast.packedGroup 6 0x1b5c6b3417d8d321b8c22092b508da05f4169459fa53a42642cf8bcd253a30bc2dd85ac8b3f167c94e45e78ad230722cfc5e70b7615a42cf8bca8bcf15a460f45bba74e079c2a584db08ce429c75c4583984e160c2b18c3c8b07005c2c18c27120a162c2b58a670b674e9c0f387510a960b041c390b72135160e613856918310ede2c18b9311f616cc2b48b910b760df600b858b27561d4484b837d273612dc94083b71f520b4a2d9cb9717362e4c2d985bb002e2e2447d858b274e4eac3a886ab06b615ac52686a7163a0e1c25b93991ace06dc08f808b0c5e2e622c1c5830d3e2e422f0c305028d16fe2548ee88b77158c5ca45b3972615a45c845b18662254a2d7cad7233e30a2246c48d1f8516b61998b56891b1234420459f86662d522cec01728b5161600b874d023e1d4435582c123fe359a2c1c569172516062ec86d10d2515fe61792dd189d15ce00b846927aa00d22b0c58b0e3a156434593a68a1f06fc391450b9f5e12ee0df83be8513150c0f341bf802e06fa0f9c0170b36486c6b5929b1f5e135409d830721ae00d40f98a9e83cf005c2c58dd902064e9a0a6c01725a9034600b81f925aa177c23840c18da21d3204ac9cd0b162762032c3d109e5018e0f3944080c3005c0999324807747dc3279144804f04440ab4025a65a055a011c5d90d361a4c74c862a802f448c01d8025201200ec285802501a203040118017004e01942a188b10b6e050439c88a5117a369445c858109a2420c18c8fd70ae64dec1628095052a029c17c88a10d46467c14488c511921f140a64027804a1ce439d88b1004e00ec03180612322156489985c2804f005c01d80250046150c0a0850b004e07442de90831fd2160201dc025224622d4287803a87bb18bc81840d3881e39c2067c5cf23a9019639d8025804a12ec28540258a1601941ee81d10ac2234c01280d30a4e033c1d6941d0b8d0f7646088d3004a142c1ee82ef058a233c4588e170c9e14ec37d886910fa411c88588d68ac3234c28588b1117214e425dd10b278a12ea032c5610a1601940318061221646449e284bb0a4e14822b0c8d3002e008c891813b0a16018c030910b23224f1425d852709ea158225dc50b00c601841ee832f06b6009417780650b0618ac31386ab0c5a45b2012c50b09763f5c01288b90ad6225a012c0250976142c1d085bd1f12381225dc3dd004a34d494143dd8afe226a02fcabb0bd900962bf83dd004a017c031806111363e1c13284bb232213e225dc027002e17e472683de819f22c429988bc804b00942858023002e3f5c891813a804b0f742bf806300be033c25d84d31f0e226c1328027002e009427c94230bf21a9c1ef44bb819e0f742a6803b09760c7a067c8d311820f742bf806500c2033c26988b10a7614942b8850b00c6018402f889b04ca0cbc885862d06b6222c46b40cf87ba142c06780c1007604dc0eb83a087bb0f748918023002e0502287c5710a1d0f761ee857f00ca018c02f854f113622c41328da500d10f76458806500be0f740348da510b10f762858fd70b0a420c1ee85808b0b142c0328061063e0e8439090a10a951606032805f1a2e37f46fd840f1a3515fe11d806300be15fc69585f70b0219da2bfc23b01a2030400b80250afd160e46988cf11ae47d44644581802e009435082168aff0a4c75f45798e5a3b1a2bbc69d042d15ce28580c1002e4dec3508db28ac322f429688b88aaf3c7488b45518d5a4a8229ac587209d148e09b84fa8a1f0194031806123221492285d123114a22ac285833311a5142e891806100c6464439c93c5243a4c0c196830111621cec316850b2012150c88c86690cca232446288bd1172134439785cb07963ec2285c06500c200ec95188b48a071ab437a45018bb21b4431544ff8b9618bc2f34049906e21043f387c50fb60122275c4eb09fe33dc3268c5689ff190431a8c4e89d72b94586863316210ab61568d71279a3bda25fce630486350225dc72109e90afe12a946485730ae415f42ada1020ab46b144b587d63bfa090c12101e912c606380a6895f382c29244a3870e515224fc6ed0de63b3224ec377073912363e28284890b1214972917b189a19545854485890a3184a1b8b14890b45e48bd864715c910362068da289073bb477e84091e05094e129901a856f067c2819523056d120646e88df0d5e238a23ec0c91bba0e2223dc521224a1c8423b44799e2e13e223bd2ab250d11d63948ff288e31c8c234c4e309c200d2232c5d90e45118658a8abf059a2b4a081c7510b82040c2df40a98aca02a222bc45717ad117e4e083331325115e630833316b910fe2a690c8887b067c9e4421d9d32087419444318a5a27da1a4c34914fa159c641434d835a0d346f04237846e35aa1b2c3651bfd106e2b6856914c1106626d851e87ef15b44ed43f5a44e15ac92743f396862d245a593d3168d0fc62ef844d0d25049e4a3812713250fb638e86870abd0f3e78286ef1d890ede2c4855c8753041426541c5862a275a0e1c1c503850e9626b84d925a90e4e31985cb28690e461c293a486f7051c3154373a63a00d42f0906086d736a44d643698c9619545e94367959e19245644365a67e449215ec073057a46421acc0cb263a0d621afc1f7040600d21accfa72929037e06f8fa0869f27e44a4812713290b5629e82d51f91) (ReplayFast.packedGroup 6 0x46c05780950d1624da08dc0af0d42046a367c63f1891046e04a8fff015e273c4cd89cb12da1ca408d89d304da4e9c35586c72576274442a863110fa1cd429386ee8d6b1b3c3a7468b8d2a1a7c35a45839f5e1672057c0af0d16160a381c2ed05be036a2c1c7032132159c2c1470391b61672379d43d0e9d07ce41b8851257502be057873b03e61bca37fc4d30cf11bce04a80af0d1624dc37786c08207040c3a646ef89aa37a4906858b24151bb6a25825c8d9b03448d740af8d16025405785430d9902be05781f3812a076694883071b960e0c8d28051065607cc9b040af812a02bc2a181d88d9b1b0449b46c58b9211c2057c0af03b30764360c567139902be0578527139e076494889b1060a02547ff89d50d8218b42428003046602dc196936124191b061828fff0d8215b460f858b09aa4e649d38dc31ad61c8c24c86ab18ba10dc2e491ec8d830cdc4e589530e52080439a896d11020b343af91f10d771aac9d342dd804a0cba0ecc68b126d07560ea856d0ace305a0eaca650aca297a091c4f909b2135c10681fd006903062cd82dc815f1a2c0ec85b90ea21a2c04a812301823ccc2dc86c50d7a02bc36081a703aa1a6407d86e325220c147c386cd09da04e40f49481042d030635380af8d16076434580950d8202bc2dc81230d8a1aec06086a88d9b185c3078d488d8b1d4c0d391528d77025434586c10cda02bc2dc81231e661af437186c509da3fbc35d8751034e0c840ea8723252202fc0288131037d1b162dc8751012a1a2c360866d015e048c79981a703aa4a4405f80fb060a1aec0f29347040e4acc30646c18a860762057c68b015e076235fc6d10ea91aee1328d2b146e15b456a40af8b721d443458095024616e47ff81a70d76454c0ea84ed276a031c34d86e31ec202ba35ec0c701ae075235dcf872521168e2d180da8b2f165c3a8468b812a3ebc2ce868a8d6b04dc9f8854d237a51c424891b48d1b1b5c346468ba4e226c44ea868b139e1ad44cd86bb0e7227344b6862d0aca0b3424689c70d32274a35dc6b50d4e1ade4e68565138d1ad6345828901291a465e5856517a11a3e8648d6a875701541d5468b8d164a4205bc71d016d0dee38e872106f51a3634481c92146036a345d3f5012911e6325863115bd106e20d8c12802f005c23c447b802e11ea238c01708e111a600b84688207005c0814477802e11da1b9c01706e5098e00b8262874b005c1d2435f802e0d7a1acc01706b106ee00b81ba844f005c11342e1802e0b820b0c01702c1039e00b80e68163005c05840f3802e03ca344c0171acd1a1e00b915e8cf3005c96d411d802e0472078c01701e119a600b8e488cb3005c8e34005802e001232bc0172661190600b8d988c6b005c9ee4621802e4eb230ec0171a41186e00b86cc8c2b005c97f4297802e0a5a308c01726b5183600b934c8c0b005c9934177802e05da1b7c01706dd180e00b928a8c03005c6b245ff802e4c8a25bc017096d130600b84c08beb005c98e4299802e0a620e4c017039116fe00b8d468b77005c7bd45b3802e3c8206dc01701b500d600b80348b5f005c78b45ad8d421a549714095812a27222cfc30724d116162ef92aa879b0f344e344e7870646940dbd361065502f60e08591017a122c0ed409589ce06dc273929d001202522aecc61183e15fc2df8c4489cf0254271c58b242d12be2c58dc286fb1a9c11fc69925c5025627184af14c20254273823f06f9139e530811b06f9138e257809509ce06dc11fc23f0b161d4483884e30d3e1502271c1ad02da138c19f45418b16483497e855c89cf12bc04a811b036d12be04a83b70d3e4a721dbc58b1bb208121bec56718490b9e7a3862a85bb0b7417342d38ad615a452f4205802e1d441c38d6482371b149d34095876e0254169811b184e1a9c5958c2d0d3230ac2e6826d24621f0c42a929524fe16ba08dc01705a6046c10285631206516a102cdd906f906de2b5856314c9046e04a82d3023606dc39c82050ac630ca102c4db0b3605a485b947127561d4437186150c1e12ba0dbc095023613f4806411b93aa046c2b589368237025416981b70e7218b42c581e70a824e9c9d5811b274e1aac35389b1130625b416692a122de219c0bec4e702bd046e2c59301002e162c3a88dd9070e3e1c18284b7023606d49cc861702f906de00b858b0ea20d6c9d386ab275637646268bd30d4e2cbc39c862d011606dc102939885a727242b489c6812b167c04a8c2f05a6158c62242d3985e0b4c2b58a6c85a7005c2c5890f0b6502564ea82d3012a1614480859c8b0b158c2c1c9030b3902562c189c90ac61cfc04a458385a6167c1db8583251a27242c287270e521d343a886ab06b6158c61f8c330182136c38a8c408b0b190c39a856311022f443af874d0d564a843538b2c85a742642c186430b3e0edc1698bcd0b7616142d645bb8b161c9c39493a70ea230a461186ab06b61b4426d8715185516b639a88810ebe4e9c35592a10d4e2caa169c2d30b0b149c0f342d3876e167c2c1856b05a6005c6ec858b0e4e1ca49d387510d560d6c1608387096e161408f86d11ace29ac3f58a628b0b005c5348c35216e359a169c56b0c861cd4440875f1bb2162c1698585126d0b4e00b8dd9274e162c3a882c1070e12dc9cc86430e6a21ec41c817d0786490c88b8a6918a6)))) (q (q (ReplayFast.packedGroup 6 0x18fa1a1c3431a7a0702410c9410ada278240fc5cf1c411f6e3ed881e8ea7054438844798ea611e463e481fa46e2a1240ec8af150d206e55a856b198d06b61a681ad02860c7a40ccb6316c9205e6478569197d205610381f9102317fc030831e901b26e42b189b49017202c54785691501202e2b5856d18e52026912856b24651f6e2b5923486a30c1c68c83508c87190c18f47d98fb615ac3ec471ba8ea1c6c6564805954e15b46444801987e159460d47fb8ada278a3e7ca6f0ada30823aecfc9010e1d723dbc58b069a1d423d6d147225a353c20f8d5c8e9717fc39bc761063d1b6e9e3888e8c7f31bc2b68a8a8c5315ac2b48a7c88af15ac2b18aa48463031411892e887f31b241fe862886cf079411c41db83b618fc1b387ad08ad076e0ed863f06ce1f3c1fc862d046649944758f470db61d2c6b546db86ce17441fc87cf03b61cc431f81fb0042082c2d787c909e615341c3802527c1115e10483f90e6e115a0edc63f06ce08240ed46918b164e9c23487bd0ab1179e11792e885c71c742c582e3274d076e1fc81db0e6e1eda22bc4570bcd076e31f836704120d9c2e883f90d220e1c3e780250c7e08cc93286db0d3a1cc42a586a303b61d2c197469180420fe41b3869d0d461674348833316c62dda348c6910c9e1f823fac11502790136026805103151fce2e888eb075e49023f6c71f016918de8de90a728e1115e18b833308ae18dc3278bd48d6b0e1435a47c987a61f2231ec5910b85179e3f9863716b50fe63e787ed0c9e18dc2f3863f06ce18b41fc83d3271227421fcc3670f5a18fc2f387ed0c6e193c3e789d10c5a1a5c01085d10466499405b938511d64e549c98097003e0fe406d8017056a18f23f6c3670d2e1fb23f8c4d90ca91fb63fa87ad0fd918f67f894808bcf18f42f387f50fe1179e2f3863d8d2e0d9a2f3c7ad0fea1fec402863d0f5a20042f348058f5a20042b48c9290031a8c1b347fb998618f461647f788d215623fac7cf0c7e1eb41b3862d0ba208cc93288eb27261254a1782dc8fe72e0431e8b5c8fdf0b947eb47cf86ce18fc3e787ef0fe3193c8c047ef8c7e0d9c3d687cf0fdb288c31e89d48fd7119c90987628fcb28442b189f68f4b1e9463f8569195d1f863f08cb30aca31ba3f0c56323f51f5662189f688af1cc422b863d0fa91f3e31685d104664fdc94b80210cab07ec10580348ca315c4a0d463f8f5a18fc1b3865103fe0c1401085d10f9d19463f086550ca21eb45ae83350fc31eb465189528fb72ba42b68a3a8fb315a451c45d78e3e1c7405a811102ae03540d885d68fab30245c0463f8faa1cc431d8ae30c7e31523eac6550c9e18f458747d18ad628d23e7c21108e11f3628c832c8f9317441ec878e8f8f480c4c347c3839616342e147bf845e036a3ddc1530169175e2eb823928f51ee619b892c8f3f0ddc3cf47b7a27218f43dac98f066626f23d9c5b30baa05da3d7caf907350d962ea83648f5b1a741b345979ef204521c3c3870b2d1eae6448b3319161acc2e78e2d0cfe09b45d2475b8eb627fa3d4c9f30a5a28023d3c56914f11e962b1856518d51e8e7bc92968f43282c29b89f08f370ccc5b9474380661b3e00f82168c634d84197436786ce18c450b863d139d18c6318864913a1123e8b2848f0f3911e62b48cac82c7071c0b190448373136c0dc426f84de11e413786cf15b9192e6ea941922c9190e09f81452812085a1b3c7430c860d9c350879b06ee02b4325479f838e0e723cec4d501f11e6e32187430d421e6c32580210c5a0c14a0480dd28161a1c19686250c4e1ddc0c0479b8e86190c350864b060a1e66a05878a8f2f158c2b48aea8c971e54324864b12a51e569a4898c8f231354391478f8b5e195a3c6c38501b50a6600f82988f170cb43c4c30502ae044418f47858a6625623b0c1390ec11e0e38e85db06d246c23bec30d036e0d4a1b3c74306ce0cdca2f47758e3a187c292476d80c23e1a3aec29d0ef90da6a2784f486cf0da41b347438c8618b43ba86430eda1d74119862d060a1d0c363907122fa18a23bfc29d0a7a1df61ef83ac8eef1c7428c86268edb190c3b687770eba1d0e119862d0e851dee4c3852d13111de6504852d13f51dde316877585de52043b8d0d11b5d1db6119862d0d8e41c43b5c6250c52176c898475d8e624a4432482c28eab13543aa4743860a1d0c194832d265606c481d92e88c871d74321864913a91da6828849723311d96a4e814502a611ea081c59102051d8e2c392468ebb1d7450d4761826200d2176c2ed07311d7632789ce8eb714b44f847578b121564a398fa90892112c90c4755a45a441a3a9c5650ac631a2366c3830d991d0e1038201061a00843168233065a09fc0a686870156189a39bc0210b391cce146934a8e3751d42b58a9a8e3303cc391471589ba19e2387c1d305da0e82383c307040e3da46e5841b822604f2169c2d308351c165ac856714811c0629e83ac8833161c20c46d5939a1a2e2b189c88b3f09b48e5422783a23f0411392b8829f1b4c36a80da815f485c1c1873b0b3e053c8c74095812a02bc34581e08b6316c44d8411b8662260a057c0af234e046a2d8c5b11305046e08d80af23320de4380839a8d83159c536411b8236275a0ecc0550b5d046e04a81d902351a2e35080ae82374a44345811b0d811bbe2a68de88d17) (ReplayFast.packedGroup 6 0xadc01e4707807a36bc693831d0d3a190a173c05103d21c8c13185d5042d03860708fba856f1c2c1d040d381a60b9a01ec03d128a15ac4fa424f80e217dc79c40718a961ce42a586cf00e23e1ca048305065a0cac0a282170cba4d1a038c54b0e72083c3388a39081100f6127873103b6152c139803d00e208ec1c5831704a609840fc82010e0e09f44364071a03600f612781db07160c5c3d682b7047606c401e8055041208041ed83e10e0e0aa201ec73104e6152c6bb8eed007a297c7c5807094bf3bb46bb933b084250e47814475875e216215bc475056e083c0c44475856e17ec23a467b8cf63c2a23ac2b704221eb412787310a9609cc0ed8f87060a04f40188117253e11d215bc7ad049e1cc42a5827303b60adc52f80951aee3bb499d84211e06178624385e094bf01541ed8a4d87c200cc3538216948300c400f813c8bfb10847918f02856f5024a4e803107c2527401887ad049e1cc4139854b03b60adc23ac6df08063c2c99d88fc856f17f439882730a96076c3678e1d1f0e0c14a4e8409022a045ca7f937d1dfa4cec1ad82b7111611d23d6c24f0f5a082412787ad0e6219d42e881149477031406a81d6946b1a8c261498d9b5a36dc33d8dba920f12dc35447ad8e6219b40d886768f1743447ab424f849e1052367c30511e9183e6bb80df1ba112fe12a8409860a0ca41bb8408882b241c4fc4409860a1e2a0a3c0ab1e92051a158d46b13f1093e1588738848b093c4c682451329093e1278243097e3a2c33d8e7e8757090c7454291852216f41d042e7881234ca15ac46d14e90ac63d684150cba0ac41cd879905620e6c39d8547074216e415a8dcb063e06b451a42b58e76151c1d085b9041a512c09e42b18f5a105415882b50c1e1cec2a3865d05260be432193950e42233a158d02b0e76151c32e86cf073a04042de829305f2190c35482b10e3e0c741d582e708d91b3e32e82b314720a4c17c8643018e1c7c18486cf239d28e63098114946f40fc7e144099a5a10246974579812a2b8c5738ad90af22b7220ac7ad0bee19c2069c0d30842105473640d381a639d247ecc5911f926566948d308f5b265439c42ad8f5a0ab24cac9950e750e9e6ad8d61074e042a51ac7210ab5268669d8d590cf635424cac9950412467ca04813d0616045c7be4995a01a0804383831f0e420c2c12f83a10b7244ac2ad498d9ad2350433d8d7892db44ec89a4291820a0a42051c6a9014611b24a7c4f10bff0f442ff452f942614bc50346f189863b9c1d284f309ea0f4443e43cf879e3c2c76586f11e051e6618283770f312506182837506ee0d9c3c548ef841207e447745dd895631d22edc71f0bb61772487ce311d021d3208acf87022a5272483c56b1291240e31c8a1691fb479c63148fb84da2cf247cc56b155923de2528c9c87530ea48f983a091eb0c7c02881de91e7187c19648f19eaa47ca477c739060a5024056821706ee09543c548e5a30a317a462c2550c264d1a102c591040922fe32085f520c1171645f8533116515061ec81351ba906767e4870108ce4dc42c3819d1d3a17120b6c38709c6162c9d3939f0922113c2a0803102d91ffe652856b152515be26a88c50762157a21cc56f0ffe10e2471c30d055217d246fc7270e522fd2328cc670ca229c246ec16500691dae11990710d8e198c3b5438d871a1bda452c8a50ad2158c64048d3824a234a46dc8db17b215945f448db8ac615a45ee48d7974215945d848d387863752467c3e30e4523265ed856917cd17fe2ff831e918b135499b91648f131e244ea48c18ace15ac4f748bd93ba14cc4e348b9927a14cc49b48b5930e14dc4c548b18ba24182457d35111460f4c30248ad93ee15ac4a348ab826a04bc32048a598da159465845978b2e04f2093c12713ed16965928bef17d603f45c545038956140a22ad03d08aa140a2d1c5a50b45208e2b588228dbb0aec72945ff8e4217fa275cdd90db90d962e8836484df09bc27548a1860a4c52145c03105150d2e04a8c5085730d2c15c489589ae4b5a0b0c4ed02c118766ee861c8377136c0dd4079882a01e23d4c7a914490d5693c8354819f1cbc0674835826e08244518895270620d244ec9b50a7226c23dbcbf90ac62fb2296c99f0a5a2682247c9e50ada25120d8c2010361050e3ce844f01ae050c24743e38e421edc9064053a0ba014c1f1489b87960f244ed464b81ae192a44bc20d256506c610481b0912b0e9496b8814911b14cc4db473789a63f2414e81310cf117762ee87369113152c2e346ff9bba0c1c6e581310dfd1e2629c89f688fb032c23e447583b6317c6288475187506c6182823306520cb40d894090f1209fc443cf4509b619e2442c30504660cb40a992a9029921f6098814c90df228c40a83d126a117fe1848761016617fa436ceab21ee3a22431c35d239921863578867111e4ef437b449f93f615ac4a543cf893e0f3a42ec1d1260e4dea090c723022a048242dc2011da5213e5058567128117160bd85c4909b323c2b68aae82c727c42b589408187030c0b1484b8f2e2bdc2b28ae88dbb162c08f874d0dba1a2241acfd705ca1aa2418c16526e120be02682fe905b327c2b68ab8904715a449c44318862281240ec81d0ac615ac54e481d995e159c54347a7903a22bc3d3463f8c7e48ac544463f8ad615b463646298c52)) (q (ReplayFast.packedGroup 6 0x48c1b8803d04d209f412b4371824600dc124852304e61a6402682570752121c99d827d04d3000c1b8425784921a9c2de4249806e013412481d125723dfc24493a3098d092601b852304e601342618123007a4a720e2c4c30ab9048e02681c4807b00f4091841f084235da091cd6d084e3c0a053cc61183e12a4622404d82460654692804d006e048c0ca80a711461ce44a7866b0d4249b20cac03727ea152a091c04d006e1a740918137049213d2091c69d009a029e34f83da809b00dc0ca80a7009a3e049a88e3128723ea42a3404d806e152c2a688a3026e09a40e8869f02464dec02684b107fd029e0ca8037014e3e049a88547270625046e240a78d2a00dc2a5854d0d3a20d4451813709f207449bd81230e3a135c0268ded0d3e42d42e180a705fe01c49208753073d06560ca869d0d42095c2f085bd05de09f4740871084af065401b82270e7a4d44139869f26764a720cacf8704ae3d1c01b86a10d3a04cc0ca8663080638c41dc855884af1a7c384803726a2089c034929c8493135c02a869f07bd091e776933b0bfa35da020c9d5138e12a44e640378f16010434a8249048e010410480370d3251e201bc247006e09240fc80550e9600c418286688493095c1238041006e081c204843d04ca087c34b820103120e9401680bf019a100c34c84c7055a09221d2cf8702620c141d2850e887b091c12b94810813091c12880371f0e04c489093b5093a055a08ac1151422129c4ef43ab8d0618aa12bc4bf048d06467a38190848f010434b85bd0d360102038c6fd28b9010602080371f0e5024182807109de1a7c34e83df076a1c8a076c8bd0ada22e2038c0410d3a00dc702804101da00dc12b8daf249a16e41b681ad22c9010602085fb006e01047c384ef026201c412b81f9048e1964715941684fb08cc204425780e216f2020c03700823812124c905121a24447128908848f09e413e80c501aa036430e4085945e191450e404184ae00dc076934f09da150c0388249063a16a40c4852f010a1794104929f053601047188f471ad5010636f82ad0502091c9848eff1dde374c6bc8473008211741d590ee848f35cc7848dcd1d0a091c0ed863b0cb50a6e43587ae810b150c9a781310b7a02147a3846d0d5102160c482ad081208ec1c582511ee208cc1d08e2b00061b7c14085b923720f147848dd31d5a3b3c7868d1f1c3e021414d8283087916f6a0584088a5f01c401b80ed269e0c7409885bd07420e7408282b306ee0be40ab82510659095e01b80ed0a8617dc0e24249a056407a0e2c4bf0ced028e051901e81db0924076803703f2081c6d7924d034e075c05f874b038a0ec40388f671f0e38ac3ce424981da1a74076869f00e21d0c74981c5838a095c01b41c581da469c39c80ed00e2199c0f0803681db00dc07682490a5e018c0e282090de2000c3368e051aee0dc4735912e838b092401b852f01da01c41c583171c0a01540e2867500c609bc8b390b51aee3a24121886c8af3032c1b3452f8e760926124854d00e223ba124c2490a9a093e2fb87388493153481780ed81da0924a4084bf01db00dc03880ed00aa06540e2c1ff07a63ebc3a54195a16a1022031c063038903b601b80ed1c09051e05f80cb05f103b601b80710a9a467c39c865d03c101c63508037049e01c4107820107160c5c338819504de0a3c149839b06b621ac69581470af221b41d080370b7a14bc01b8671032a09bc1cd835b1a56051c0768f47055915e63c289648a5f13c47c340ed874200dc0768e04849f1a8412744a595ba2b9c56f83dd15c5093e038820f006e0804338824f0e7a38141378e6b06e22164216c6a709850dc604a81c50dbe0b4e785828191fa2392127c7390a9901c601b8071041a07f4049874b0062093a038c6a1041a07f4107803700e21a9ca3c9413049f16bc07841478af22b8208ac4a50956279a038c293041a07f4107803704021a9c1cd83a1034e01c49a78131063a045439d84f30f0619dc26b85af028e3d24065862306f21b9208ac037074203b62dc8d6a80e308340fe81d7017e176c09185af063a1c8a031c3150a5d00de3c580370d2a00dc038820901da018c34c82d281db1a641ed4063806e01c41278115040e0804031828106e201a2031cf470806101474080ed00620364349813d00c60e6a1b8c071040223bc2a5428180e2082408a824f28720a041d085bd06e209cc336933a86e30a0412783a10b7a1cea08ac0370bb20452140c24f11e20e82127c0710493094420441919d021a4a0bcc44d078101c680d807082e73c4464e8ccf06e233ba038c0370d2a01c204cc4c3055901c601b8697049e1ce413986cf00e2152c2428d77085a0924765839726fa0452038c0710d2e00da038c0710d9e093c39c8273090a35dc72e83a11c3a06441c5902b1ba200e415c8281041a02640b981791c7e106c703442d925a0ade2b58956807b3bb4774842d1aa900de01e80370ee2406a01bc037007a0adc1778209040e3e1ca4e94811ef21fd201bc037007a1c2415b869d0cc6081c34f8f8707b604f4018840300d20b4a15bc03d056e1a7415cc3050c850ade350803c806f00dc01e854b0a8e19ac33381cb0b721a8432187210e82156a01bc707007a349c1d0839d1b960c7c81582b9069a0adc39c854b04e605c44a48945126624bc0ed8036856f) (q (ReplayFast.packedGroup 6 0x1022038c037002a00e47c3812d060a50240698217216a0b9c0f5832d0a3201c2069c039060a00dc00a8f87102a36bc26e90d704d1005601b8039281200540fe80d3005a1a9c34d861481a75024182803700724fd400a820f02ea07f41008f87025a167413f8477255202ac2ef86710e720ae200ac0391f0e04b401b93f50312005410487b30196033434b86e5049e02fc06684cb0d2e024c0a38305251a153c08085f10bf219d475c88b300d218643e64015806e00e49fa830528120e2c18b8175002a00ac048802d011a024c05f80cd042e132c11d846d048a1cc439c82550216034c140c8ff0ad22402069c0d306761f747e69095022a34fa122c08d012605d405f80cd099611b4016854f253a01a4138810b84aa42b41964015a8120c1401b803927ea05d40c48f87025a005417390b50e3a0cb499085190e764a3412284851d12189c6bb8eed0572090c34c810e802b5024182803700724fd40ba81891f0e04b427e838b062e08ec40a888507464aac05590d70bbe216c9ae86df05721cc439d8739015a097c12a835b06ea0e8419684b3039a05ec24d85110d5211bc22880150502042c19d87dd0fc6200c7e6876707de0b4c1508dc08217312c6298c5b27a6317a00ac6df04760e2c18b833b0fbe1f743f1881310063f343b38015021626544d082eb05a5042e06f898d081e36fc0858dbc85d746dc1d342d3932a42546a140158876005215cc6df251a153c122800306720b4a14dcfc11fae0dc46e282b3044e0be408280f71f524dec42e8509063a0b9a13fc1fd041a2042138c3b90245091633b866d0e2a2052051c9fb27da27d203cc4ab0b6900e601b803900f20e6c1b680a280f300dc182803900f20e5c0e58245015a1c04353820f112d01e601c8037073a0ddc03c8245860a50247c3949d0fea23d4014832d04a22be42e887750572163c31040798a7a1c049768078814706b49b840798a7a0eca01cc03700723e3c39c8f8728120c140a287f511ea4df4462832c807301e4353803880f300dca048f870072028c34f807881470c141b284d303d21a8c10b4079814600dc01c820900f21a643d1949c80f3028c10481f9006e0c14a048f870072418434c92210bc60f4403c90b70751028e01c869f014505fe1828daf0cc608cc21140a380721a8c0514101804202441e783a51255028e1829409006e0bac85a82170cee0cb43bb809680f311b43538699014500e601b8f8728120c1401c8f8f0e721fd447a832d04aa184c14d4039806e0c14a048f8700f2130c01c80ab020205fc122933f0a9e1fd447a8dfe848b00dc03c84c31f0e502401c810102fe060618287f511ea23ca0bfc3050156134c830813103d2098c13890ed0122024ca3c867702fe53fc0c0832d0a26048c4738245121504061828037015650247c38209040207e417590ed267e04c426f827f0a9e147a01cd4091f0e00dc20f8079098600e401b84211f0e19d40ef830509a6418409880b503d205540808faf0f65040633a8095073e28ec0eb8239020234ac252439fa8123e1c0988305073e0ca457c8398884300dca048f87083e0c1495486ff02fe050a01cc20900f20bac001866d28123e1c01b8039083f04f4014841e807301e42618f8703be08049178189060a00dc830813108423d5451d86e7007202fc06481d6807308040c4823b281200dc27e814d037e0e8c1408dd31dfe3c2401c8d7888474f2c1944421884209441d044219f0e04c4182803720c25024194839f86da06b428542eb860a3e1c01b8233148a221419680930f3a23d20efc2ad073e216203cc03700f23e3c7c091a7060a527447a84df016901e601b807905de0bac7c39409060a077c1b2c54f11ea190c1b287f4883f153c3b241df89a607a42bb41a78d0e18aa026c255009901e61cd83a1034e00dc0eb80bf03be153c7c39409060a0db483083c5026212ea01cc03900f1077e1cd83a1034e075c05f8a3b006e3e1ca04830506da0f1420481df02a60c9c2858d4888130cb40f2847b01e643ac05594ff26710ee623a83e086e31c341b88fa88767171c2e081050e1a122426343a59e0219ec755439f89e23daa1b8c5930b1e16ea091c123007a10bc21184291aa50ce699d913b227e25b217fc1c109160d0a148d1d90e2a00d2124cdf71bf6103c6fe41d99a2a346a0cac45308b237e20bfc5d920c1048e01e8123084a10746b841239aae10ac775404d8d2a4c6201bc78b009a1a8c01b812302fe01340ca85471b8a3f5c39c825f0d4e1e620cac8a3129e4d42026c03702fe06546e281d9009a08248cd894083b33f5c0e8882f26f5013601b817f032a3f5c7e08123009a04b409983050e720bfc12f81d90d0e19c20eccfd704be3f5c0e881870e460a4c14885530b85065601b812327ea151a0bfc19502471cec0ec86a3006e09240ec837100aa0f841d983b102464d842af4123824600dc11380631f0e0134124805503b20dc41f08031005a0ecc078800307160c5c1cf8e1d04760ce43ee87e30f0e1d9c7e8860f02fe38fa1cfc24900aa00dc0ec8a4d06e3228c09b85fe83b300dc12485fb07b651e421a813703b213d2091c2490bf2048a134c17b0abd092601b804d0a4609241398269044e28d401e86a3253909f62e885d684d317dc1244257945628bc7c28a32849300dc1138249006e148c1398699009a) (ReplayFast.packedGroup 6 0x16449464355809e165c7c342f18e6214b461b875b262625cc2178430835b0e14811404f806e149c0ed8305002a06b46ee8dcb03f2081c027826901a603cc2ef938f037d09a639887790eb64c4c4b98431074a1ea2027c383234a468c1958113009e0d540558038835b081c0d6826909663e1a134c01503b600dc0d682690a4e1a6417887d525264fbc04087a1059a4f8c21242698e621de4296931312e610c43d493050d62109a0dbc1f908d209a40a641ad806e1cc429381e7251900e6293825304aa25b404a4037836206dc6e58ddd007207e43b081ad27ea076c1828015093a0d441ad83e70e6a21ec440887910a61d7c78c8037089212a46034449897e222c221844886a30c148118350897f20143d58e2d0ada2aa2254ccf91a062d142a88cfe893b00e40db8dcb040e04c40d684a8836f07e401c93f5060a06dc07c44599baa13541ef941306e106de01c84d51f5e081c0fc93f505721d2a0d6c039060a06b46ee8dcb036e21f20d6c03927ea0c140d681f901f110be13692ce81f313543c8842f244203e2217cfaf0f2237547bc8668835b081c01c93f5060a1cc40d6845902ce04c43774325837e1c8c6a4822d0b5d059e7d7842e807306c4182803903f20c946ee876d02ce06620dbca91234a0e0c2c281b6864b00540ed80391f0e12740fc8133064a12fc278904720c633e2278c87b110221e4429875f1e3213c42828c03171a2c9c5ff80fd180114162828cf3177a218c67a45058a0a249c67d850988d21942282d3050d624a8459044f199f2340c5e08b4501fa33fa266c7ab102d12fe01c849d09773e1c09984b3825a12a6182801501a2032423e948c864b076c192803707cf1c9c3928a26806f1cd443d8839006d0c960fc8f87026604b4182832504ea3d1406843259f0e04cc09681db060a005439a887b10f220e441485e90bda38a42e48717078634e49b2876d0ae611a422686990ae20f041f3850519c223241928bb2893b0c1401c81f91f0e04cc0968473096212a424e44b1a6ca48848de44a98e4e1ca4500449d83b61cd443d885308f6286c24e8a16894b3764348449d934a25dc07e8a1888f71cd443d88391fe617a471489290d8911ce00a801f24ea034201cc305007208cc22bc8f5065900e601c830508ae372ca4e81f9022e044c1a98c9706b6371c0bf44578072115c3938725103511be2c393710ede413a22bc0150072076c39a887b10a61274252881b08ae11ec2b58a5c88af22b443c8f1911021d7c239856b08de115a252c1db0e6a12240b1449d82c6127434c87a6893b076c39a848990f620e47144039836200e48d2816b293900e601c859b1f0e512ca4e403980721ca43938a950ad6329a01cc1db0e6a21ec44088391092122422e80388913122434c87da89130c1424493a70ac21a6435587330f4e087c245c5cb0c111226714881c890f152c0f344838e4e3fca23acddd060a1b32237c863260a1e9c34c8ab088af11bc23a8a53149e1ac4950434188ae0d0222cc45908b911ee2d28bec88e70ea49508473163d11d65c5856b149511ce59d9305167d11be51e856b163d11769d483870b164e9c1c287bd273d11661828dd90ac207e4238401f8b16376498088150066007c2b94453a8421d3a0d6ce270b3603040d686be889725d42b3892e889315c46b5443d8a4e4a3486489a28877136ca3444358b8635ac35e9228885f06fc3c8442b9ad616242db82e10e2110a6279836921c909e606a82792339109e26692a0884b27ac2b489fa884703a406d441398f615a46554085882628bc4e1897d059a021475a4421945628bc3578a32882728741e589f882e705cc1ce8ee885e7104c17943cd93920f344e743ad8a4e0eb4031441f827218d220ed059222e288220bcbbf04da2d0a209d3ff0c9646d2207c0ab1e924ac21f6c08f07da34e2206c5870ae5102e6ee881502cf059c270844d0abd10266658cc50d66334a1f7cc950aca33a21e7c5cb0c0e38642f443c7999623ec5d743a98752478c66443b9818a031c37343b3990e1e947d288a484c301a413083a6875333448eb8ccc874f0ea420b83a71dd6104477143a98906103477484131dc10e9e20e840b1ded0e9616693e2873f19b40018edc873b0e7465e83c7079632321cec3c9079631c2053cf11014d0dc644a82b9282e11248da4365945e2894a238a1c8677158c49d43278e3a34e42d74085810a193c3248a1a863b43243ce431794b62522175c0650d510b4e86a879c857300c413442a185421d820c8c40526b20642150c44d0f390a6e36b92cc850323e465e4269889a505a122c39b073a0b7c0e580da84574dfc1cd417f8fb618a43d393d31015051e2b589f8821f1cac115410b8a6e22ea069cd3908ed02b69a1855a80e3112c2cc40398e363fcc53d40379fe638a451040158f1600dc01c80151b8a0dd41bb8fd71f823e1c09683050f660dc4149829b102a1c3c95580db0bbe163c4838fa8802b005434e80391f0e0054350812d27ea0c14a04817500e200ac01680bf019a085c8d3817f0a9e43b434f84c500d20a02038c01500723e1c0968037060a5024038873b234e42d4173850d065901c601b8015015a5024182803927ea05d47c3812d251a153c03880d3216a0b9c196877704de3a246bb8eed04861a7c08740d386ea00dc18294091f0e36bc1778423064e))))) (q (q (q (ReplayFast.packedGroup 6 0xc14098816a8157007c39d8543064902162a3839d04aa1cf200fc14d003d00de34c8198803f007c1008191010a00dc104835106b60d92042c20704020c1c1c191a5017211d200fc14d032202140b98209060a080401b801501a6007c2b18cef19ce33c41aa8ce8803f064410481f9060a0e9400f40858322007c182820903f212c2040c2ff068618f404a866d02ea0aec7f782ac803f007c01b80150102080410486990d3e070c0428d0f181e2f1c5a48d011a160a7c1ae859e810b02145948c051822302c5c78c0d229e09b41f2810c810b070c0d18085015606dc6848d05053e0d748e541b7a29e20dc4208f190f8a4c147898b4a8157070c0d1808526520d741f993d304da3412042cbc3164602ac317901d2541020610080811f0e04b4182813303f2064410482f104aa09440d6801f0d3e05cc01b8015094a49d4334808513ad068e5df8cf7168633f4166800681a72ebc66280d317e1064634c801e82e7007c437808082a34dbc632414d8d3e007a069cb3d197a333c66582cd0c5e1232055cbc3177e453c5e34081860a007c01b81f90412081c34c82a90bc62354238401f803e0c1c10080ab03f20664055840b003f08041048081003e469c3544081803e0804055935d03f23e1c092820927ea0c1401b8081074a3212040c3db064e09cc2a58e95078e0bac040883f104e13a4268841281a34eac371401f81560054068801f029a0c147c38133025a07e40699275037d0536055814d026604b41828472829b02ac068831f06120c2c10392730b3615ca00fc0ab003e12ea068c0ab006e00540a680d102e6080418282091f0e04cc09681f904d206fc0a891a7190905461ed84c30346151c0c88261038a054439e41738d2a0824068814d006e40340b940d18156005400f83051f0e04cc096826901a105ae39c815184aa4d2a00fc01f015505369fa80ab836e0c1c0fc820901560ae41d28a75036e02ac1838ddd03f2082415c87a30cd20e9401b925b14fd02ae0db830704020ae47b482071b96106c15c8037015605348d38a7e829b080410486a881570ae40db830704023da40b583510156372c6ee814d041207e400a86a905420dfc260816b02a10ae615c8325063a0ae60db81f9040e372c6ee81310b5e06fc90e41b784120c140db8f8705a6081c2cb41b7836e3e1c19284d51f5e0ae443e43a787d60f3a0dbc03707ea0c147c3813102720b4c7d781b6873b0c1422b43538c664942193c39d0afd0c9618288f525820cb218ec03707e90bae20b8cfc82cf059c01a417387b602542948545098605ca169c2d302850a1e19594db0ea109e61718dd908e1044ea4188e081db02542a784c308020e9a040c5eb1cde172c682404d8d0a114a020c5a1266500de1008036807304540204037841206c401b869f01da02046e5830500723da40898ddd040e07e401a90d7006e013423391af06b619a4a4f81db0e620c9c6b583ad0ae20bac4458727063a2962026d1af06fe0c140fc82791b963da4089949f1bba0a1c76984c10b8e170c821858f065a0b8402640ed806e1a7c01b8081293e09d401c830503b60c949fa80ed05d71cd443d887910a63c6416a84bf10990b5639a887b107217b47f98e2922e9054686a934b086a09540a8842a8103020434f803681f30e1c30d408180721cc404093f501f20bac16a843d06a50eee2e48da686a74fd40ed8a4714ee497452b431d8aca33aa175c2eb0102149c9fa85c503f2081c2d7831d09e90bae07c803901024fd40ed820705d610dc3ce845885d709d439a887b10a620e4410848f0b9a1a0433e82eb18ce27448268ba704da2cd2175c7cf209a2eb41368b3881f3020407c93f5018103e6182803905e208b404093f501f10206182803903f2081c1758325064e0e941a9852703b602043d08e2926ca185441b8c87114a0eec8fc8f190ae24fca1a9c1db06a60e969b2922108cd0d4e23c8c870e4a11ea193c3250072076c19385270fd629d2193c63f0fb6120c3d3432585d6081c0fc803903b60c14398827304ea1cd443d887910a63c641928a17102e13342b4891f0a1232ea192c73510f620e47f98e29192215a466042eb85d607e401c830509610bae10381f900720c14398832505d63e1c09682f100a6103c12980950a960ce2192c039060a095417842eb80720baa178c1b51ef21cca175c16d14e905e6318835282cf11a40bc40ab87024782027d20926f2156a01cc695006f06c4182804f007200dc0fc8167015600b42f1906081573e1c0fc8131060a19a426980aa82cf013c7c3813102720c140b34039806e171401c804f03f2081c2d780370a4e3e1c17587608073081c0fc8039006e005402783271f0e04c413493f50a4e3e1c3b0806501d909a6064847d1a72055c9be40ab8a4e13ca01cc04f006e149c182803903f2081c05582690f4619a470240ab9ffe4e0201cc305009e00dc0ed80ab03f2081c01c87230b8a16ba01ccf790bc60ed41dd803926950a860988139006a417420f40ab806e013c9fa81f9040e09a47f38527015509a6182832500621d2a055cfaf054237a2027c1b1002a00dc02780ab060a09a40fc82f086ab4f4c9ec8e2485e31cc49b2922108ce4a32085d379065502ae0278a91040e013c01b801506aa0bc405580cd02160d0c46140ab8e6200dc18281f90a4e205423b80ab23f2) (ReplayFast.packedGroup 6 0x77e0ac82d0838f13449e041c5864614920dbc7290e4e1e6c46f41b3a4fa0cd404241b189aa37541e280ac835b1c7445584f883471c743f6419992c226420c4c4d307a64e3c0bac3d907a622fa0a1c9a31bd238141d8814282e7072c9ed407d89aa01f43c84165816a37520a2c291006a1c841fd8524826f39ac42c41239f920a74269853d010e4e3c09d412186da4d4a089c30d06da38ac7b8817882131c7c1bc81ad0de504060d9916481e303c48128bb5173e2f145d68f15177503c65b08b8316ea2dac78a8b7a81db411c8318a2681cb4e5c29b94571169034e0e393da817b4e5c968853928b101ee03d896280df2e8c0378bb6816b021c0a140818e4a218203ecde10159010697a83330ef500f63988007003e3acc4e2400f87061df2003c041007a003c00392750d4e0622003c00f0d4e00f4007869f000e0c1400f8081255201f47c3813300c219e411a87b3065a19dc3bb4081800e00f41828f87025a04cc06082352695003e020803d001e00a40648f9324ea055c450400f800e00f40078f87025a04cc182867909c209fa034c95d066e26ea007c03d001e01a401e8007060a221c0998f8680d300f4020818924ea003c0038305003e02047c3813300d10206182929f09c2181203ec007060a006c26f80e480830c1402086a7041a07f413c40418082001c08f8391070e00f400f807d0102023c04cc4b709d502060848f77042e00ac06d407d81e21aa42c590708083001c08f803d060a007c10888af0ba21a9434e86a3024207fc2fd85f70132121c38c80bf00ee02f4263949b055a22ca003c305003e001c1c18a9f1db60ca2003c0070d4e3e1c01e8133025a0104182801f216a064426d934a80d342d40da40418d46001e00386a11f0e00f41828041003e001c35a8367025a4d2c099805389b60642020c305003e001c35a83671f0e0ca41bc803d026604dc09680ed0082083c08980bf05ea01dc0298d2b11da158c4744053803e02fc03b83050d6a0d9c01681ff2696446c19685f90be24c8487684c500d222ca020c01f0d6a0d9c18283870d421a743a180f5008204cc10b82f100560812020d27301a6154c3004007807a007c00380811f0e0c1400a805303fa03b493a806109c212c405a8041004d014e003803d1f0e04dc1828053026601f4040c00701da00f4182801f0d5208340fe8101025a04dc04081b5268e0a1a080d27305c611c2003c0ed007a0c1400f8211115e083c0c482f702463e1c0968113012602fc06580cd00ee0d9c37184c9065a4d2c3a685170a221c8c2f881012282001a089c1ff041e0c1400f87b305ce06d40358112824707fc107803d060a08441c385f30e46048404c81230227009c0b24099a4e60262076c6950d3203b203ec19109b601f2076c69b007a1a5c7c38137060a014c099801f0cde03c43a1807d053603b203ec01f00f903c6182801f0d361a5c06e80f10266085c85a819100560cb49a5850d020503c61c392730b164e9c36c868c81cb4a7c0c840c188d203c204cc64108e100f601e80e50b36485a01ec03d0d42044a01ec03d01ca0304089820d1f0e026409e81810b36477a04cc099060a007c8308fff0c3e184c353814482270394060803d1f0e0264059c01f257d026618285d1116208443fa403d81321a841828457003e03940608099041e08340fe830525523ffc7c381310ec23d2419680bf00ee1a9c264811301ca3ffc182801f012a19dc44b9381007a144c0a2409981ca0c14060801f013241c436381730e3a17440c880dd00a20154a4e880709ed026600f80e5018202cc06e8099293902ce18280c101ca026494f84df29390266182801f20c222c42698fff032204e4059804700aa13dc36e80950cee02620b9ceb90a2a18aa0a2d017012a130c0ef40c181820392091c5910d2e0d0c06682bb23be1eca072c0e5060a139a072cf87003e03940288123027a1fd408b827d0d420642091c3050d3e1a5416940e59f0e0c1400f80e5028a014409e87f511ea045c2ec85d1065a064412986a714825224139816d0a92048a0a2cf8701ca0514182801f02e608e49a380d5004e0caa0b9cf87003e0c140b98117022202d20b9c305269503960b986a7060a3e1c072829902e604e40fe874b116e15b444c40e59f0e05cc1078131060a007c0cc80e502e906667c38131060a007c2768175836a02d41b380d5004d05ce7c3817302ea13bc702417582ea3e1c09c8131060a3ebc33c417582ea05cc7c381390322039600f84d709de405c0724175860a05d426a929e82eb3e1c0988305003e05d439184d70b6615e4399417582ea3e1a0b9c1730a99064600f911282eb007c2eb4173860a3e1c276801f027205cc783929f042d05ce7c3801f02620e1c0ab84ed060a02d20b2c71d060a007c39982bd047105362db93ab096d048e04a84850cee091a03ec07d0ce609bc0a640e58cea025419c80e5024602520a6c0950a52151452f412b83e63f0a003c2f71a56001a07ac1e90255034e08480f4801f059400740b98db21b5c06d40ab841a07f43a5408592b614c44ac4007962a2c4c5888abf158e1184003401f8362007c39d801f0e72007c04280ab002a402493a8815060a137412a832d0a22435c2ac40ab81560c9400f40ab803e3e3c042c01f010a0c147c3812d02d502167c380b90156021400f40b9803e)) (q (ReplayFast.packedGroup 6 0x23c2f2831f008e04f40ca86a1030e149c3c492f72186227476382711151011e0008047002e1cc400381f1005a17943bf40178d4e000400a8017000207f47c38051060a007c0ed803d063e1c9403d84770b9217a441e8881208e227419b856912ad01ee39882730ad200444e440178d4e000400a93f5002d011e00080150002007c353831f0d3601ec9fa804680f7000401e8725003e076c18f91410329011e2b68308802f007c111400183d21a84000807b03b61a6c0cc829307360de47e1935510720202000c1e9002e027c350838b03b608ec1728aa30e1e07dc43f8fd706b61a9c34d80a50242011c09f8001024e39143928ec7205100066f98def0002038c3e59007201e42546f5825301be3472023c01703d20b947eb86a70d3621fc1b685e504dd005e149801703d2399c2ce93550e4a1a8403d81db00fd005e00b809f2902011c05f9064808f520402386a103b61cc41af854d0d4e03d203fc69b073606641ad8ec6802f07a4350807f05ca005a03fc1db0bca01ec1b28145063a0ce429381b301ca134c2ce836907b24d5200bc6a703d22a8c00b81db00fe1a6c1d080fb09a6080c6e484f302f615ba101c52701da0b5443d87131c2903ee13a82b881eb130c18a801d80723c0a00bc1e90d420dc417286a7013e07a43508371040607dc55181db0bca01fc34d839b07420ddc0eb80bf01f616bc13283210e4603d400e83b5002d0dc60ed85e500f621cc18e83390a4e06cc6e480e4863b257c19a898e85730c5416a41e9813e1cc44a6827b03d20dc415c81e903b61ed489c86a108be0e743e3853907960c721cec7270e623ffc38092a507861ac41ce9117035220dc208884303d90f662fa8354857307a4398827b129a027c15c837184060d7e11993f70bea4e2c1af42b98e6244e43da82390a763e3443d883907260ae20f4c73103d20ae63538e0283d31cc44a681e9227207cc350845f07e6004439292a483d31cc404f81db047207a4350845f0a9a44e4255842d1e0505361c3814c85430b143af86fa84fb07dc101827d0bd9088e184856d063d07c61828029019211f4a4541a797da0cdc57d41959fe615a44fa40b1860a07f47c38a4111ea02c4435832c810b021419b8bce813f1a8404f87310bca19da08bc30511ea52741968117283d051601580190431027e350809f03e21cc42f2866d028a1a9c43f837706ea0b947eb870f1546007c2f282b907b604fc05281a7012603347d988d9098e0654392891311fe4f9448d41a7840608cc06d858f07fa477c343835f034e4a3c0a791ee828b027c0f886a7028905866f28246828b007c39885e51c0615a43e3853d09a610a43b1409f8d42027c35387310a9e4a341ec409f8d4e0f9455181db013e4e0434d88d90e4a3fcc48c80111215027e0f883e509a61794398866d05ca080c1b8840b040607dc269866d04662a8c9f0832d27860dd418885f5044605141fd8611054214840b085bf039a027a1b8c20309a61794398866d05ca0dc4205c1530d0e382c1cd437189a619b45228233065a0c442fa8f6106e1088e336820306be05141fd82a1251e1134111410b82a6042c8ef43e58d4e0f920f8c6a703e107e62b187c683e307e40f887ef03e2007c3988e030d42007c39892910792076c22f84a707e64a940d5869b048d0fce00f869b048e4e9c2e686ab27d507c60f886a107e50fde9808157232215621f9c7310a9a0c541ecc4c30bca0f6c15f80391dd107c635081f907ca0b940698aa30e62153418a81db0bca19b411983d91bd20d6c09a80272786464493d83c307be0ebc31586ab1f2e07c41f3c7350e5228221f2c731003e380c2b2823883f31a9c0fc43d984660e649f0930d23710f4e2ec878f1a921c841b441f983f20f4c52282d1003e179434d826e87a71cc42f286a10cd907e600f86a703f10f3697891d28583036416091ce80ff0f3403f856508b50f3e1c48072879b10941ce87a48777158c5f7433b91820cec49f4239847226e2116c02f061e08b49a5429ba6020a6a1d8c0650c05066e092819a873b12248234383837242dc381437f87fe3c8c2498fa886df11ac68943658066481203fc73100fd0d4626a82788673518c83142458e1e51cc1b78244847b08f47124327a8ce261a192c17d0bd90c8e2b88a82809301247e142918a7a161c148431f93660cdc4aa431d8aae418a185c1f3252102e61c380b90e9a1d3c2ca878c86131ee449a43078e020eec83042ff90120cdc3ec42e389aa0b8c46742f58bb2195a179c33513050bc663f856714f10bb641c815f11a617b2173c1d305d90b76497856d12dd0b4e2e58a7285a3208c1fb893a857f226c1e6410986f2414415d91990db208bc08482dc857708cc9f0930d29b50ae629e875c855b1fec4a1419d8a7a0672057c0af000d019626b806485430afc33b4161825e05820c8c191220d0a6e8098572802749c400942918dda37a2026c04d0b0109f61e1801684f33f043ab842284df135405a82f302c909a6358901484c33ebc26a8e05012e1f220e2d36509b60712123c991066626fa11cc3331315084630887f6841f15a470141c99f5e13549d393a90b1608242ac838509220722104d3a727524e641c28780840f37642c58600840331e464f8c99183a494464941f98e62439c2b68e0283e714cc4468333131107a65e7833324f9) (q (ReplayFast.packedGroup 6 0x13c15982308223000400f8111145617349528a2f0d5e0814701801f254a00045158a2f0d5e08cc503872d04061354111835b239609b4353897c84474c34197936129b6156a102c01f029f4fac9484111846617646a48721022203542c6804f0c62156a088c5d904660094197932b071236ac0a783f105810026088800884070dac5c741118002007c50985650d3e380a004c001003e044450985650ace380c00490e683f328bc3178a248367019430183d7026a13ea07fc2330cc60fe425190710d8e1ad417085a30e2203fc0d94111803e4a440008a2f0c8a000450989ad138615944f486a712fa1a64166848d1455040e1888111020507de00d83690e424d2a0fac83710723c64433817c83d7219495041e98d4e29d20f0c7a50fc20f7464341b38cc6520200bc233002d069e1698849108e224c434817c832b065428141a589fe20e443388371e3206945f9817d19b1069627f883f104e20dc42185cb09a214ac39782d30eb213a418c8b7a82fb1ac40be419983ea13fa0caccb7019d05f61c691c882f718b439e800282bf12ac2ba944882a712ac9f641518dbe130c001866d03863c24053c0a719de23dc630410d82a2342205ec4d50d521764391830d282e3d1c1d5408189aa02b2039c38f0e9100466788565194100062f28001002200ac00c82170022006401580010bca007c10d405791b21cc413d8fc1011e46b406480930052076c0ab855f273e01cc2b8835b2316222a008c011002a015c08680bd00ae043400880810a4e0694093c2270b0e4dc426d84190b82379c8ed876f093608bc930410d821a0044040812700ae4264168849f064e076c34c904710f61c940af8ff3204d049e02b801101021cc4090cfd7044e371412582df06ee036c3ab84db0a95043600081098bca085202bc0810022015c29380010bca03e611384d51bd20da412e802f043503d60ed8fd71b8a16741ad837506ee4d5402392df1115026e186836d02f209441cd40578002179410a80810022076c04d904710f620e402b830d06da46b418393610455015e04d8011010200040ed872500ae041416e86991fe625ea02bc1db020a411c43d885309aa01044bf89310ada261434c89910b9a015c13692eb0f39026e008808101ea026c8cc83790ed20e1c17380f90212036a07ac0810022076c4cb810501ea0f9c176887a820b3f5c052c24b05be0d42040c011002a00442ce80a52282076c08280a501021c9440c8ff30d322642082c0a503b604144f78a15208e21ec41c8324820b076c2b1856513f6276c3928ff30d3227d2081c2330659037e34c923a80ff04bc09a807106e61c0c22690c502f60e8203dc27707e1018650a856513d5011e08280db09720be201ec081066a2bfc58340118206004400f806100f60c1400085e5021a00f4392873101be011c989807e81bf26dc00f830501be14cc4d840df92a21c940ed9047259621ec4df883901be1354232410380220184081410d8c863f2409880328207007c19b8309056e000400f80858bca0782030c011060a007c00085e51f0e1d0c06e805100c242d40f5808481bf25448cb89bc810b4d949a5407b8022007c03d830901be007c042830880f701ec0088305003e00042f280fb9f0e1d0c03080e383d64d9203dc011003e01ec184808501bf159c4dc4085866e159c4ad407b802200f40ed801f010a1c949fa8ff326ea1edc34c88da8023037c00880e300f503d614e8fc902760c440a9832d0466048a071c73121ce25342b6856b1c061f1c29e829d1f92048c032813b0bea4e3203dc0e30e62004487380df129a076c2f2856d0ad6380c3e384d501ca0c2c03d84d50e6a21ec020898081c71cc400890e701be25342f2856d0ad6380c3e384d501ca0c2c07140e5a8e60e1c1f184e30d324e9c906833f0ede1b1c112832c81c70ccc4c4872903b61cd444088490e620044873856b0f8e15b4701894d254a03944bf830d0d32091c02b913924a21ed4119805f865a04449a5401180be1f1c00880df0e6215a47018de5048e03d407192a481eb42dc6f2820502060d0c0a684ea81c71cc4392923d2521017e00880f501bd004600880df0e6203ec24387c70e6215a470193130002076c952807b079a21ec02f823f10a600044b58b4d0d32091c136810d01c5017e0be805e81f71cc418580111302076c07d89b710f6468207dc8390e6225340ed80411c521c8426c87b504664d2a020c83902be49642f6401181be00040ed833312d200443e380410e6215a47018de51ce6119c123836b086e09b443a929080831f1c000833312d2076c398804113121ca42b487351c0622043af80fb254a0e1c9d382070d564a8422f40fb866600040ed80e5047e25fa072c69901ca091a008c0df002203d67e4812f0067067414e837300661032008c7310616037c008800103b61cc426a947301ea4a949d481e70b160e140a6868881eb1cc434c824725c60dac072c86301c71a7c22f40118e62380c948833313121ca400840df847207e4052c0010bca1d5204fc22d09aa367c2a683b081032dc45bd407f803e01fc0ed873510f620e4040856b14aa17b2040c01f25961a640d3407f8fa22b2a03dc72517ed011e00f82fe802f198c36140018002005435387310002001c00b801f00521a6c0ed809f1f0e014405f807711b21c946ee80cd011a) (ReplayFast.packedGroup 6 0x2542a3800f003e033c26a8101008200cc4de40418082262c0ca8988808304444fe85030082219a088c6ad0e5e053a019c033134e1a9c75389788203280c4c88a21141e26a41f585cb095606641e1819b1ba9033e2f28a110aca279c35387548027013c00491a7003e004c39d8739233e150c31680c7818e26d44df89b1138a26dc08889bc818f031c0678101023e280411289ec823f1abc39682050b9a27444f9898f238a4fac2b584d1106e278c4a193c106fa269a080ca031442069c4e940cf93aa28144fb8a290222288a063ca2d13b228c44fd8a27019e4712062c71d0e421cca040d3610202020202cc6af0e5a15d415792fb111e12ac41c870520b20f0c0b440138012469c00f85e50026151c8d9817b02da047a009c009234e013c02c8013013326fc4d889b9138a26dc32280c48027135400f809913a627344e589d91306173435785670e5a15d415789372092223c00984370fd2266c0ef855e8133469c1168645233e026406380cf09fe0f0c0b4815d0ace057c50a41699baa13546cf812f006a110c6b5855f1a6e0dbc9b5846c82bb19144a581a71279033e41b81f5108628b40678a08818f289c5108a0d140203162ba84ab0e5a4bea05cc9eb0356279202cc4d5003e28c44c989c1140a284451485670b9a251c00989ab060605743eb8890809f002402780590e7219942cd8169237a1d4431b8e0d0389016600485e5009e1ce404a86650c5a1cec8d381af09ca151c0fc81a5079602e406380c509ca4e9c2c586ab00b21264344869905a106961e581ef10ce4e9c3559015034906be00485e5009e1ce404a8665035e06fc14489f30b964e9c35593eb0d32276a0dfc009009e1ce439d85470cca243c116862d0a4e469c0f381bf0bca02544fe83eb0e761ce43168527040e0f2434c89de840f066434c8038837f179404a84ab0aca159c2f28095037e0f0c0cc83eb0d3227720dfc1670d3224e20b3cdd5026a04bc0df816683cf1a6401941af8012469c4fb8009234e013c1448a110aca079a027c009234e013c804919f1f1e03fc10387e5035e08ac1e58563139908ae31784ff0ac607d44dc420793de27244fb89fb095606a4a24843b113503fe506856313e5013e00491a7003e03fc39c919f0c5a013a0e0c4e9104a20f42f6404f838207e40278207044b26dc4e581f5079613fa103c6b10e5608140a789b0840b07d48a7404f8b9613944ec8997138a28241e584d10e5e13fc2b4849f106e013c1be93c1135d07e62b481e78d32279a0e0c569034b1a644f1416d82da07042b189cd079606920e0c4e50fc906be2b18a1482db158c50640ff8012469c07f873b0e72467c2a1862d139227cc4f689f7136a069c4fd415f834e27f208fc9c913e627bc4f689f702be27ea07fc009233e469c34c809980661adc31980990aca0e4c41c886701fe2ff41348bfa81ff28540fa8a108133013c5ee8be117ca057c5ed404f8c66279c4ee81a713d500ce506856513c5002600f8001001200cc4fc804f023e026451581c10d56007c0008467086e4a441e58df50c66191451280ff145d026604c89f8823f013c000801f006627e400492a502da28ac08f8a250d66119c21b92910c660f2c6fa411f800205b4004803313f2013c08f82330cc64fdc1fc84670d3e113a0b6c001001200cc4fc804f0d2a047e00f92a5000228bc08f8a2b0d5e000400f8a2b145e173423384370cfa215441d91c52521047e00f80999bca083a027c0330012121c000801f009e2894503803313f24a9404c8a2b25220446397863320be386492840998d2a0262027c0990ed6026433180170466039408886c90d96013c186924926964d8434f83bf0519013e99586b92322013a088c69f0c4a4f0c9b083be813300cc0048099090e000400f8a2f03f24a9451289f9140e4a441e582d303de211204cc001145e00cc0048233013228ac000801f13f2281c948854b238a20dc78c81e7254a1cb4707835b01cb4c3c11140998002007c01989f90ad21a647014033801202640ce86950012026438083c3003e3ffc952853d000228bc0198a2503f2172c39586b109fe20dc78c8843239247a48a1848b06b615c41264033813200247e481030065026604c800f0132000400f92a501ca044434a811e829f18cc1d3411f9456289450386b30e5a007c11b85710e8a224442383532521044604c801f254a03940008a07045e000451781af14490396000801f140e1cb418685e5046620ac924822d1a920d6c1c080270e3a176427c8a2b25220f0c0728a2f0d424fea072c6af0e8e191497c4099800200242f281110132289408f814f070e135410380e502d9053e0e4845c823f000411285cb003e13549d384af0d56053a04cc001023e013451585cd274e02643638a2e81330e441198387003e13549d393a9241a1aac9b08205065a380c04c834c809b08cc28086d10d363d1c1bd804c8223000400f8a0700124a940888a25045608bc00f8a2b0d66172c396820309aa08c4350897c846309b433f91cb10aa0d745a983030fad08be000801f14564a9436f8001003e07e45178a250d66281c00485e509aa08bc7019473252219b420284b4845f1acc2e58204845700040d782258d2a28ba0d7c01f254a1ac42e581af029f053c70141af89aa4a946e192910ae20fac0d741118222198c11984d50446)))) (q (q (ReplayFast.packedGroup 6 0x2b6042802f00b600140568739015e18b49b98b0315ee2af45668ac31d4e2c0434c8796815b00149b98b0315ee2af45838adb0c8a0f2c5b6916f0f2e1abc34c8b00810b001404240a7907217a42e48790814325ac1988968813302642b286991365024e4ad89b90662262a03ec935066224c2035c11b1361009e013934700bd009e195832900d6009a02dc015005d015634f884a80371cec39c831105f6006a018c73923320de430b8074802f005c309807c805f0014084401b805e006c01892970f1e151a010c73920660016000800511aa001402d8dd9000a016c8d38055003e467c39d85430126402401080c68127179400c802b0d36086a02dc055234e001400c80c9017e07747a185e5019a024c046802d0996016c1f082b480b73ebc0024055a34e001406680bf005a00a400c801f0bca467c39d84011e7e016c7e0854302760f847d980a101de0152050c5e5003200ac10d405580aa22ca02dc0050196469c066919f00b61b8c8cc90c680b7001401480a10e720de40cb805a814300148cf83ec813b19140a94089a7c251f428d82ba80e30c449c540558492076200bc0a700f900160028001002e01540448071019d01d6986928480e34024038822d234e467c2ce85e501e202b41ba837701860aa425b80a10bc6025406d81d300ea238c238407580ea027408340ada0121ce42ce80e5018609640b980ac81e33f5c6e2879f05ca0b7c4838094819f0004044807b0242033c093937109b6091423782d901c308cc196834d27c1033e0008089024201ec03880cf014202b41ba84b701b6074c44440cf8396163497040ad81421c0c1cd40a18b1211049cf4095872e51bc38140898bca022439d85470e76467c26d82410f46025453d834103d2207491d82d9282e413c21b8322812b09048d3919f04961e7c04a835b06ea036c14b90b7086e0eca04ac87f07360e0c3544089801a1674642801f011242dc1c181b907360dd406d81cd0142056a044c00d24aa321400f8089012a10246698cc519560a7c0a78c2e812b158c5bc8ced177233c466b8303053e4b1a044c233010e0ddc04a869f0111025611980a7012a18aa053c71d27864d8405640959e8e02541fb4089a85e125c24883f6810f08cc9f082bb261e4d842ad4055802e001402a9429010d00ce00f80331f920a74081813a810f1794082801f033a01c413786a70bca041400f819d00e209bc053869f0bca0004082819d00e2135400f826f28e60aa41ff859d0dbe070c001866d1dfe021c33680030b3a1b7c26a9473033a01c4173839f011205cc3df92e88113017426a94730b520e2c9b387031d5a06340e587c30b1a02241528e5f1ad63c34231847f01c2374a053c5e5020a067403884d5003e09bca3982330446021e1ba83770e1e036a038c36d10fe044a02ac0050b3a005c00280551f1e08b439c919f0bca020403886a72476021c15485e300fa0ddc02dc05b065d021e26a879f1b3e05a405683d111b901c67c7822d0e7218b48d3919f003e021c0548070810f135439c862d1f1e469c8cf801f0bca49543cf828b015a1aa40ac82e510fe0e841ad81b1078a0f0c916827d0cd2084441b883f060215c478c87e7101e0d1c078902111ad0156002801700aa179435380ce80ab000406c8a7f24aa00442f28055019e1a840a88087014e48b49f6862d06bd03669338cec819f007c3aa405589aa1534031927b087e1a3c6f4856f1a6e0f142d3936b1b5e125c4eb811504ad005e002859d000a000400b8055013e1a64061d009234e467c2f280bd0f4e202c314817f1c4a0d541ad821f0e42088a05ed0090e723f5c12582df04b2031413c409f8d3201ee09083f480ab01548cf91a70d32078202ac6991909005e00280170d3248b42f2801f0d360414020c21b03c600bc09d8dd4802f00040028017003e01048d387391f1e18b402a80a90d3201c60ea834905e2291c52182ed0d62211443382d30bba1bd202acf8f045a1a6c2f2869900aa495414d80c31c62169c24b816701b201ec1ef4055826a01546ea4041802e1794020809f0d2a1a64008808707de06e403886b10e06130c053866d00063c241dc85e70dcd0106020809f8d3229fa020c0170bca027c34a8040812b124c2d3408799de159464e40418cda000c2a680630986029c7814017803e179411985d91a920c3c02080170a7a3f24113808707a5005e2f286990d3608cc2ec828d002e041405e4041846617646a48721148a467c02080950013002417a83d71b3e052a004c5d907f611140044095a33e29fc0dc80710e06013e125839b06ea06ea020c2330bb235241878721051a007c2a681f709e613d41e9813b0c2201941d7868f0c5634dc36985a6806714f4113812280130f441e040058012001402791a7233e00cc2cd9471032646f2019c009009e00148cf9009234e01043f280ff0daa18bc04a83cb0065010680491a70bca14fc269925b02f60f0c20e88371e322144020809513a6276432889d0812b107441c8867106e3c6404a80cf03ea47a40d485ab1371033e50a8503145902565138a0d144212ac0d54041946228a43288a22806719144f784ab0145004e4fa8563141d0016004804f002600cc8d3800f0e7219949d3858b2752082422e9301039e001494085590e4205aa019c009009e004c8d3873b0a4e1ce431686650bca) (q (ReplayFast.packedGroup 6 0x4cc443401b802e008c00d80090026001c022803f041a3e1c18288f5002a29041ac841b293a0604085828f06ad011600b80230036002418280050bca190c01fc3050e6d005e0118009000a179400b802f9f0e04b4099804b03fa030200bc02f007e0004009801713f100fe004802f060a008c7c38299015500be0048305000a17943218009060a00142f28f8700be04e485a40238036002418285e5005e00fc7c38133004601140fe83a4808b002418280050bca038c10b4023801200fc7c38133025a00140178015060a004c00380010bca1a542878a2f161219bc26e80f3004609fc0f282f7202e34aa01fc005001200bc18285e5007e02c4321403f803600fc0ce802e807f00bc00d8009060a00142f2869b0c863f2409884d3053a143a018c56913f100be2f2800500aa0022011cad3162e0814588401b80260024000801b27ea0ac200dc01300020c5a004c0130002235400486a1005d0026004800500262534000803f145e191c00d8227129200bc2ce8023028e1a6c5158421146e10dc4d1401b80620004009803f145e284c002894d0012004c000801b0b0628ca00dc013000202b45128565062e006c4f4403f80260014000896480130024000801313f200bc00bc5690d4e27a2004c0010026005c004853d145e191c002894d0bca281c10a859d0d3628cc02c8a2a802f004c0028001162a2534572802f0b3a1a6c58b8b130b9a1abc9f580168013004c004854e8063000400982b0804738ac9318267145610840954009800a004c4a680010a9a008c50989d7145e16742b284d30026000418b8a3313d2027492a80ad145600245124023802600140008b050212159400bc6a715e1004e00980cb019202340148019011e00142f28017060a377400a8faf1f0e1ce409e80232012055c39d934b00aa0cac0c386170b72454a011cfaf005200647c3813d002a49d200bc013000a17940a24013800a179400990090e76150c00b83050062015200bc0170d420204009873b0a86008c02d806b07961ce400b86610c5a149c80485a9000a02842f68837107e210441387fd0f8a15ac03e85ad007e0edc042403f90520f2c0228989131e26044bf84d11d060b241ae903509d215f41ca8569007d011619889bd136e26642e5872b038d008e0098739002e1cec2a180730d3e0b4200bc0130e76020400b854300b600bc35385690625005e009873b0bca1ce400286710c5a150c293801700461a6c35382d10f3e07446e28fd706ea0ba4310829504f216240c584cf1f52049424c8045057e0702022c0a313ed008e009873b0bca1ce4002867100ce02043168543201201243cf81d11b8a3f5c1ba82f9008e03dc7d48187031601142aa920702920dfc23680230d510126024856b05a224bc49989470d320b2c2468944809324ec4b882d1130e267c34c804913e90206002801320121cec2a1873901021984316852712ae254c4af83cb0b96445c41b883f1052210c407895909a20fac3978f0f1d0610cc283860b03da03ac0cf80c28103004c39c873b0a86402400285e50ce20204182803180623e1c01c8133023a07f42384031860a1794018408180261cec2a18005005e255c2b486a712a901ce3858fd680ab0c1402a8f8703fa009a02dc987066226d201cc73b0a86045c39c40318096190a00bd009070e00c2009c0130d4200e400b801303fa3e1c0288305000a11a4238833b04fe047486a80270ab21a9c8de85710fc21e941148c868073005c00981fd1f0e014418280050bca04c405380c10131005e00b8013000a024c2ce86a10e7218b434d86a7142a2844507803927d90166396886110723ed200bc0170d42004a00bc0170e75006e26a80970365005e2b28013000a005c00d86a700430c4c4aa401b8aca167435389ea802f158c00280170036255c4c383311019006e0028017067a1cfc01085650a7e006c02d80731312135404b89850e7e1a6402c8990803700142b380cf004215942f284d5012e031c4aa40178aca004c00d80170d4e279a00dc5630aca1a9c4ed4017800a004c010873f002e1ce4316869b0aca179426a86a7012e086409a8dd5078600e405c40178d36019c39c81e90a7e1354040801700361a9c06b9417016a46d2067c07d1259031e6cf821881870aac3d840af8d4219c2056c6470d62494c434823d0ded029e18287391f1e198401340998ce24b24013408592ce4c2c4cb40738662026202dc6470c9a2d741988bd680ab0c1406e934b10d60d9c19580d502ad012e1828f87026604b485a934a802700142f2802f060a004c39d804b00aa151c26d86431f0e04cc0c840558e72198400285e527ea3e3c04289cd13fa24fc5068a150e5e053c2b686b3015e277a025c02f000a012c39d8547060a179407d85e50c85012e02d802f0026012c39c862d000a17949fa8f8f010a01cc02a40858e72198418286b501ba0d9c0da4073860a029c447844b05920214a0080732805021618280a70ff20e541ad830501020caa02ac013005e016c9fa869f24ad012e002808500a9004e02d80050bca021405680131372273450889ef0c9a0b3c1e592bd256e00e40618a150e72012c33840c38d5e02be34c8a0e802702bc3f2868b0c8e0b3c2f284ab256e1bec15f886710723f0c34c8012815f0eec0578563179902be255864712d626d416583cb256d) (ReplayFast.packedGroup 6 0x14001800d0d3a005c804801b02461a8c03d400d800a000c0068017a012089c29e8120801b40240008aad0066019a001c0030d3a000c8d380108007001400193d10036005c2ce81d11fae37143cf83bd058a1c0c1ad81050d46104c3ab809523121c8434b849928721e4c10e805b03860884006401780064f4400b86a307e900762a5834f04e604fc00e401780364f442ce80170d461a5c0b281c30ade0564035856d156e2acc5288a4900ca28fa035cb691756325459b8c9b00cb0c0c40f4003800a000c1138105017a152a001c005000216740019089027e01948cf828080cf15ac65e40658b3a019404f854b04e60072032c0010ffe1f6c2ce80670d320aa420180650ad62aac55786df00ca15ac53391d1154d019636f8c2719720ea47004003800250a45bf8d0119b62ab450f872d0ada323426a80df055251cc5df869907fe0c0c67e82eb0d5e000c043835b0db61d1a001cc4f19ee000c33686df0969016e0e18d0f18ca2e1c6728d0919a62f24686810d231218e426883030b9e21c200ec1c30dbe382200bc697022500366308b4919c6341c5e38d0b07d6005a002c01d001a00141798952800b003400289d6809706f493f804b217a425200ec01d001a273200ec01d0b3a016a00ec0650d3a007402dc00d000a4a4200ec00d13b2016c032806b003a00344ea85650ace1a2c4e8893700e6271a02dc065003a003400280790ac630c42b2805b184101e600d85630aca01e403e8c2300b6305203ec1db0a6215d478d86b10d46307203cc80100b630a2032c00d0002273a00ec00d000a0074622404b81fa49fc1358362803b012c006800516be0014006806500d600742ce929080d70034002801b25210076006800518ca3184598801d00ca315c34b8c5d00d62e7476986c080d7173c39586b1060603f4710885702b2224c9b48744803b007400680050aca158c60f805b185d01960008c4e801b003434e806500d50036032800d14210196032869d00f1013e105804e80f3019400686a30aca279a032c00100ca1a7c037c56513c1019600680011435013e11993f70bea4e3432a40498e5a0122025c69d0039012653893d724a10076002801180022872006c011001a0cd44c58011001a158c11d803d272d00360028a130022194c11d80050956158c00e800d190a2bf459e925505961bec43387c1252a1a641e3401d800a0044375823b0002287402784d50a9a37a4702946104c2405c2618675026d0046008801d12b500f626a804a803b004402482390b3a1bac0088049003a01ac00d8005007a076c50a8a0d2282153c3588f1b0ae20194923403d8dd60044024801d00d6006c27e81db000a285401e8a0d24aa01cc037852703120eb2037c6b10e4a06148fa8f1b007601bc25684a10342245448b8361025101ce01f83830a4e0e6c1ad91f4807b01ac05486a313bd007602480110472167400880490dd601cc00d8005003a14a401e833b142a28348fb88791e3222043af81db0d6206148fa91e900f21bdc25684a1034224945a08923058e04a203cd1f710f23c64440875f1092076c35891f523d201b437b835b0ae2087c1629301065e034c0ab401d8dd601cc02481db000a1534031803f1c0a130c2fc801c80e70044035c001141501967068772809300440028a12807b1ca43938cd48037006c0244011800a00444a68001000a00442b280650ac600f49cb804f89a6012e9169210807b1674000800500221594032853b03b6158c255804b007a2bd4823857511020a84027404b80020014008856500ca14ec25584d500962bcc9168213030a025c577404b800a13540258001000a00442b2879500cb2c343518af0802300442b280051c061a8c0328001058501960028001143a1594030c6a31c05016e2a6803e80b3087c036404d84661b44280874d09260132008c59d0021006e82883790cbe0222008c01b0dd60124002801100b21a8c03040598a76076c2b284ab208e0614440875f0dea1bec35782c5009e15c42ba805909b615644f184471441016663b869919b9013e29d9047110620cc445885f00f1004602786a30021013e3758049009e016435183ee80b312ac31c872b0d62004c08786f50ae20d6c433885309b6413c7088559023210dc7068c67243e05d46ea80592476174c54c405982aa1dbc1e2807f07320e0c06c404f8aca158c255829f00b2004c1f7804f198901662ba8c7b1956013e26a804b87aa49ea024c65f0ba249941198627092a012416f86970dc9012611985d10cbe499431384950d2e50bc1cd403f80ca1fc4a30401b8ac600043aa89f0802f09b474d40138d6242c2002c0050026024c00b8f8f007d005e00980050e72000416d80930e76151c2b380cf09aa150400d87231f2a17d2009c00127a2004c7c7801680274f4400080050012286c505919f002600049e88a0b0aca1a644f04045812600fe2b1802380b6255a00dc5ef0359005e505856313e1004e0098903139d004e4e789ff142e065450c40098002469c69282da800b00148d38d250429001639c80050bee0852002d3d10e72097c1cd837506ee002412580db0eaa0014806400980024f4438d873904aa4f4439d853f045a031410d93fb2445001602790b70d5100062f28001000a004c004802b0032085c49086a71239002600483050046005c00d8f87025a))) (q (ReplayFast.packedGroup 6 0x84a002c003011e00149b8800300520064007800b00024f44001869d0d2e033406586e91f5e4a342a79273019202fc046808f03ae3ecc0b884811c11002e00180010d2e0334065919906f2493437140058006376c0058004801f3ebc0a0400b800600a41bc8286800b000c06580bf019a032483e832b06b6000434b869d27a200147e08faf00ae0072002c06311aa236446891f5119500060018001118d000e009800b000600142e88176800b002c001830500264aa400f8001000a003c804801104fe213a008c0030016004402880528027000c00d800b003e50240ff801302ed006e00d8003003e00040088015001e1cec01086a10016000c182832d0a1a01c400f874304c5008600d80110d4202cc001401b800a000c00f8001205e003a005c003060a002c00d80e7253d006e0058003003e00bc0008003003e0014007800b0022006c01c81172589006e0058003060a017c11a82990ec1002e0058003060a007c7c381ff004d00467c380028017002c001400f80d22872005c01f00a9001600a8003800a000c000800b0e72003a005c01b000a000c000800b001f1a94008400b8016000c00094290cba27c4353800e8037006c3528002803700140018001002202bc39c401781a21d32009c71d0baa17d43dd803480231e5450e400d857a0f3a002c0030d4a002c000800d05ae50a44f88005001f15a44f0400d8016000c00282e51fae0004410400b80061a94000800500de282a002c6a70007000c39880050002002c00682c3001e3ffc00887c6801f0014001800d00020b0c011800b0e62253434e845f070e4a440098e03001e15a43e38017036e08cc32f92650ba2013431380251e8e0cbc1538d6a802f1aec01d40138006006c006c59d0017000c000800b05861a74001800b08be002c0018731129a0004161802100261ed40068e03254a1ac439281db000a4a44253803b1ede14e42b880370f8d0036001873100164a940ed8017208e21e478c88810ebe212443d8853000a0084006894d047605f48fa91e90342012c0b040218006002c00082c30d3a000c00587310042380c95281db0046411c440875f08be44e400082c30e6225340ed8269202a096c3da402383e644e2010c0030016006e00086a30585005e001800105861cc44a68527007e1f1c29c9290801b25ac19989688017000c002800b001a089c29380f4801b002c006803d05a10036000800300161a8c3ca400b800a00349c1800b0d3a0082006c00500061cc4006800b000a008410581fb08d2005c233801b08de14d493080bb0dc1005e001800b0136005c01081db0e62006c13980ed10f62204429875f0d2e008c3144017800a000c005802103b60a4404d801b04ea1a5c0a1852701da21ec440885310921d7c01182010ada2a5c00b882c80470b74156848f01fa11544ce402180021f6c9168040801700140018731001a1a8c0054017944627549288a28801b3f5c0528120801700140058de526e248ec3b780e108dd002e00081630002000c4ff8a1f000a076c26a80f90d3251cc2939047139e2204424800b010e0d6c1ba83771116036c2b8909680171c9450c9251142d000e002800b002e000c4a68289004600342b480208017005c0018005001640244a6400b802e002c001894d010a1ce4692862d0cba0cf42d880310066010c25386a30041010e358872b1eda1bd41ad886901ca211c02c403392b2262419889b68063257c4de8331131d005e0018005006207447eb8dc50f3e0dd402385c30b0e000c0028031002e089c01e854a8063005c20a80030079005e127800a801b1a8c005c2150007003400580030027197c02740038016001400693d10006004c7ff80168027003434e8005001a4f44001800b145e289494892a50e5600cc70184a7002615c401880378a7a1c0426988770a3900ce01989f90ad6439c233883108861952019c53d0085002e001800d27a2002c00bc9f900231a8c107400b801a1a740029429001a000c0088b5f16362e145a982cd001608cc32f92650ba21a8c05b92410d561a5c5b492151322129c10186f91be20a12008c003000a50a4006800b0466197c2e887f3016e4904105929f0d2e183490a8301024a080c18d897d14561f4c13687e7068a0d6c111400b800a003400580110d2e0722008c005001a1a8c171400b800a50a40018a0725224a94517897d144a4624358863900164a840f5886906b60d74423820300da0c3410f81788017000c0029429144a00349488a2f0c724a943588a072312004400b8be3094e09a4009810f10d21354074857106b6211c980806d02ae002a00bc16f0c7250a427285a908a20f54105860d025e19541d18699181a494402488450af6214c21c903c8023439c2b68060801b00140069009002100360008003002e003450e8001000a469c39d8739233e286c4ff822d13e218b426880370696287c00785690b164e9c9d486ab06b600cc5a88b1900b62d9a019d3a906b64e9c355858b000200cc4bb89e100b7022c0a684bc80672ffc5ef872f07d600ca01bc4d10002286c3968569006e2d4458c8b7d0d6207ac1ad835d21f62d3a01bc72d000200dc4bb8a170d6207ac1ad835d21f6269201bc72d17a62ffc5ef83eb0d6200cc186803680672e3418188710b9e1a646004017801a00040b1400d80020014a148a1c8007) (q (ReplayFast.packedGroup 3 0x20c016802900320244015808f0dc6002c83a807700620bf419e800f2012024c0ee84cb0b6243b425580110d5a2332008cef91d0a3aa46b98e3d1d92373472c805d07d20a8c121818f05063f7a007c005000609ec004800b006202fc00c80cd0192032c83a80010d2e1b8c046802d0052023c83e8407006601d406281a3243a0e2439d874d1f5e16c40a0804507d616e46ce81831131002e001800127a209ea002c003000200148cd800f002a002a007c00300021a5c06680cb017e08cc32f9265001e4ba417782410dc9003e119865f290a23aa002c0150009002e44f88d5066a229a002c003000a000435280190056) (ReplayFast.packedGroup 2 0x1800901920004002800b001e001c18281f1253e377400685190d2e0334065869d0dca17dc8c1400f8016466c000400b860a007c00180010d2e033406580c9017e00a483a832908fa001c39d81b51a4a0cb4288801680130014001800104f6466c002800304f600240008697019a032c06480bf011a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37866 : (runProg 6 (evenMask 217) (s37866,get4 s37866 0) p37866).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h46 h64 h76 h82 h91 h94 h100 h109 h122 h123 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have u118 := (R (R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126) u128 128)
  have good : Claims4 f s37866 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u82 Z901 82),(R (R Z4871 u12 12) u76 76),(R u82 Z901 82),(R u82 Z901 82)⟩,⟨(R Z1814 u100 100),Z5639,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2620,Z7157,Z2620,Z2620⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3862,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1076,Z5011,Z1076,Z1076⟩,⟨(R u7 Z1996 7),Z5734,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7622,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4476 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1235,Z5174,Z1235,Z1235⟩,⟨Z2198,Z5860,Z2198,Z2198⟩,⟨(R u118 Z2908 118),Z7838,(R u118 Z2908 118),(R u118 Z2908 118)⟩⟩,⟨⟨Z689,(R (R Z4786 u12 12) u76 76),Z689,Z689⟩,⟨(R u91 Z1591 91),Z5409,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2425 u45 45),Z6888,(R Z2425 u45 45),(R Z2425 u45 45)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3694,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z924,(R (R Z4894 u12 12) u76 76),Z924,Z924⟩,⟨Z1831,(R Z5662 u100 100),Z1831,Z1831⟩,⟨Z2658,Z7295,Z2658,Z2658⟩⟩,⟨⟨Z288,(R (R Z3982 u12 12) u76 76),Z288,Z288⟩,⟨(R u7 Z1139 7),Z5039,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2036,Z5752,Z2036,Z2036⟩,⟨(R u126 (R u118 Z2813 118) 126),Z7675,(R u126 (R u118 Z2813 118) 126),(R u126 (R u118 Z2813 118) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4584,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1378 91),Z5229,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2239 u123 123),Z6758,(R Z2239 u123 123),(R Z2239 u123 123)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z725 7),(R (R Z4817 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5533,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u109 Z2443 109),Z6928,(R u109 Z2443 109),(R u109 Z2443 109)⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3783,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z977,(R Z4940 u100 100),Z977,Z977⟩,⟨(R u109 Z1899 109),(R Z5689 u100 100),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2676,Z7417,Z2676,Z2676⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4022 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),Z5102,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2076,Z5779,Z2076,Z2076⟩,⟨Z2851,Z7721,Z2851,Z2851⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4745 u12 12) u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1461,Z5278,Z1461,Z1461⟩,⟨Z2274,Z6827,Z2274,Z2274⟩,Z3228⟩,⟨⟨Z782,(R (R Z4835 u12 12) u76 76),Z782,Z782⟩,⟨Z1706,Z5576,Z1706,Z1706⟩,⟨(R (R Z2503 u110 110) u128 128),Z7021,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3528⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3824,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u82 Z1012 82),(R Z4992 u100 100),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u118 Z1953 118),(R Z5705 u100 100),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2697,Z7572,Z2697,Z2697⟩⟩,⟨⟨(R u7 Z336 7),Z4116,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1215,(R Z5134 u100 100),Z1215,Z1215⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5810,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z2873,Z7799,Z2873,Z2873⟩⟩,⟨⟨(R Z625 u45 45),(R (R Z4764 u12 12) u76 76),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1568,(R Z5362 u100 100),Z1568,Z1568⟩,⟨(R (R u109 Z2347 109) u125 125),Z6866,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3351⟩,⟨⟨Z811,(R (R Z4853 u12 12) u76 76),Z811,Z811⟩,⟨(R Z1762 u100 100),Z5605,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2551 121),Z7070,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3583⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3647,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u82 Z905 82),(R (R Z4875 u12 12) u76 76),(R u82 Z905 82),(R u82 Z905 82)⟩,⟨Z1819,Z5644,Z1819,Z1819⟩,⟨Z2635,Z7169,Z2635,Z2635⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3875,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1102 u18 18) u30 30) u54 54),Z5017,(R (R (R Z1102 u18 18) u30 30) u54 54),(R (R (R Z1102 u18 18) u30 30) u54 54)⟩,⟨(R u71 Z2012 71),Z5738,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u118 Z2755 118),Z7628,(R u118 Z2755 118),(R u118 Z2755 118)⟩⟩,⟨⟨Z387,(R Z4496 u100 100),Z387,Z387⟩,⟨(R u121 Z1270 121),Z5178,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2216,Z5868,Z2216,Z2216⟩,⟨(R u118 Z2916 118),Z7848,(R u118 Z2916 118),(R u118 Z2916 118)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z4790 u12 12) u76 76),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1603,(R Z5509 u100 100),Z1603,Z1603⟩,⟨(R u109 Z2429 109),Z6893,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3716,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z942 u27 27),(R (R Z4898 u12 12) u76 76),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1835,(R Z5667 u100 100),Z1835,Z1835⟩,⟨(R Z2664 u123 123),Z7326,(R Z2664 u123 123),(R Z2664 u123 123)⟩⟩,⟨⟨Z298,(R (R Z3996 u12 12) u76 76),Z298,Z298⟩,⟨(R u7 Z1146 7),Z5043,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2044,Z5757,Z2044,Z2044⟩,⟨(R u118 Z2821 118),Z7681,(R u118 Z2821 118),(R u118 Z2821 118)⟩⟩,⟨⟨(R Z461 u12 12),Z4696,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R (R u91 Z1389 91) u92 92) u123 123),Z5245,(R (R (R u91 Z1389 91) u92 92) u123 123),(R (R (R u91 Z1389 91) u92 92) u123 123)⟩,⟨Z2243,Z6806,Z2243,Z2243⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z740 71),(R (R Z4822 u12 12) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1672 1),Z5538,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2454,Z6942,Z2454,Z2454⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3789,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u28 Z987 28),Z4950,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u109 Z1908 109),(R Z5693 u100 100),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2680,Z7462,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4030 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1193,(R Z5115 u100 100),Z1193,Z1193⟩,⟨Z2080,Z5783,Z2080,Z2080⟩,⟨Z2857,Z7726,Z2857,Z2857⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4749 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5310,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2291 u76 76),Z6834,(R Z2291 u76 76),(R Z2291 u76 76)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z788,(R (R (R Z4839 u12 12) u76 76) u100 100),Z788,Z788⟩,⟨Z1724,Z5586,Z1724,Z1724⟩,⟨Z2507,Z7025,Z2507,Z2507⟩,Z3546⟩⟩,⟨⟨⟨Z160,Z3828,Z160,Z160⟩,⟨Z1025,(R Z4997 u100 100),Z1025,Z1025⟩,⟨(R u118 Z1966 118),Z5711,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2707,Z7586,Z2707,Z2707⟩⟩,⟨⟨(R u7 Z340 7),Z4152,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1222,Z5138,Z1222,Z1222⟩,⟨(R Z2160 u58 58),Z5845,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z2877,Z7808,Z2877,Z2877⟩⟩,⟨⟨(R u109 Z641 109),(R (R Z4768 u12 12) u76 76),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R Z1578 u27 27),Z5371,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6872,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3357⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R (R Z4857 u12 12) u76 76),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1771,Z5610,Z1771,Z1771⟩,⟨(R (R (R Z2582 u18 18) u54 54) u58 58),Z7101,(R (R (R Z2582 u18 18) u54 54) u58 58),(R (R (R Z2582 u18 18) u54 54) u58 58)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3661,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u82 Z910 82),(R (R Z4886 u12 12) u76 76),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1823,Z5652,Z1823,Z1823⟩,⟨Z2642,Z7232,Z2642,Z2642⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3883,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u82 Z1114 82),Z5022,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u71 Z2019 71),Z5743,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2764,Z7661,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z415 65),(R Z4512 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5185,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2222,Z6713,Z2222,Z2222⟩,(R Z2929 u128 128)⟩,⟨⟨(R u7 Z710 7),(R (R Z4795 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1614,(R Z5521 u100 100),Z1614,Z1614⟩,⟨Z2433,Z6897,Z2433,Z2433⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3757,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z950,(R (R Z4902 u12 12) u76 76),Z950,Z950⟩,⟨Z1839,(R Z5671 u100 100),Z1839,Z1839⟩,⟨Z2668,Z7371,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4002 u12 12) u76 76) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1161 71),Z5047,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2053,Z5770,Z2053,Z2053⟩,⟨Z2830,Z7706,Z2830,Z2830⟩⟩,⟨⟨Z476,(R (R Z4735 u12 12) u76 76),Z476,Z476⟩,⟨(R u28 Z1405 28),(R Z5256 u100 100),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2248,Z6812,Z2248,Z2248⟩,Z3071⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4826 u12 12) u76 76) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1692 65),Z5552,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2463,Z6980,Z2463,Z2463⟩,Z3505⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3801,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z997 82),Z4977,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1924,(R Z5697 u100 100),Z1924,Z1924⟩,⟨Z2684,Z7475,Z2684,Z2684⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4040 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1203,Z5122,Z1203,Z1203⟩,⟨(R u57 Z2086 57),Z5787,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2862,Z7770,Z2862,Z2862⟩⟩,⟨⟨(R u91 Z531 91),(R (R Z4755 u12 12) u76 76),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5346,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u109 Z2332 109),Z6857,(R u109 Z2332 109),(R u109 Z2332 109)⟩,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z800,(R (R (R Z4844 u12 12) u76 76) u100 100),Z800,Z800⟩,⟨Z1743,(R Z5591 u100 100),Z1743,Z1743⟩,⟨(R u121 Z2535 121),Z7032,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3551⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3835,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1047,Z5002,Z1047,Z1047⟩,⟨(R u7 Z1981 7),Z5715,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2715 u100 100),Z7607,(R Z2715 u100 100),(R Z2715 u100 100)⟩⟩,⟨⟨(R u7 Z344 7),Z4176,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1227,Z5146,Z1227,Z1227⟩,⟨Z2177,Z5852,Z2177,Z2177⟩,⟨Z2888,Z7818,Z2888,Z2888⟩⟩,⟨⟨Z653,(R (R Z4774 u12 12) u76 76),Z653,Z653⟩,⟨Z1582,Z5381,Z1582,Z1582⟩,⟨Z2401,Z6876,Z2401,Z2401⟩,Z3375⟩,⟨⟨(R u65 Z853 65),(R (R Z4862 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1788,Z5615,Z1788,Z1788⟩,⟨(R u82 Z2590 82),Z7122,(R u82 Z2590 82),(R u82 Z2590 82)⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3670,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u82 Z914 82),(R (R Z4890 u12 12) u76 76),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1827,(R Z5657 u100 100),Z1827,Z1827⟩,⟨Z2649,Z7278,Z2649,Z2649⟩⟩,⟨⟨Z268,(R (R Z3976 u12 12) u76 76),Z268,Z268⟩,⟨Z1129,Z5027,Z1129,Z1129⟩,⟨Z2030,Z5747,Z2030,Z2030⟩,⟨(R u126 (R u118 Z2806 118) 126),Z7668,(R u126 (R u118 Z2806 118) 126),(R u126 (R u118 Z2806 118) 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4540,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1291 28),Z5202,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2230,Z6742,Z2230,Z2230⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z719 7),(R (R Z4813 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1653 u92 92) u94 94),(R Z5527 u100 100),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R u109 Z2438 109),Z6911,(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3776,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z966,Z4910,Z966,Z966⟩,⟨(R Z1893 u45 45),(R Z5678 u100 100),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2672,Z7385,Z2672,Z2672⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4010 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1169 71),Z5055,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2064,Z5774,Z2064,Z2064⟩,⟨Z2847,Z7713,Z2847,Z2847⟩⟩,⟨⟨Z486,(R (R Z4740 u12 12) u76 76),Z486,Z486⟩,⟨(R u28 (R (R Z1415 u12 12) u27 27) 28),Z5267,(R u28 (R (R Z1415 u12 12) u27 27) 28),(R u28 (R (R Z1415 u12 12) u27 27) 28)⟩,⟨Z2256,Z6817,Z2256,Z2256⟩,(R (R (R (R Z3119 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z773,(R (R Z4831 u12 12) u76 76),Z773,Z773⟩,⟨(R u65 Z1700 65),Z5570,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2487,Z7011,Z2487,Z2487⟩,Z3521⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3818,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1003,Z4981,Z1003,Z1003⟩,⟨Z1931,(R Z5701 u100 100),Z1931,Z1931⟩,⟨Z2691,Z7482,Z2691,Z2691⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4048 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1208,(R Z5129 u100 100),Z1208,Z1208⟩,⟨(R u121 Z2119 121),Z5801,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2866,Z7784,Z2866,Z2866⟩⟩,⟨⟨Z599,(R (R Z4759 u12 12) u76 76),Z599,Z599⟩,⟨(R Z1499 u125 125),(R Z5356 u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),Z6862,(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,Z3319⟩,⟨⟨(R Z807 u76 76),(R (R (R Z4848 u12 12) u76 76) u100 100),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1758,Z5598,Z1758,Z1758⟩,⟨(R u121 Z2544 121),Z7056,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3568⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3858,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1072,Z5007,Z1072,Z1072⟩,⟨(R u7 Z1990 7),Z5722,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2719,Z7618,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z364 71),Z4372,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1231,Z5151,Z1231,Z1231⟩,⟨(R (R Z2187 u110 110) u122 122),Z5856,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7826,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z663,(R (R Z4779 u12 12) u76 76),Z663,Z663⟩,⟨(R u91 Z1586 91),Z5401,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2411,Z6883,Z2411,Z2411⟩,Z3385⟩,⟨⟨(R u82 Z892 82),(R (R Z4866 u12 12) u76 76),(R u82 Z892 82),(R u82 Z892 82)⟩,⟨Z1803,Z5634,Z1803,Z1803⟩,⟨(R u82 Z2602 82),Z7146,(R u82 Z2602 82),(R u82 Z2602 82)⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u82 Z902 82),(R (R Z4872 u12 12) u76 76),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R Z1815 u100 100),Z5640,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2623,Z7158,Z2623,Z2623⟩⟩,⟨⟨Z194,Z3863,Z194,Z194⟩,⟨Z1079,Z5014,Z1079,Z1079⟩,⟨(R u7 Z1997 7),Z5735,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u118 Z2748 118),Z7624,(R u118 Z2748 118),(R u118 Z2748 118)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4488 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1242 57),Z5175,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2207,Z5861,Z2207,Z2207⟩,⟨Z2910,Z7844,Z2910,Z2910⟩⟩,⟨⟨(R Z699 u94 94),(R (R (R Z4787 u12 12) u76 76) u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u91 Z1592 91),Z5411,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2426,Z6889,Z2426,Z2426⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3696,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z938 u27 27),(R (R Z4895 u12 12) u76 76),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1832,(R Z5663 u100 100),Z1832,Z1832⟩,⟨(R Z2660 u123 123),Z7300,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z294,(R (R Z3984 u12 12) u76 76),Z294,Z294⟩,⟨(R u7 Z1141 7),Z5040,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2038,Z5754,Z2038,Z2038⟩,⟨(R u126 (R u118 Z2815 118) 126),Z7676,(R u126 (R u118 Z2815 118) 126),(R u126 (R u118 Z2815 118) 126)⟩⟩,⟨⟨Z436,Z4593,Z436,Z436⟩,⟨(R u91 Z1379 91),Z5233,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2240 u123 123),Z6761,(R Z2240 u123 123),(R Z2240 u123 123)⟩,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u71 Z733 71),(R (R Z4819 u12 12) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1659,Z5535,Z1659,Z1659⟩,⟨Z2444,Z6934,Z2444,Z2444⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3784,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 Z978 28),Z4941,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u109 Z1902 109),(R Z5690 u100 100),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2677,Z7428,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4024 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1177,Z5108,Z1177,Z1177⟩,⟨(R Z2077 u100 100),Z5780,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2852,Z7722,Z2852,Z2852⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4746 u12 12) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1464,Z5301,Z1464,Z1464⟩,⟨Z2280,Z6828,Z2280,Z2280⟩,Z3231⟩,⟨⟨(R Z783 u12 12),(R (R Z4836 u12 12) u76 76),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1712,Z5579,Z1712,Z1712⟩,⟨(R (R Z2504 u110 110) u128 128),Z7022,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3530⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3825,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1015,(R Z4993 u100 100),Z1015,Z1015⟩,⟨Z1954,(R Z5706 u100 100),Z1954,Z1954⟩,⟨Z2699,Z7576,Z2699,Z2699⟩⟩,⟨⟨(R u7 Z337 7),Z4120,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1217,(R Z5135 u100 100),Z1217,Z1217⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5814,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z2874,Z7801,Z2874,Z2874⟩⟩,⟨⟨(R u109 Z629 109),(R (R Z4765 u12 12) u76 76),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R Z1574 u27 27),Z5363,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6867,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3352⟩,⟨⟨(R u1 Z823 1),(R (R Z4854 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1763,Z5606,Z1763,Z1763⟩,⟨Z2556,Z7075,Z2556,Z2556⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3649,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u82 Z906 82),(R (R Z4883 u12 12) u76 76),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1820,Z5645,Z1820,Z1820⟩,⟨Z2637,Z7182,Z2637,Z2637⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3880,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u82 Z1103 82),Z5018,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u71 Z2013 71),Z5739,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2757,Z7632,Z2757,Z2757⟩⟩,⟨⟨(R u1 Z389 1),(R Z4500 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),Z5180,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2217,Z5869,Z2217,Z2217⟩,⟨(R u118 Z2917 118),Z7851,(R u118 Z2917 118),(R u118 Z2917 118)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z4792 u12 12) u76 76),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1606,Z5511,Z1606,Z1606⟩,⟨(R u109 Z2430 109),Z6894,(R u109 Z2430 109),(R u109 Z2430 109)⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3742,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z943 u27 27),(R (R Z4899 u12 12) u76 76),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1836,(R Z5668 u100 100),Z1836,Z1836⟩,⟨(R Z2665 u123 123),Z7337,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z3998 u12 12) u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1148 7),Z5044,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2047,Z5759,Z2047,Z2047⟩,⟨Z2825,Z7683,Z2825,Z2825⟩⟩,⟨⟨(R Z462 u12 12),Z4712,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R (R u91 Z1390 91) u92 92) u123 123),(R Z5248 u100 100),(R (R (R u91 Z1390 91) u92 92) u123 123),(R (R (R u91 Z1390 91) u92 92) u123 123)⟩,⟨Z2244,Z6807,Z2244,Z2244⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z742 71),(R (R Z4823 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1674 1),Z5540,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u46 Z2456 46),Z6965,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3795,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z988 28),Z4966,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u109 Z1911 109),(R Z5694 u100 100),(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2681,Z7468,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4032 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1195,Z5117,Z1195,Z1195⟩,⟨(R Z2081 u100 100),Z5784,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2858,Z7728,Z2858,Z2858⟩⟩,⟨⟨(R (R Z517 u12 12) u27 27),(R (R Z4750 u12 12) u76 76),(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨Z1484,Z5312,Z1484,Z1484⟩,⟨(R (R Z2292 u76 76) u100 100),Z6837,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3257⟩,⟨⟨Z794,(R (R (R Z4840 u12 12) u76 76) u100 100),Z794,Z794⟩,⟨Z1726,(R Z5587 u100 100),Z1726,Z1726⟩,⟨(R u57 Z2509 57),Z7026,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3547⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3829,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1027,(R Z4998 u100 100),Z1027,Z1027⟩,⟨(R u118 Z1969 118),Z5712,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2710,Z7599,Z2710,Z2710⟩⟩,⟨⟨(R u7 Z341 7),Z4154,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1223,Z5141,Z1223,Z1223⟩,⟨Z2164,Z5846,Z2164,Z2164⟩,⟨Z2878,Z7810,Z2878,Z2878⟩⟩,⟨⟨(R u109 Z644 109),(R (R Z4771 u12 12) u76 76),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R Z1579 u27 27),Z5372,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6873,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3359⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R Z4858 u12 12) u76 76),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1773,Z5612,Z1773,Z1773⟩,⟨(R (R (R Z2585 u18 18) u54 54) u58 58),Z7105,(R (R (R Z2585 u18 18) u54 54) u58 58),(R (R (R Z2585 u18 18) u54 54) u58 58)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3663,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u82 Z911 82),(R (R Z4887 u12 12) u76 76),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1824,(R Z5653 u100 100),Z1824,Z1824⟩,⟨Z2643,Z7242,Z2643,Z2643⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3884,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u118 (R u82 Z1115 82) 118),Z5023,(R u118 (R u82 Z1115 82) 118),(R u118 (R u82 Z1115 82) 118)⟩,⟨(R u71 Z2021 71),Z5744,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2771 u125 125),Z7662,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z418 65),Z4516,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1279 121),Z5188,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2224,Z6725,Z2224,Z2224⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z713 7),(R (R Z4796 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u28 Z1623 28),(R Z5522 u100 100),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2434,Z6898,Z2434,Z2434⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3762,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z952 91),(R (R Z4903 u12 12) u76 76),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1842,(R Z5673 u100 100),Z1842,Z1842⟩,⟨Z2669,Z7377,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4004 u12 12) u76 76) u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1163 71),Z5049,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2054,Z5771,Z2054,Z2054⟩,⟨Z2836,Z7707,Z2836,Z2836⟩⟩,⟨⟨Z483,(R (R Z4737 u12 12) u76 76),Z483,Z483⟩,⟨(R u28 Z1407 28),Z5262,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2250,Z6813,Z2250,Z2250⟩,(R u28 Z3091 28)⟩,⟨⟨(R u71 Z749 71),(R (R Z4827 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1694 65),Z5554,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2472,Z6986,Z2472,Z2472⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3803,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u82 Z999 82),Z4978,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1925,(R Z5698 u100 100),Z1925,Z1925⟩,⟨Z2685,Z7476,Z2685,Z2685⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4042 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1204,Z5125,Z1204,Z1204⟩,⟨(R u121 Z2112 121),Z5788,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2863,Z7776,Z2863,Z2863⟩⟩,⟨⟨(R u91 Z535 91),(R (R (R Z4756 u12 12) u76 76) u100 100),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5350,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u109 Z2334 109),Z6858,(R u109 Z2334 109),(R u109 Z2334 109)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z804,(R (R (R Z4845 u12 12) u76 76) u100 100),Z804,Z804⟩,⟨Z1746,(R Z5592 u100 100),Z1746,Z1746⟩,⟨(R u121 Z2538 121),Z7036,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3563⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3839,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1049,Z5003,Z1049,Z1049⟩,⟨(R u7 Z1984 7),Z5716,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2716 u100 100),Z7612,(R Z2716 u100 100),(R Z2716 u100 100)⟩⟩,⟨⟨(R u71 Z361 71),Z4177,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1228,Z5147,Z1228,Z1228⟩,⟨(R (R Z2183 u110 110) u122 122),Z5853,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z2897,Z7823,Z2897,Z2897⟩⟩,⟨⟨Z654,(R (R Z4775 u12 12) u76 76),Z654,Z654⟩,⟨Z1583,Z5385,Z1583,Z1583⟩,⟨Z2406,Z6877,Z2406,Z2406⟩,Z3378⟩,⟨⟨(R u65 Z854 65),(R (R Z4863 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1789,Z5618,Z1789,Z1789⟩,⟨(R u118 (R u82 Z2593 82) 118),Z7126,(R u118 (R u82 Z2593 82) 118),(R u118 (R u82 Z2593 82) 118)⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3689,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u82 Z915 82),(R (R Z4891 u12 12) u76 76),(R u82 Z915 82),(R u82 Z915 82)⟩,⟨Z1828,(R Z5658 u100 100),Z1828,Z1828⟩,⟨Z2651,Z7287,Z2651,Z2651⟩⟩,⟨⟨Z269,(R (R Z3978 u12 12) u76 76),Z269,Z269⟩,⟨(R u7 Z1132 7),Z5036,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2031,Z5748,Z2031,Z2031⟩,⟨(R u126 (R u118 Z2807 118) 126),Z7672,(R u126 (R u118 Z2807 118) 126),(R u126 (R u118 Z2807 118) 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4544,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1313 u18 18) u30 30) u58 58),Z5206,(R (R (R Z1313 u18 18) u30 30) u58 58),(R (R (R Z1313 u18 18) u30 30) u58 58)⟩,⟨Z2233,Z6743,Z2233,Z2233⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4814 u12 12) u76 76) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5529 u100 100),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u109 Z2439 109),Z6920,(R u109 Z2439 109),(R u109 Z2439 109)⟩,Z3447⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3778,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z970,Z4911,Z970,Z970⟩,⟨Z1894,(R Z5679 u100 100),Z1894,Z1894⟩,⟨Z2673,Z7386,Z2673,Z2673⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4012 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1171 71),Z5056,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2070,Z5775,Z2070,Z2070⟩,⟨Z2848,Z7718,Z2848,Z2848⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4741 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u28 (R Z1416 u27 27) 28),Z5272,(R u28 (R Z1416 u27 27) 28),(R u28 (R Z1416 u27 27) 28)⟩,⟨Z2259,Z6821,Z2259,Z2259⟩,(R (R (R (R Z3120 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z774,(R (R Z4832 u12 12) u76 76),Z774,Z774⟩,⟨(R u65 Z1701 65),Z5571,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2489,Z7015,Z2489,Z2489⟩,Z3522⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3821,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1006,Z4984,Z1006,Z1006⟩,⟨(R u46 Z1933 46),(R Z5702 u100 100),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2692,Z7483,Z2692,Z2692⟩⟩,⟨⟨(R u71 Z333 71),(R Z4076 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1209,(R Z5131 u100 100),Z1209,Z1209⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5805,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z2868,Z7786,Z2868,Z2868⟩⟩,⟨⟨Z620,(R (R Z4761 u12 12) u76 76),Z620,Z620⟩,⟨Z1553,(R Z5358 u100 100),Z1553,Z1553⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),Z6863,(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,Z3322⟩,⟨⟨Z808,(R (R Z4849 u12 12) u76 76),Z808,Z808⟩,⟨(R Z1759 u100 100),Z5599,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2547 121),Z7061,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3570⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3859,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1073,Z5008,Z1073,Z1073⟩,⟨(R u7 Z1992 7),Z5723,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2735,Z7619,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z365 71),(R Z4376 u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1232,Z5153,Z1232,Z1232⟩,⟨(R (R Z2188 u110 110) u122 122),Z5857,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7827,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z679,(R (R Z4780 u12 12) u76 76),Z679,Z679⟩,⟨Z1588,Z5402,Z1588,Z1588⟩,⟨Z2418,Z6884,Z2418,Z2418⟩,Z3386⟩,⟨⟨(R u82 Z894 82),(R (R Z4867 u12 12) u76 76),(R u82 Z894 82),(R u82 Z894 82)⟩,⟨Z1805,Z5635,Z1805,Z1805⟩,⟨(R u118 (R u82 Z2605 82) 118),Z7147,(R u118 (R u82 Z2605 82) 118),(R u118 (R u82 Z2605 82) 118)⟩,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u82 Z903 82),(R (R Z4873 u12 12) u76 76),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R Z1816 u100 100),Z5641,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2632,Z7167,Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3866,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1098 u18 18) u30 30) u54 54),Z5015,(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R (R Z1098 u18 18) u30 30) u54 54)⟩,⟨(R u71 Z2007 71),Z5736,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u118 Z2749 118),Z7626,(R u118 Z2749 118),(R u118 Z2749 118)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4492 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5176,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2210,Z5864,Z2210,Z2210⟩,⟨Z2911,Z7845,Z2911,Z2911⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z4788 u12 12) u76 76),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u91 Z1597 91),Z5415,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2427 u45 45),Z6890,(R Z2427 u45 45),(R Z2427 u45 45)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3712,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z940,(R (R Z4896 u12 12) u76 76),Z940,Z940⟩,⟨Z1833,(R Z5665 u100 100),Z1833,Z1833⟩,⟨(R Z2661 u123 123),Z7301,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z295,(R (R Z3986 u12 12) u76 76),Z295,Z295⟩,⟨(R u7 Z1143 7),Z5041,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2041,Z5755,Z2041,Z2041⟩,⟨(R u126 (R u118 Z2816 118) 126),Z7677,(R u126 (R u118 Z2816 118) 126),(R u126 (R u118 Z2816 118) 126)⟩⟩,⟨⟨Z440,Z4595,Z440,Z440⟩,⟨(R u91 Z1381 91),Z5237,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2241 u123 123),Z6773,(R Z2241 u123 123),(R Z2241 u123 123)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z736 71),(R (R Z4820 u12 12) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1663 1),Z5536,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2446,Z6939,Z2446,Z2446⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3786,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 Z979 28),Z4942,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1903,(R Z5691 u100 100),Z1903,Z1903⟩,⟨Z2678,Z7438,Z2678,Z2678⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4026 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,Z5111,Z1182,Z1182⟩,⟨(R Z2078 u100 100),Z5781,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2853,Z7723,Z2853,Z2853⟩⟩,⟨⟨Z493,(R (R Z4747 u12 12) u76 76),Z493,Z493⟩,⟨(R (R Z1469 u30 30) u61 61),Z5302,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2289 u100 100),Z6832,(R Z2289 u100 100),(R Z2289 u100 100)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R Z784 u12 12),(R (R Z4837 u12 12) u76 76),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1714,Z5580,Z1714,Z1714⟩,⟨(R Z2505 u128 128),Z7023,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3534⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3826,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1021 u92 92),(R Z4995 u100 100),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u118 Z1962 118),(R Z5707 u100 100),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2701,Z7582,Z2701,Z2701⟩⟩,⟨⟨(R u7 Z338 7),(R Z4142 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1219,(R Z5136 u100 100),Z1219,Z1219⟩,⟨Z2136,Z5816,Z2136,Z2136⟩,⟨Z2875,Z7803,Z2875,Z2875⟩⟩,⟨⟨(R u109 Z632 109),(R (R Z4766 u12 12) u76 76),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R Z1576 u27 27),Z5366,(R Z1576 u27 27),(R Z1576 u27 27)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6869,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3353⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R Z4855 u12 12) u76 76),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R Z1764 u100 100),Z5607,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2560,Z7076,Z2560,Z2560⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3651,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u82 Z907 82),(R (R Z4884 u12 12) u76 76),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1821,Z5648,Z1821,Z1821⟩,⟨Z2638,Z7196,Z2638,Z2638⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3881,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u118 Z1106 118),Z5019,(R u118 Z1106 118),(R u118 Z1106 118)⟩,⟨(R u71 Z2016 71),Z5741,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2758,Z7637,Z2758,Z2758⟩⟩,⟨⟨(R u1 Z392 1),(R Z4504 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5181,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2219,Z5871,Z2219,Z2219⟩,⟨(R u118 Z2920 118),Z7852,(R u118 Z2920 118),(R u118 Z2920 118)⟩⟩,⟨⟨Z705,(R (R Z4793 u12 12) u76 76),Z705,Z705⟩,⟨(R u28 Z1611 28),Z5515,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u109 Z2431 109),Z6895,(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3754,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z945 91),(R (R Z4900 u12 12) u76 76),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1837,(R Z5669 u100 100),Z1837,Z1837⟩,⟨Z2666,Z7347,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z3999 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1149 7),Z5045,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2049,Z5768,Z2049,Z2049⟩,⟨Z2826,Z7687,Z2826,Z2826⟩⟩,⟨⟨Z472,(R (R Z4733 u12 12) u76 76),Z472,Z472⟩,⟨(R (R (R u91 Z1391 91) u92 92) u123 123),(R Z5251 u100 100),(R (R (R u91 Z1391 91) u92 92) u123 123),(R (R (R u91 Z1391 91) u92 92) u123 123)⟩,⟨Z2245,Z6810,Z2245,Z2245⟩,(R u57 Z3030 57)⟩,⟨⟨(R u71 Z745 71),(R (R Z4824 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1675 1),Z5541,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2459,Z6974,Z2459,Z2459⟩,Z3501⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3799,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z989,(R Z4967 u100 100),Z989,Z989⟩,⟨(R u109 Z1914 109),(R Z5695 u100 100),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨Z2682,Z7469,Z2682,Z2682⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4036 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1197,Z5120,Z1197,Z1197⟩,⟨(R Z2082 u100 100),Z5785,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2859,Z7729,Z2859,Z2859⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R (R Z4752 u12 12) u76 76),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨Z1485,Z5327,Z1485,Z1485⟩,⟨(R (R Z2293 u76 76) u100 100),Z6850,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z798,(R (R (R Z4842 u12 12) u76 76) u100 100),Z798,Z798⟩,⟨Z1729,(R Z5588 u100 100),Z1729,Z1729⟩,⟨(R u57 Z2512 57),Z7030,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3548⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3830,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1032,(R Z5000 u100 100),Z1032,Z1032⟩,⟨(R Z1972 u110 110),Z5713,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z2713 u100 100),Z7605,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R u7 Z342 7),Z4164,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1225,Z5142,Z1225,Z1225⟩,⟨Z2166,Z5848,Z2166,Z2166⟩,⟨Z2884,Z7813,Z2884,Z2884⟩⟩,⟨⟨Z646,(R (R (R Z4772 u12 12) u76 76) u100 100),Z646,Z646⟩,⟨(R u91 Z1580 91),Z5375,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6874,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3372⟩,⟨⟨(R u65 Z849 65),(R (R Z4859 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1782,Z5613,Z1782,Z1782⟩,⟨(R (R (R Z2586 u18 18) u54 54) u58 58),Z7112,(R (R (R Z2586 u18 18) u54 54) u58 58),(R (R (R Z2586 u18 18) u54 54) u58 58)⟩,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3665,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u82 Z912 82),(R (R Z4888 u12 12) u76 76),(R u82 Z912 82),(R u82 Z912 82)⟩,⟨Z1825,(R Z5654 u100 100),Z1825,Z1825⟩,⟨Z2645,Z7259,Z2645,Z2645⟩⟩,⟨⟨Z247,(R Z3927 u100 100),Z247,Z247⟩,⟨(R u118 Z1118 118),Z5024,(R u118 Z1118 118),(R u118 Z1118 118)⟩,⟨(R u71 Z2022 71),Z5745,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u118 Z2800 118) 126),Z7663,(R u126 (R u118 Z2800 118) 126),(R u126 (R u118 Z2800 118) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4525,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1280 121),Z5190,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2226,Z6740,Z2226,Z2226⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z714 7),(R (R Z4797 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5525 u100 100),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2435,Z6899,Z2435,Z2435⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z958 91),Z4908,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1844,(R Z5675 u100 100),Z1844,Z1844⟩,⟨Z2670,Z7383,Z2670,Z2670⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4006 u12 12) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1165 71),Z5050,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2055,Z5772,Z2055,Z2055⟩,⟨Z2839,Z7710,Z2839,Z2839⟩⟩,⟨⟨Z484,(R (R Z4738 u12 12) u76 76),Z484,Z484⟩,⟨(R u28 Z1409 28),Z5263,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2253,Z6815,Z2253,Z2253⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u71 Z751 71),(R (R Z4828 u12 12) u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1695 65),Z5558,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2479 u64 64),Z7003,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3517⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3805,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z1000 82),(R Z4979 u100 100),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u46 Z1926 46),(R Z5699 u100 100),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2686,Z7477,Z2686,Z2686⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4044 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1205,(R Z5127 u100 100),Z1205,Z1205⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5797,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨Z2864,Z7782,Z2864,Z2864⟩⟩,⟨⟨(R u91 Z538 91),(R (R Z4757 u12 12) u76 76),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5352 u100 100),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u109 Z2336 109),Z6859,(R u109 Z2336 109),(R u109 Z2336 109)⟩,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R Z805 u76 76),(R (R (R Z4846 u12 12) u76 76) u100 100),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1755,(R Z5593 u100 100),Z1755,Z1755⟩,⟨(R u121 Z2541 121),Z7047,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3564⟩⟩,⟨⟨⟨Z179,Z3841,Z179,Z179⟩,⟨Z1058,Z5005,Z1058,Z1058⟩,⟨(R u7 Z1986 7),Z5718,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2717 u100 100),Z7613,(R Z2717 u100 100),(R Z2717 u100 100)⟩⟩,⟨⟨(R u71 Z362 71),Z4179,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1229,Z5148,Z1229,Z1229⟩,⟨(R (R Z2185 u110 110) u122 122),Z5854,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7824,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u46 Z656 46),(R (R Z4777 u12 12) u76 76),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u91 Z1584 91),Z5389,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2407,Z6878,Z2407,Z2407⟩,Z3382⟩,⟨⟨(R u65 Z856 65),(R (R Z4864 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1790,Z5620,Z1790,Z1790⟩,⟨(R u82 Z2596 82),Z7139,(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3690,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u82 Z916 82),(R (R Z4892 u12 12) u76 76),(R u82 Z916 82),(R u82 Z916 82)⟩,⟨Z1829,(R Z5660 u100 100),Z1829,Z1829⟩,⟨Z2652,Z7288,Z2652,Z2652⟩⟩,⟨⟨Z286,(R (R Z3979 u12 12) u76 76),Z286,Z286⟩,⟨(R u7 Z1135 7),Z5037,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2032,Z5750,Z2032,Z2032⟩,⟨(R u126 (R u118 Z2809 118) 126),Z7673,(R u126 (R u118 Z2809 118) 126),(R u126 (R u118 Z2809 118) 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4548,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u82 Z1322 82),(R Z5223 u100 100),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R Z2236 u123 123),Z6746,(R Z2236 u123 123),(R Z2236 u123 123)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z722 7),(R (R Z4815 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z5530 u100 100),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R u109 Z2440 109),Z6925,(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3449⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3780,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z975 28),Z4923,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z1895 u45 45),(R Z5687 u100 100),(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨Z2674,Z7391,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4014 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),Z5066,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2071,Z5777,Z2071,Z2071⟩,⟨Z2849,Z7719,Z2849,Z2849⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4742 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u28 (R (R Z1419 u12 12) u27 27) 28),Z5275,(R u28 (R (R Z1419 u12 12) u27 27) 28),(R u28 (R (R Z1419 u12 12) u27 27) 28)⟩,⟨Z2269,Z6823,Z2269,Z2269⟩,(R (R (R Z3123 u92 92) u122 122) u128 128)⟩,⟨⟨(R Z779 u12 12),(R (R Z4833 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1703 65),Z5572,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2498,Z7016,Z2498,Z2498⟩,Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3822,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u82 Z1008 82),Z4986,(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨Z1937,(R Z5703 u100 100),Z1937,Z1937⟩,⟨Z2694,Z7484,Z2694,Z2694⟩⟩,⟨⟨Z334,Z4108,Z334,Z334⟩,⟨Z1210,(R Z5132 u100 100),Z1210,Z1210⟩,⟨(R u121 Z2123 121),Z5807,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2869,Z7796,Z2869,Z2869⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z4762 u12 12) u76 76),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1557,(R Z5360 u100 100),Z1557,Z1557⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z6864,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,Z3326⟩,⟨⟨(R Z809 u76 76),(R (R Z4850 u12 12) u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1760 u100 100),Z5601,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2548 121),Z7062,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3581⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3860,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1074,Z5009,Z1074,Z1074⟩,⟨(R u7 Z1993 7),Z5732,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7620,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z366 71),Z4457,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1233,Z5155,Z1233,Z1233⟩,⟨Z2189,Z5858,Z2189,Z2189⟩,⟨(R u118 Z2905 118),Z7828,(R u118 Z2905 118),(R u118 Z2905 118)⟩⟩,⟨⟨Z680,(R (R Z4782 u12 12) u76 76),Z680,Z680⟩,⟨Z1589,Z5403,Z1589,Z1589⟩,⟨Z2420,Z6885,Z2420,Z2420⟩,Z3388⟩,⟨⟨(R u82 Z895 82),(R (R Z4869 u12 12) u76 76),(R u82 Z895 82),(R u82 Z895 82)⟩,⟨Z1808,Z5637,Z1808,Z1808⟩,⟨Z2613,Z7153,Z2613,Z2613⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3645,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u82 Z904 82),(R (R Z4874 u12 12) u76 76),(R u82 Z904 82),(R u82 Z904 82)⟩,⟨Z1817,Z5642,Z1817,Z1817⟩,⟨Z2634,Z7168,Z2634,Z2634⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3868,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1101 u18 18) u30 30) u54 54),Z5016,(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R (R Z1101 u18 18) u30 30) u54 54)⟩,⟨(R u71 Z2010 71),Z5737,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u118 Z2751 118),Z7627,(R u118 Z2751 118),(R u118 Z2751 118)⟩⟩,⟨⟨Z386,(R Z4494 u100 100),Z386,Z386⟩,⟨(R u121 Z1268 121),Z5177,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2213,Z5866,Z2213,Z2213⟩,⟨Z2914,Z7847,Z2914,Z2914⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4789 u12 12) u76 76),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u91 Z1598 91),Z5417,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u109 Z2428 109),Z6892,(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3713,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z941 u27 27),(R (R Z4897 u12 12) u76 76),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1834,(R Z5666 u100 100),Z1834,Z1834⟩,⟨(R Z2663 u123 123),Z7303,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨Z296,(R (R Z3988 u12 12) u76 76),Z296,Z296⟩,⟨(R u7 Z1145 7),Z5042,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2042,Z5756,Z2042,Z2042⟩,⟨(R u126 (R u118 Z2818 118) 126),Z7680,(R u126 (R u118 Z2818 118) 126),(R u126 (R u118 Z2818 118) 126)⟩⟩,⟨⟨Z459,Z4684,Z459,Z459⟩,⟨(R u91 Z1384 91),Z5241,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2242,Z6787,Z2242,Z2242⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z739 71),(R (R Z4821 u12 12) u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1666 1),Z5537,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2452,Z6940,Z2452,Z2452⟩,Z3473⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3787,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z980,Z4945,Z980,Z980⟩,⟨(R u109 Z1905 109),(R Z5692 u100 100),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2679,Z7455,Z2679,Z2679⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4028 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1186,Z5113,Z1186,Z1186⟩,⟨(R Z2079 u100 100),Z5782,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2856,Z7725,Z2856,Z2856⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R (R Z4748 u12 12) u76 76),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5305,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6833,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z787,(R (R (R Z4838 u12 12) u76 76) u100 100),Z787,Z787⟩,⟨Z1723,Z5584,Z1723,Z1723⟩,⟨(R (R Z2506 u110 110) u128 128),Z7024,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3545⟩⟩,⟨⟨⟨Z141,Z3827,Z141,Z141⟩,⟨Z1023,(R Z4996 u100 100),Z1023,Z1023⟩,⟨Z1963,Z5710,Z1963,Z1963⟩,⟨Z2703,Z7585,Z2703,Z2703⟩⟩,⟨⟨(R u7 Z339 7),(R Z4144 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1220,(R Z5137 u100 100),Z1220,Z1220⟩,⟨(R u46 Z2154 46),Z5841,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z2876,Z7806,Z2876,Z2876⟩⟩,⟨⟨(R u109 Z635 109),(R (R Z4767 u12 12) u76 76),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1577,Z5367,Z1577,Z1577⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6871,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3355⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R (R Z4856 u12 12) u76 76),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1765,Z5608,Z1765,Z1765⟩,⟨(R (R Z2581 u54 54) u58 58),Z7078,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3658,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 Z908 82),(R (R Z4885 u12 12) u76 76),(R u82 Z908 82),(R u82 Z908 82)⟩,⟨Z1822,Z5650,Z1822,Z1822⟩,⟨Z2640,Z7221,Z2640,Z2640⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3882,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u118 (R u82 Z1109 82) 118),Z5020,(R u118 (R u82 Z1109 82) 118),(R u118 (R u82 Z1109 82) 118)⟩,⟨(R u71 Z2018 71),Z5742,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2761,Z7654,Z2761,Z2761⟩⟩,⟨⟨(R u1 Z398 1),(R Z4508 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5184,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2220,Z5872,Z2220,Z2220⟩,Z2923⟩,⟨⟨(R u7 Z707 7),(R (R Z4794 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u28 Z1612 28),Z5519,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2432,Z6896,Z2432,Z2432⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z948 91),(R (R Z4901 u12 12) u76 76),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1838,(R Z5670 u100 100),Z1838,Z1838⟩,⟨Z2667,Z7364,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4000 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1158 71),Z5046,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2052,Z5769,Z2052,Z2052⟩,⟨Z2827,Z7699,Z2827,Z2827⟩⟩,⟨⟨Z473,(R (R Z4734 u12 12) u76 76),Z473,Z473⟩,⟨(R (R (R u91 Z1392 91) u92 92) u123 123),(R Z5252 u100 100),(R (R (R u91 Z1392 91) u92 92) u123 123),(R (R (R u91 Z1392 91) u92 92) u123 123)⟩,⟨Z2247,Z6811,Z2247,Z2247⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z746 71),(R (R Z4825 u12 12) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1689 65),Z5549,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2461,Z6976,Z2461,Z2461⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3800,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 Z990 28),Z4974,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1920,(R Z5696 u100 100),Z1920,Z1920⟩,⟨Z2683,Z7474,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4038 u12 12) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1200,Z5121,Z1200,Z1200⟩,⟨Z2083,Z5786,Z2083,Z2083⟩,⟨Z2860,Z7732,Z2860,Z2860⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z4754 u12 12) u76 76),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1487,Z5334,Z1487,Z1487⟩,⟨(R (R Z2294 u76 76) u100 100),Z6856,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z799,(R (R (R Z4843 u12 12) u76 76) u100 100),Z799,Z799⟩,⟨Z1735,(R Z5589 u100 100),Z1735,Z1735⟩,⟨(R u57 Z2518 57),Z7031,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3550⟩⟩,⟨⟨⟨Z164,Z3833,Z164,Z164⟩,⟨Z1046,(R Z5001 u100 100),Z1046,Z1046⟩,⟨Z1977,Z5714,Z1977,Z1977⟩,⟨Z2714,Z7606,Z2714,Z2714⟩⟩,⟨⟨(R u7 Z343 7),Z4172,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1226,Z5143,Z1226,Z1226⟩,⟨Z2171,Z5850,Z2171,Z2171⟩,⟨Z2885,Z7817,Z2885,Z2885⟩⟩,⟨⟨Z652,(R (R Z4773 u12 12) u76 76),Z652,Z652⟩,⟨Z1581,Z5380,Z1581,Z1581⟩,⟨(R u46 (R Z2370 u45 45) 46),Z6875,(R u46 (R Z2370 u45 45) 46),(R u46 (R Z2370 u45 45) 46)⟩,Z3373⟩,⟨⟨(R u65 Z851 65),(R (R Z4861 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1787,Z5614,Z1787,Z1787⟩,⟨Z2589,Z7116,Z2589,Z2589⟩,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3666,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u82 Z913 82),(R (R Z4889 u12 12) u76 76),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1826,(R Z5656 u100 100),Z1826,Z1826⟩,⟨Z2646,Z7273,Z2646,Z2646⟩⟩,⟨⟨Z267,(R (R Z3974 u12 12) u76 76),Z267,Z267⟩,⟨(R u118 (R u82 Z1121 82) 118),Z5026,(R u118 (R u82 Z1121 82) 118),(R u118 (R u82 Z1121 82) 118)⟩,⟨(R u71 Z2023 71),Z5746,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u118 Z2803 118) 126),Z7667,(R u126 (R u118 Z2803 118) 126),(R u126 (R u118 Z2803 118) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4527,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1288,Z5192,Z1288,Z1288⟩,⟨Z2228,Z6741,Z2228,Z2228⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z716 7),(R (R Z4798 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1640,(R Z5526 u100 100),Z1640,Z1640⟩,⟨Z2437,Z6900,Z2437,Z2437⟩,Z3445⟩⟩,⟨⟨⟨Z35,Z3775,Z35,Z35⟩,⟨(R u91 Z961 91),(R Z4909 u100 100),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1871,(R Z5676 u100 100),Z1871,Z1871⟩,⟨Z2671,Z7384,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4008 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1167 71),Z5052,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2058,Z5773,Z2058,Z2058⟩,⟨Z2842,Z7712,Z2842,Z2842⟩⟩,⟨⟨Z485,(R (R (R Z4739 u12 12) u76 76) u100 100),Z485,Z485⟩,⟨(R u28 Z1412 28),Z5266,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2254,Z6816,Z2254,Z2254⟩,(R (R (R Z3118 u122 122) u123 123) u128 128)⟩,⟨⟨Z758,(R (R Z4829 u12 12) u76 76),Z758,Z758⟩,⟨(R u65 Z1698 65),Z5567,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2485,Z7010,Z2485,Z2485⟩,Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3806,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1002,Z4980,Z1002,Z1002⟩,⟨Z1928,(R Z5700 u100 100),Z1928,Z1928⟩,⟨Z2689,Z7478,Z2689,Z2689⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4046 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1207,(R Z5128 u100 100),Z1207,Z1207⟩,⟨(R u121 Z2117 121),Z5800,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2865,Z7783,Z2865,Z2865⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4758 u12 12) u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5353 u100 100),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u109 Z2339 109),Z6861,(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3318⟩,⟨⟨(R Z806 u76 76),(R (R (R Z4847 u12 12) u76 76) u100 100),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1756,(R Z5595 u100 100),Z1756,Z1756⟩,⟨(R u121 Z2542 121),Z7050,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3566⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3854,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1070,Z5006,Z1070,Z1070⟩,⟨(R u7 Z1987 7),Z5720,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2718 u100 100),Z7615,(R Z2718 u100 100),(R Z2718 u100 100)⟩⟩,⟨⟨(R u71 Z363 71),Z4187,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1230,Z5150,Z1230,Z1230⟩,⟨(R Z2186 u122 122),Z5855,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7825,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z657,(R (R Z4778 u12 12) u76 76),Z657,Z657⟩,⟨(R u91 Z1585 91),Z5400,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2408,Z6879,Z2408,Z2408⟩,Z3384⟩,⟨⟨(R u82 Z891 82),(R (R Z4865 u12 12) u76 76),(R u82 Z891 82),(R u82 Z891 82)⟩,⟨Z1791,Z5624,Z1791,Z1791⟩,⟨(R u118 (R u82 Z2599 82) 118),Z7145,(R u118 (R u82 Z2599 82) 118),(R u118 (R u82 Z2599 82) 118)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3691,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,(R (R Z4893 u12 12) u76 76),Z917,Z917⟩,⟨Z1830,(R Z5661 u100 100),Z1830,Z1830⟩,⟨Z2655,Z7292,Z2655,Z2655⟩⟩,⟨⟨Z287,(R (R Z3980 u12 12) u76 76),Z287,Z287⟩,⟨(R u7 Z1137 7),Z5038,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2035,Z5751,Z2035,Z2035⟩,⟨(R u126 (R u118 Z2812 118) 126),Z7674,(R u126 (R u118 Z2812 118) 126),(R u126 (R u118 Z2812 118) 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4568,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5225,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R Z2238 u123 123),Z6757,(R Z2238 u123 123),(R Z2238 u123 123)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z723 7),(R (R Z4816 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5531 u100 100),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u109 Z2441 109),Z6926,(R u109 Z2441 109),(R u109 Z2441 109)⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3782,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z976,Z4935,Z976,Z976⟩,⟨(R Z1897 u45 45),(R Z5688 u100 100),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2675,Z7393,Z2675,Z2675⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4016 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),Z5071,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2072,Z5778,Z2072,Z2072⟩,⟨Z2850,Z7720,Z2850,Z2850⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4744 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1447,Z5276,Z1447,Z1447⟩,⟨Z2271,Z6824,Z2271,Z2271⟩,Z3211⟩,⟨⟨(R Z780 u12 12),(R (R Z4834 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1704 65),Z5575,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2501 u110 110) u128 128),Z7019,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3527⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3823,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u82 Z1009 82),(R Z4991 u100 100),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1951,(R Z5704 u100 100),Z1951,Z1951⟩,⟨Z2696,Z7488,Z2696,Z2696⟩⟩,⟨⟨(R u7 Z335 7),Z4112,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1213,(R Z5133 u100 100),Z1213,Z1213⟩,⟨(R u121 Z2125 121),Z5809,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2872,Z7798,Z2872,Z2872⟩⟩,⟨⟨(R Z623 u45 45),(R (R Z4763 u12 12) u76 76),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨Z1563,(R Z5361 u100 100),Z1563,Z1563⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),Z6865,(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,Z3335⟩,⟨⟨(R Z810 u76 76),(R (R Z4852 u12 12) u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1761 u100 100),Z5602,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 Z2550 121),Z7064,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3582⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3861,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1075,Z5010,Z1075,Z1075⟩,⟨(R u7 Z1995 7),Z5733,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7621,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4472 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1234,Z5156,Z1234,Z1234⟩,⟨Z2196,Z5859,Z2196,Z2196⟩,⟨(R u118 Z2907 118),Z7832,(R u118 Z2907 118),(R u118 Z2907 118)⟩⟩,⟨⟨Z683,(R (R Z4785 u12 12) u76 76),Z683,Z683⟩,⟨(R u91 Z1590 91),Z5406,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2423 u45 45),Z6886,(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3390⟩,⟨⟨(R u82 Z899 82),(R (R Z4870 u12 12) u76 76),(R u82 Z899 82),(R u82 Z899 82)⟩,⟨(R Z1813 u100 100),Z5638,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2619,Z7155,Z2619,Z2619⟩,Z3620⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37866 ok37866)
