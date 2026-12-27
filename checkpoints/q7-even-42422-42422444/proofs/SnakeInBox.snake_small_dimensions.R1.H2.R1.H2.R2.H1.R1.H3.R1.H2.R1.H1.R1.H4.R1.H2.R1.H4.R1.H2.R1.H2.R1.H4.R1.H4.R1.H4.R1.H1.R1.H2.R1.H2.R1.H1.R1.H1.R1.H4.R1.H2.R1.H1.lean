import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s37110 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3473779) (lf 155653) (lf 155653)) (node (lf 123705863954589) (lf 112161729380396) (lf 123705863954589) (lf 123705863954589)) (node (lf 14161633475) (lf 9372026971011221946454) (lf 14161633475) (lf 14161633475)) (lf 61029808136231)) (node (node (lf 80999653353768227677749252) (lf 13690830859) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 127005875314855) (lf 8855392017465150701620) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912724033677) (lf 5903624711100845686792) (lf 114912724033677) (lf 114912724033677)) (lf 1657386792661942320)) (node (node (lf 1220629) (lf 139648178307096) (lf 1220629) (lf 1220629)) (node (lf 7449468967) (lf 8043699252721969889338) (lf 7449468967) (lf 7449468967)) (node (lf 46734814781461) (lf 5903633724897170210836) (lf 46734814781461) (lf 46734814781461)) (lf 140204310257855)) (node (node (lf 50031738740763) (lf 8855211866882985787432) (lf 50031738740763) (lf 50031738740763)) (node (lf 135802505322647) (lf 15436021862) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825364451407) (lf 7305676355290286866468) (lf 69825364451407) (lf 69825364451407)) (lf 3391803))) (node (node (node (lf 1597603) (lf 3473789) (lf 1597603) (lf 1597603)) (node (lf 11208532131) (lf 9371864818334892130348) (lf 11208532131) (lf 11208532131)) (node (lf 954875284410613892) (lf 1035951067651424352) (lf 954875284410613892) (lf 954875284410613892)) (lf 9076870067985174806694)) (node (node (lf 1187979) (lf 983051) (lf 1187979) (lf 1187979)) (node (lf 3288670245) (lf 9372026952319524274228) (lf 3288670245) (lf 3288670245)) (node (lf 16040730831) (lf 8191093033839028895752) (lf 16040730831) (lf 16040730831)) (lf 1007667)) (node (node (lf 117110136316053) (lf 8043537106642709839900) (lf 117110136316053) (lf 117110136316053)) (node (lf 11215841098488869093392) (lf 8855464078357723643962) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 103367511432038389123694614) (lf 8191093040436098662420) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3195149)) (node (node (lf 18143888236565) (lf 123156577386536) (lf 18143888236565) (lf 18143888236565)) (node (lf 8120606745) (lf 8855419052257054507084) (lf 8120606745) (lf 8120606745)) (node (lf 140202699612367) (lf 96768163708966) (lf 140202699612367) (lf 140202699612367)) (lf 3457357))) (node (node (node (lf 13221666949) (lf 10201653272) (lf 13221666949) (lf 13221666949)) (node (lf 55528894341157) (lf 8855446056262632734764) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035945575865442438) (lf 720652914447876108) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 69826572574823)) (node (node (lf 1140957193) (lf 702645112806801432) (lf 1140957193) (lf 1140957193)) (node (lf 10994520702000933650442) (lf 12214796342) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 123709085573325) (lf 114358336749576) (lf 123709085573325) (lf 123709085573325)) (lf 2023543)) (node (node (lf 118207768879251) (lf 9371765730346996776988) (lf 118207768879251) (lf 118207768879251)) (node (lf 3691421747) (lf 139651667968076) (lf 3691421747) (lf 3691421747)) (node (lf 15101255833) (lf 104463671476246) (lf 15101255833) (lf 15101255833)) (lf 3277083)) (node (node (lf 4228128799) (lf 8412697174696010661928) (lf 4228128799) (lf 4228128799)) (node (lf 1532085) (lf 8265105231896812109908) (lf 1532085) (lf 1532085)) (node (lf 15101321425) (lf 8191210149419573297200) (lf 15101321425) (lf 15101321425)) (lf 3539291))) (node (node (node (lf 6198790635083801870468) (lf 94567329103916) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 125906229436549) (lf 837768494790950964) (lf 125906229436549) (lf 125906229436549)) (node (lf 13758980291) (lf 936853183950094398) (lf 13758980291) (lf 13758980291)) (lf 140203907735759)) (node (node (lf 14027202705) (lf 810731503863889944) (lf 14027202705) (lf 14027202705)) (node (lf 11879686315) (lf 1026920778652483638) (lf 11879686315) (lf 11879686315)) (node (lf 5704933443) (lf 7231844329804901122060) (lf 5704933443) (lf 5704933443)) (lf 16577650871)) (node (node (lf 1677910025) (lf 8855392004271011168284) (lf 1677910025) (lf 1677910025)) (node (lf 3557072917) (lf 123159932829786) (lf 3557072917) (lf 3557072917)) (node (lf 120410684874907) (lf 122056126218266) (lf 120410684874907) (lf 120410684874907)) (lf 3309863)) (node (node (lf 14966841503) (lf 8855247897879028072492) (lf 14966841503) (lf 14966841503)) (node (lf 140200551866527) (lf 1144030862041350228) (lf 140200551866527) (lf 140200551866527)) (node (lf 1876069) (lf 8781541999571487998020) (lf 1876069) (lf 1876069)) (lf 3408231)))) (node (node (node (node (lf 1138821) (lf 3408249) (lf 1138821) (lf 1138821)) (node (lf 123705863938193) (lf 123156845821996) (lf 123705863938193) (lf 123705863938193)) (node (lf 5704884293) (lf 1008926171352268890) (lf 5704884293) (lf 5704884293)) (lf 13208400242012120989734)) (node (node (lf 112710479126669) (lf 14362402902) (lf 112710479126669) (lf 112710479126669)) (node (lf 6715398561535624495238) (lf 963869284357554228) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 112713499443340) (lf 7010438362724686807048) (lf 112713499443340) (lf 112713499443340)) (lf 16175186096)) (node (node (lf 46732801187861) (lf 8855355973274968883224) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819243183) (lf 9371864826031473524794) (lf 12819243183) (lf 12819243183)) (node (lf 1531287650685190164) (lf 82473304375316) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 140204243140798)) (node (node (lf 120407060603027) (lf 810740299956912168) (lf 120407060603027) (lf 120407060603027)) (node (lf 1107989974220161174) (lf 17046683768) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123710025195735) (lf 7305703376888051138596) (lf 123710025195735) (lf 123710025195735)) (lf 3162431))) (node (node (node (lf 1409392645) (lf 3383707) (lf 1409392645) (lf 1409392645)) (node (lf 11476983971) (lf 954857687056285740) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276964839556) (lf 1144037459111116896) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 15973761226)) (node (node (lf 1695889) (lf 1026932874555457612) (lf 1695889) (lf 1695889)) (node (lf 97318121824421) (lf 7822257256844736544822) (lf 97318121824421) (lf 97318121824421)) (node (lf 14966972615) (lf 7010555456314998652936) (lf 14966972615) (lf 14966972615)) (lf 111830139851395718072385586)) (node (node (lf 6641530511650192507012) (lf 756690507358601244) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132503030849705) (lf 9371981919621785370682) (lf 132503030849705) (lf 132503030849705)) (node (lf 14967038151) (lf 104463537258516) (lf 14967038151) (lf 14967038151)) (lf 3211535)) (node (node (lf 1279039888305635348) (lf 11275272232) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1531963) (lf 8486511192379956658252) (lf 1531963) (lf 1531963)) (node (lf 9371954918371161194702) (lf 107763280150566) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3424597))) (node (node (node (lf 188423) (lf 1143997877564981272) (lf 188423) (lf 188423)) (node (lf 99517145063587) (lf 1026915281094344748) (lf 99517145063587) (lf 99517145063587)) (node (lf 5436399625) (lf 936825696562053132) (lf 5436399625) (lf 5436399625)) (lf 69826572574767)) (node (node (lf 3288604689) (lf 8486258962213521129496) (lf 3288604689) (lf 3288604689)) (node (lf 11745452195) (lf 8486421108292781178934) (lf 11745452195) (lf 11745452195)) (node (lf 123709085556881) (lf 7305577262904345001996) (lf 123709085556881) (lf 123709085556881)) (lf 8121147447)) (node (node (lf 118209782145171) (lf 112160655638556) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550840499) (lf 125358553464916) (lf 12550840499) (lf 12550840499)) (node (lf 123159665344664) (lf 122055857782806) (lf 123159665344664) (lf 123159665344664)) (lf 3473693)) (node (node (lf 4228112407) (lf 8855446054063609479208) (lf 4228112407) (lf 4228112407)) (node (lf 1482909) (lf 8265123246295321624660) (lf 1482909) (lf 1482909)) (node (lf 123709957996704) (lf 7674737344151785357360) (lf 123709957996704) (lf 123709957996704)) (lf 3408225))) (node (node (node (lf 756688309946753158) (lf 981883684142137396) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 8412526037914533249156) (lf 119858847760436) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14698504387) (lf 13154345028) (lf 14698504387) (lf 14698504387)) (lf 16040911023)) (node (node (lf 1812111379) (lf 8855256894083166552088) (lf 1812111379) (lf 1812111379)) (node (lf 11879686309) (lf 9372026953419035902006) (lf 11879686309) (lf 11879686309)) (node (lf 6107586579) (lf 90169349013516) (lf 6107586579) (lf 6107586579)) (lf 1007707)) (node (node (lf 88520954929301) (lf 1008892086491807772) (lf 88520954929301) (lf 88520954929301)) (node (lf 12148056213) (lf 14630715482) (lf 12148056213) (lf 12148056213)) (node (lf 120410617757850) (lf 7231979448788838760480) (lf 120410617757850) (lf 120410617757850)) (lf 3309867)) (node (node (lf 53328528793629) (lf 7527091331768779194412) (lf 53328528793629) (lf 53328528793629)) (node (lf 1144019321196298414) (lf 9371927891819419615318) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 13134604257418382426180) (lf 8781650085962545086532) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3285391)))) (node (node (node (node (lf 1204359) (lf 3506553) (lf 1204359) (lf 1204359)) (node (lf 1008894837821505688) (lf 11543707692) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 117111747289283) (lf 1035947769116541018) (lf 117111747289283) (lf 117111747289283)) (lf 135805726941351)) (node (node (lf 112711552966797) (lf 15033524320) (lf 112711552966797) (lf 112711552966797)) (node (lf 8486322024707295297670) (lf 981883682867068980) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989323) (lf 5903651732698609958920) (lf 6375989323) (lf 6375989323)) (lf 974965)) (node (node (lf 99516071190675) (lf 8855464059666025971736) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040452267) (lf 954865383637680186) (lf 16040452267) (lf 16040452267)) (node (lf 14295802005) (lf 7305604288900155785236) (lf 14295802005) (lf 14295802005)) (lf 3293443)) (node (node (lf 120409073901723) (lf 819747499211669544) (lf 120409073901723) (lf 120409073901723)) (node (lf 3691421737) (lf 954875279242330188) (lf 3691421737) (lf 3691421737)) (node (lf 123710025162959) (lf 104464611000356) (lf 123710025162959) (lf 123710025162959)) (lf 3408201))) (node (node (node (lf 9463472261) (lf 3506559) (lf 9463472261) (lf 9463472261)) (node (lf 15235113123) (lf 963864886311043116) (lf 15235113123) (lf 15235113123)) (node (lf 6912925767) (lf 1080989262948466788) (lf 6912925767) (lf 6912925767)) (lf 130857051963562)) (node (node (lf 1302663) (lf 1144034161448697946) (lf 1302663) (lf 1302663)) (node (lf 792726454291169416) (lf 112162400469046) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 6510223439) (lf 96766150443016) (lf 6510223439) (lf 6510223439)) (lf 1859795)) (node (node (lf 7822230220957683957892) (lf 8043555121041219354652) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132503030800529) (lf 116561923440716) (lf 132503030800529) (lf 132503030800529)) (node (lf 14430036119) (lf 122055723565076) (lf 14430036119) (lf 14430036119)) (lf 3326223)) (node (node (lf 88521223397525) (lf 8855355982071061905448) (lf 88521223397525) (lf 88521223397525)) (node (lf 11585104749883086422042) (lf 1026932873280389196) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9371954918370892693662) (lf 7010555475006696325162) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3359063))) (node (node (node (lf 1237127) (lf 11274616839) (lf 1237127) (lf 1237127)) (node (lf 99517413531813) (lf 9372026947921477763116) (lf 99517413531813) (lf 99517413531813)) (node (lf 180325276237832) (lf 936833392740794394) (lf 180325276237832) (lf 180325276237832)) (lf 13503584176538181550126)) (node (node (lf 10805715085) (lf 6862963498122637312024) (lf 10805715085) (lf 10805715085)) (node (lf 1417261) (lf 8486457137089800208438) (lf 1417261) (lf 1417261)) (node (lf 1008921229322190992) (lf 6125012663782550487052) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 7986798679)) (node (node (lf 7896026202252887867526) (lf 123155772080156) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12282388643) (lf 139652204838996) (lf 12282388643) (lf 12282388643)) (node (lf 1794139) (lf 7305631313796454940698) (lf 1794139) (lf 1794139)) (lf 3211553)) (node (node (lf 10805829783) (lf 9371972902526925963304) (lf 10805829783) (lf 10805829783)) (node (lf 34638576148527) (lf 9371954912317672259668) (lf 34638576148527) (lf 34638576148527)) (node (lf 1876195) (lf 7674728344649111994430) (lf 1876195) (lf 1876195)) (lf 3539297))) (node (node (node (lf 614411) (lf 12214951990) (lf 614411) (lf 614411)) (node (lf 56628540153895) (lf 131953475846196) (lf 56628540153895) (lf 56628540153895)) (node (lf 59928551710733) (lf 936859781019861066) (lf 59928551710733) (lf 59928551710733)) (lf 140203773452463)) (node (node (lf 12013707411) (lf 116558433779736) (lf 12013707411) (lf 12013707411)) (node (lf 792728653582860428) (lf 117660227125306) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916691) (lf 96766418878476) (lf 14295916691) (lf 14295916691)) (lf 2089087)) (node (node (lf 10268893321) (lf 9371981903129110954012) (lf 10268893321) (lf 10268893321)) (node (lf 4228309015) (lf 131956428636256) (lf 4228309015) (lf 4228309015)) (node (lf 53332690034767) (lf 8781532972581023940640) (lf 53332690034767) (lf 53332690034767)) (lf 3375413)) (node (node (lf 53328528777233) (lf 8855256905078282829868) (lf 53328528777233) (lf 53328528777233)) (node (lf 5033746499) (lf 8486529212276024311894) (lf 5033746499) (lf 5033746499)) (node (lf 13134604257418382180388) (lf 122059079008326) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3408241)))) (node (node (node (node (lf 1335435) (lf 3375485) (lf 1335435) (lf 1335435)) (node (lf 1335331) (lf 8043699245025388494892) (lf 1335331) (lf 1335331)) (node (lf 117111747289221) (lf 1144034160576233562) (lf 117111747289221) (lf 117111747289221)) (lf 1108016365720846502)) (node (node (lf 7527046286980976582794) (lf 15436177510) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 22542605918217) (lf 9371972909123995729972) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449862223) (lf 6125057697579801018376) (lf 7449862223) (lf 7449862223)) (lf 974931)) (node (node (lf 86321931657349) (lf 1080947481506611224) (lf 86321931657349) (lf 86321931657349)) (node (lf 1450033) (lf 981886981401952314) (lf 1450033) (lf 1450033)) (node (lf 12618104422856248672326) (lf 7231844334202947633172) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3178761)) (node (node (lf 8043618172539944263818) (lf 112161460944936) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8120623145) (lf 8486466156383682871372) (lf 8120623145) (lf 8120623145)) (node (lf 140202833862815) (lf 8191291207615796346916) (lf 140202833862815) (lf 140202833862815)) (lf 3244363))) (node (node (node (lf 10000375941) (lf 810731504870522904) (lf 10000375941) (lf 10000375941)) (node (lf 55528894275619) (lf 981879284820557868) (lf 55528894275619) (lf 55528894275619)) (node (lf 127008023109831) (lf 9372026979807314968678) (lf 127008023109831) (lf 127008023109831)) (lf 7315693645)) (node (node (lf 1695903) (lf 1144040758518464614) (lf 1695903) (lf 1695903)) (node (lf 96768366002312) (lf 123157516910646) (lf 96768366002312) (lf 96768366002312)) (node (lf 62128917192781) (lf 104462731952136) (lf 62128917192781) (lf 62128917192781)) (lf 991349)) (node (node (lf 84022336846697872777953286) (lf 9371720694350722990108) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1080961229026328720) (lf 125358016593996) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 135804653068487) (lf 90170020102166) (lf 135804653068487) (lf 135804653068487)) (lf 3211543)) (node (node (lf 10537312397) (lf 8412679160297501147176) (lf 10537312397) (lf 10537312397)) (node (lf 12550758555) (lf 1080976068808933452) (lf 12550758555) (lf 12550758555)) (node (lf 193520556818512) (lf 104465013653546) (lf 193520556818512) (lf 193520556818512)) (lf 3359067))) (node (node (node (lf 79790579942186610048679940) (lf 11543830572) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 125906229469349) (lf 819754096281436212) (lf 125906229469349) (lf 125906229469349)) (node (lf 12175256455500754599946) (lf 11006861348) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16175194287)) (node (node (lf 11879456905) (lf 8412490000317058220056) (lf 11879456905) (lf 11879456905)) (node (lf 26941055082509) (lf 963870383869182006) (lf 26941055082509) (lf 26941055082509)) (node (lf 1080987069898653840) (lf 7674539165976971395084) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 17114783959)) (node (node (lf 18143619768341) (lf 10469965852) (lf 18143619768341) (lf 18143619768341)) (node (lf 6863008549520194945170) (lf 126458199326806) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12765696388194831515674) (lf 96767358402586) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3162407)) (node (node (lf 12819095707) (lf 98967589650476) (lf 12819095707) (lf 12819095707)) (node (lf 11732696719070564040734) (lf 8855473099850629562452) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15504007363) (lf 108864402407486) (lf 15504007363) (lf 15504007363)) (lf 3457381))) (node (node (node (lf 1663115) (lf 1008908580441292858) (lf 1663115) (lf 1663115)) (node (lf 100616656707747) (lf 8043699249423435006004) (lf 100616656707747) (lf 100616656707747)) (node (lf 12249124496039062568972) (lf 5682227753418909384712) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 62129856716849)) (node (node (lf 14161207443) (lf 125354526933016) (lf 14161207443) (lf 14161207443)) (node (lf 7449485359) (lf 126456320278586) (lf 7449485359) (lf 7449485359)) (node (lf 14698569923) (lf 107761535320076) (lf 14698569923) (lf 14698569923)) (lf 14093884496544902398014)) (node (node (lf 10805780617) (lf 94569274638376) (lf 10805780617) (lf 10805780617)) (node (lf 105015642841239) (lf 131956697071716) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825498701911) (lf 122056528871456) (lf 69825498701911) (lf 69825498701911)) (lf 3522869)) (node (node (lf 10625756950164884652056) (lf 8412553061706957799468) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 15235326147) (lf 8855473100950141190230) (lf 15235326147) (lf 15235326147)) (lf 125909249589412) (lf 3506545))))) (node (node (node (node (node (lf 286725) (lf 3506547) (lf 286725) (lf 286725)) (node (lf 123705863954585) (lf 116559775957036) (lf 123705863954585) (lf 123705863954585)) (node (lf 15235375299) (lf 1144031961552978006) (lf 15235375299) (lf 15235375299)) (lf 13208400242012121219142)) (node (node (lf 81000833945388945089052676) (lf 13691347020) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 100617059360931) (lf 954862085102796852) (lf 100617059360931) (lf 100617059360931)) (node (lf 114362968260804) (lf 7674512142180183867400) (lf 114362968260804) (lf 114362968260804)) (lf 1657386792527724592)) (node (node (lf 29139004497941) (lf 7822338305145354944536) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449600047) (lf 8412634134196832010298) (lf 7449600047) (lf 7449600047)) (node (lf 1531287650685304900) (lf 7010438369321756573716) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 140203773386943)) (node (node (lf 85231410240267290920763402) (lf 774711502937882664) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 135801968320663) (lf 139653412798566) (lf 135801968320663) (lf 135801968320663)) (node (lf 69825364451359) (lf 93469494558756) (lf 69825364451359) (lf 69825364451359)) (lf 3440955))) (node (node (node (lf 7158066364012550996100) (lf 3506557) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11476967587) (lf 8043735273822407524396) (lf 11476967587) (lf 11476967587)) (node (lf 1026932878448541828) (lf 9371981940512506298464) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 16040878283)) (node (node (lf 1187975) (lf 1138808) (lf 1187975) (lf 1187975)) (node (lf 26940786647049) (lf 1144013269855305780) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893198023) (lf 90169080578056) (lf 13893198023) (lf 13893198023)) (lf 811091)) (node (node (lf 117108525670533) (lf 8264898035527627112476) (lf 117108525670533) (lf 117108525670533)) (node (lf 91882494582086001678942224) (lf 1026922977675739194) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14967038163) (lf 90169885884436) (lf 14967038163) (lf 14967038163)) (lf 3244301)) (node (node (lf 18143888236557) (lf 125355600674856) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120508441) (lf 981896877006602316) (lf 8120508441) (lf 8120508441)) (node (lf 140202699612319) (lf 7231979452087373643814) (lf 140202699612319) (lf 140202699612319)) (lf 3490125))) (node (node (node (lf 13221798021) (lf 10201686040) (lf 13221798021) (lf 13221798021)) (node (lf 55528894275589) (lf 1008900882584829996) (lf 55528894275589) (lf 55528894275589)) (node (lf 8486466157489704943750) (lf 738667312957390860) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 62129856897103)) (node (node (lf 2214731789) (lf 6715371531134182948888) (lf 2214731789) (lf 2214731789)) (node (lf 11745468587) (lf 139650191573046) (lf 11745468587) (lf 11745468587)) (node (lf 132505178595533) (lf 122054918258696) (lf 132505178595533) (lf 132505178595533)) (lf 8523817079)) (node (node (lf 100615985504407) (lf 102265050841116) (lf 100615985504407) (lf 100615985504407)) (node (lf 3959857203) (lf 117661971955796) (lf 3959857203) (lf 3959857203)) (node (lf 15101239449) (lf 107762206408726) (lf 15101239449) (lf 15101239449)) (lf 3375389)) (node (node (lf 6375612447) (lf 8855419032465845207080) (lf 6375612447) (lf 6375612447)) (node (lf 1532077) (lf 8486466160781729382484) (lf 1532077) (lf 1532077)) (node (lf 15101321377) (lf 104465416306736) (lf 15101321377) (lf 15101321377)) (lf 3277151))) (node (node (node (lf 684626317392527492) (lf 12080701492) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 6641602578041397330052) (lf 112162266251316) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14698520779) (lf 12751691838) (lf 14698520779) (lf 14698520779)) (lf 140203907735727)) (node (node (lf 7674638256168252833928) (lf 100065759117336) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11611234469) (lf 9371972910223507357750) (lf 11611234469) (lf 11611234469)) (node (lf 5704933395) (lf 7305631306099873546252) (lf 5704933395) (lf 5704933395)) (lf 1144050110474928310)) (node (node (lf 2214797333) (lf 954848890963263516) (lf 2214797333) (lf 2214797333)) (node (lf 11363716796102272647188) (lf 125358956118106) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122060489244874) (lf 90170691190816) (lf 122060489244874) (lf 122060489244874)) (lf 3195179)) (node (node (lf 8191210140627843104918) (lf 810742498980167724) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 140200551833775) (lf 8412697199984778100822) (lf 140200551833775) (lf 140200551833775)) (node (lf 59930162520101) (lf 114362363281476) (lf 59930162520101) (lf 59930162520101)) (lf 3424615)))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 1204357) (lf 1204357)) (node (lf 123705863905425) (lf 125355869110316) (lf 123705863905425) (lf 123705863905425)) (node (lf 6778626117) (lf 9371954915616207143002) (lf 6778626117) (lf 6778626117)) (lf 131407143526599)) (node (node (lf 112711552868493) (lf 14362435670) (lf 112711552868493) (lf 112711552868493)) (node (lf 8486285992611741450374) (lf 8412697181293080428596) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114362968211596) (lf 7674521149379438624776) (lf 114362968211596) (lf 114362968211596)) (lf 132507124760752)) (node (node (lf 83418980732527781374738436) (lf 918817894920978456) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040468655) (lf 8043735281518988918842) (lf 16040468655) (lf 16040468655)) (node (lf 14295916741) (lf 6125012668180596998164) (lf 14295916741) (lf 14295916741)) (lf 140203706269886)) (node (node (lf 120409073885339) (lf 6863008542915004121128) (lf 120409073885339) (lf 120409073885339)) (node (lf 1107986125593821334) (lf 8043735291414593568844) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123710025195727) (lf 96768029491236) (lf 123710025195727) (lf 123710025195727)) (lf 3277119))) (node (node (node (lf 2483134469) (lf 3408255) (lf 2483134469) (lf 2483134469)) (node (lf 12013854883) (lf 8412679162496524402732) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 8855473108646722584676) (lf 1630279) (lf 1630279)) (lf 15973761194)) (node (node (lf 1302667) (lf 116557561659476) (lf 1302667) (lf 1302667)) (node (lf 92919941079177) (lf 8043618185729653817398) (lf 92919941079177) (lf 92919941079177)) (node (lf 16040714439) (lf 7231916385199915925512) (lf 16040714439) (lf 16040714439)) (lf 2023651)) (node (node (lf 7822122132367603810436) (lf 6715389547731715719196) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 97318390276241) (lf 1080966173204283450) (lf 97318390276241) (lf 97318390276241)) (node (lf 16577716439) (lf 107762072190996) (lf 16577716439) (lf 16577716439)) (lf 3244303)) (node (node (lf 1279039888305635340) (lf 139649252048936) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 34638576050203) (lf 1008918474770874444) (lf 34638576050203) (lf 34638576050203)) (node (lf 8265145767599913156766) (lf 8191246172719034187814) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3473749))) (node (node (node (lf 319495) (lf 10470121500) (lf 319495) (lf 319495)) (node (lf 125905424130211) (lf 9371972904725949218860) (lf 125905424130211) (lf 125905424130211)) (node (lf 5436383241) (lf 9396199436) (lf 5436383241) (lf 5436383241)) (lf 69826438291535)) (node (node (lf 5436088337) (lf 756688308335345688) (lf 5436088337) (lf 5436088337)) (node (lf 12550791339) (lf 8855355989767643299894) (lf 12550791339) (lf 12550791339)) (node (lf 132505178579089) (lf 81373255860236) (lf 132505178579089) (lf 132505178579089)) (lf 8523800679)) (node (node (lf 118209782210711) (lf 116558702215196) (lf 118209782210711) (lf 118209782210711)) (node (lf 12148170915) (lf 126458065109076) (lf 12148170915) (lf 12148170915)) (node (lf 14363033752) (lf 6125039693076896153626) (lf 14363033752) (lf 14363033752)) (lf 3490077)) (node (node (lf 6375596055) (lf 1008898683561574440) (lf 6375596055) (lf 6375596055)) (node (lf 1417373) (lf 981901275053113428) (lf 1417373) (lf 1417373)) (node (lf 1859683) (lf 8781587024572645507120) (lf 1859683) (lf 1859683)) (lf 3440993))) (node (node (node (lf 106507) (lf 12214255623) (lf 106507) (lf 106507)) (node (lf 8412526040113556504708) (lf 123157382692916) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8043708269824413548682) (lf 936857581996605510) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 17114718415)) (node (node (lf 1812127763) (lf 9371765728147973521432) (lf 1812127763) (lf 1812127763)) (node (lf 97318390243469) (lf 1144014369366933558) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430150867) (lf 93467883945996) (lf 14430150867) (lf 14430150867)) (lf 1007675)) (node (node (lf 84122774184073) (lf 8855464061865049227292) (lf 84122774184073) (lf 84122774184073)) (node (lf 99517749035156) (lf 139652607492186) (lf 99517749035156) (lf 99517749035156)) (node (lf 999919527894007962) (lf 7674701306558673305632) (lf 999919527894007962) (lf 999919527894007962)) (lf 3457325)) (node (node (lf 53328528793625) (lf 7822239236948668891180) (lf 53328528793625) (lf 53328528793625)) (node (lf 1144019321196298398) (lf 8412724221582542372950) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 13134604257418382426148) (lf 130855037943876) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3309935)))) (node (node (node (node (lf 1335431) (lf 3539321) (lf 1335431) (lf 1335431)) (node (lf 1008894837821505680) (lf 139649520484396) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 125907840311491) (lf 9371981937213971415130) (lf 125907840311491) (lf 125907840311491)) (lf 131407143297191)) (node (node (lf 6346382602072256233604) (lf 15301927012) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1384489) (lf 1008905280631341108) (lf 1384489) (lf 1384489)) (node (lf 7449731147) (lf 7010483398720960593928) (lf 7449731147) (lf 7449731147)) (lf 958547)) (node (node (lf 117108257235091) (lf 1026904285978066968) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819226791) (lf 9371900854828492554298) (lf 12819226791) (lf 12819226791)) (node (lf 117112082825364) (lf 84672327663636) (lf 117112082825364) (lf 117112082825364)) (lf 3482023)) (node (node (lf 120409073868947) (lf 102265856147496) (lf 120409073868947) (lf 120409073868947)) (node (lf 3691421721) (lf 9371900864724097204300) (lf 3691421721) (lf 3691421721)) (node (lf 140202833862871) (lf 107763145932836) (lf 140202833862871) (lf 140202833862871)) (lf 3424585))) (node (node (node (lf 10000343173) (lf 702645114081869848) (lf 10000343173) (lf 10000343173)) (node (lf 8338730055520019054755) (lf 9371909854331165917228) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118211393151171) (lf 9372026978707803340900) (lf 118211393151171) (lf 118211393151171)) (lf 7584194661)) (node (node (lf 1433735) (lf 1144037459983581280) (lf 1433735) (lf 1433735)) (node (lf 96768366002340) (lf 116560447045686) (lf 96768366002340) (lf 96768366002340)) (node (lf 7583965263) (lf 7231979435594699227144) (lf 7583965263) (lf 7583965263)) (lf 1859763)) (node (node (lf 7822230220957885309060) (lf 8412490002516081475612) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 797232803100295312) (lf 117661435084876) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16577650839) (lf 7010483406417541988374) (lf 16577650839) (lf 16577650839)) (lf 3195157)) (node (node (lf 10537361557) (lf 918826691014000680) (lf 10537361557) (lf 10537361557)) (node (lf 12819325099) (lf 9371972922318135263308) (lf 12819325099) (lf 12819325099)) (node (lf 9371950412022486253726) (lf 8191147095726255112234) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3408215))) (node (node (node (lf 1368199) (lf 11275395112) (lf 1368199) (lf 1368199)) (node (lf 95119098552453) (lf 1144008871808794668) (lf 95119098552453) (lf 95119098552453)) (node (lf 180325276221448) (lf 855771898385514528) (lf 180325276221448) (lf 180325276221448)) (lf 16175194343)) (node (node (lf 11879456909) (lf 94568200896536) (lf 11879456909) (lf 11879456909)) (node (lf 26941055131685) (lf 954863184614424630) (lf 26941055131685) (lf 26941055131685)) (node (lf 1080978823360118928) (lf 7010456379322219577356) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 7986798647)) (node (node (lf 7896026205551489900678) (lf 125354795368476) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12282388627) (lf 119861129461846) (lf 12282388627) (lf 12282388627)) (node (lf 12765696389844703002698) (lf 90170288537626) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3244321)) (node (node (lf 12819112095) (lf 1035920281325846568) (lf 12819112095) (lf 12819112095)) (node (lf 69823216705591) (lf 8855464092651374805076) (lf 69823216705591) (lf 69823216705591)) (node (lf 15369789635) (lf 107764890763326) (lf 15369789635) (lf 15369789635)) (lf 3375461))) (node (node (node (lf 1155211) (lf 12483354682) (lf 1155211) (lf 1155211)) (node (lf 88858040197222780681601030) (lf 12080578612) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388872717) (lf 999913474338046032) (lf 44535388872717) (lf 44535388872717)) (lf 9372026984762097385646)) (node (node (lf 14161191059) (lf 117657945423896) (lf 14161191059) (lf 14161191059)) (node (lf 3288719403) (lf 119859250413626) (lf 3288719403) (lf 3288719403)) (node (lf 14698602707) (lf 7231979437793722482700) (lf 14698602707) (lf 14698602707)) (lf 69826438225983)) (node (node (lf 88520954912905) (lf 1080949680529866780) (lf 88520954912905) (lf 88520954912905)) (node (lf 3691307031) (lf 15033368672) (lf 3691307031) (lf 3691307031)) (node (lf 69825498701915) (lf 108862389141536) (lf 69825498701915) (lf 69825498701915)) (lf 3391797)) (node (node (lf 53328528744465) (lf 819749698234925100) (lf 53328528744465) (lf 53328528744465)) (node (lf 13356277955) (lf 8855464093750886432854) (lf 13356277955) (lf 13356277955)) (node (lf 125909316706469) (lf 122059750096976) (lf 125909316706469) (lf 125909316706469)) (lf 3441009)))) (node (node (node (node (lf 1597579) (lf 3391869) (lf 1597579) (lf 1597579)) (node (lf 2617548835) (lf 8412634126500250615852) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311429) (lf 8855464099248444571744) (lf 125907840311429) (lf 125907840311429)) (lf 1071983720075411622)) (node (node (lf 7527046286980775231620) (lf 16107233392) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288670247) (lf 8855473082258443518004) (lf 3288670247) (lf 3288670247)) (node (lf 14027448523) (lf 6493992579054663139336) (lf 14027448523) (lf 14027448523)) (lf 974899)) (node (node (lf 117108525703317) (lf 1143997876692516888) (lf 117108525703317) (lf 117108525703317)) (node (lf 62125695688749) (lf 9371927876426256826426) (lf 62125695688749) (lf 62125695688749)) (node (lf 12618104422856248672278) (lf 7305631310497920057364) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3227913)) (node (node (lf 8043618171440365453450) (lf 116559507521576) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8120623129) (lf 8855401037858544992332) (lf 8120623129) (lf 8120623129)) (node (lf 122610245099727) (lf 114360215797796) (lf 122610245099727) (lf 122610245099727)) (lf 3293515))) (node (node (node (lf 11074117765) (lf 819738704393715736) (lf 11074117765) (lf 11074117765)) (node (lf 29140078370853) (lf 9371927868729675431980) (lf 29140078370853) (lf 29140078370853)) (node (lf 963883583311200390) (lf 1144040757646000230) (lf 963883583311200390) (lf 963883583311200390)) (lf 7315693613)) (node (node (lf 1695919) (lf 6198808653873847435288) (lf 1695919) (lf 1695919)) (node (lf 96768365985928) (lf 125356540198966) (lf 96768365985928) (lf 96768365985928)) (node (lf 7584096337) (lf 107761266884616) (lf 7584096337) (lf 7584096337)) (lf 958565)) (node (node (lf 84023517438318590189256710) (lf 98966515908636) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1080961229026295952) (lf 126457528238156) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 9076798001593970114710) (lf 91269531746326) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3227927)) (node (node (lf 720662262378037388) (lf 8486466136592473571368) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 105015911276699) (lf 9372026965513663807564) (lf 105015911276699) (lf 105015911276699)) (node (lf 193520556818464) (lf 107763548586026) (lf 193520556818464) (lf 193520556818464)) (lf 3391835))) (node (node (node (lf 92918464454789) (lf 11543863340) (lf 92918464454789) (lf 92918464454789)) (node (lf 125905424130181) (lf 102266661453876) (lf 125905424130181) (lf 125905424130181)) (node (lf 120410416455883) (lf 792724801734443046) (lf 120410416455883) (lf 120410416455883)) (lf 140203907735783)) (node (node (lf 14026940553) (lf 8855211858086892765208) (lf 14026940553) (lf 14026940553)) (node (lf 11068532857727317475340) (lf 9371909859828724056118) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1728595) (lf 84671790792716) (lf 1728595) (lf 1728595)) (lf 17114783927)) (node (node (lf 1677910037) (lf 139648446742556) (lf 1677910037) (lf 1677910037)) (node (lf 1482805) (lf 131955757547606) (lf 1482805) (lf 1482805)) (node (lf 104576584825607806998102042) (lf 7231979445490303877146) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3211559)) (node (node (lf 14966579355) (lf 7527082324569524437036) (lf 14966579355) (lf 14966579355)) (node (lf 105015911309471) (lf 1035944470581657684) (lf 105015911309471) (lf 105015911309471)) (node (lf 15504007331) (lf 114361960628286) (lf 15504007331) (lf 15504007331)) (lf 3506533))) (node (node (node (lf 1155085) (lf 102263910498362) (lf 1155085) (lf 1155085)) (node (lf 127004935774371) (lf 8855355988668131672116) (lf 127004935774371) (lf 127004935774371)) (node (lf 12249124497688531337228) (lf 5903588682303826657288) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 1657386792662171728)) (node (node (lf 12013756563) (lf 126454038577176) (lf 12013756563) (lf 12013756563)) (node (lf 3154468903) (lf 12483231802) (lf 3154468903) (lf 3154468903)) (node (lf 14698569875) (lf 108861046964236) (lf 14698569875) (lf 14698569875)) (lf 14093884496544365527102)) (node (node (lf 720660063086346376) (lf 7527046293573482151976) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 100617327796375) (lf 15301804132) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332690001951) (lf 130852622024736) (lf 53332690001951) (lf 53332690001951)) (lf 3178809)) (node (node (lf 10625756950164884619280) (lf 8855274919476792344620) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13624729795) (lf 1035945570093285462) (lf 13624729795) (lf 13624729795)) (lf 15369535652) (lf 3359091))))) (node (node (node (node (node (lf 286739) (lf 3252619) (lf 286739) (lf 286739)) (node (lf 88521223381137) (lf 117659287601196) (lf 88521223381137) (lf 88521223381137)) (node (lf 8338874188302428700867) (lf 8412724223781565628506) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 13208400242012121219110)) (node (node (lf 81000834017446539126980612) (lf 14228185172) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 127005875298467) (lf 9371900851529957670964) (lf 127005875298467) (lf 127005875298467)) (node (lf 936861435992506508) (lf 81372987424776) (lf 936861435992506508) (lf 936861435992506508)) (lf 132507191877809)) (node (node (lf 46731190542357) (lf 8265060162915189489688) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702699) (lf 8855355991966666555450) (lf 11879702699) (lf 11879702699)) (node (lf 1531287650685304852) (lf 7305586274501646270484) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 140204243271902)) (node (node (lf 87421711769747) (lf 98967321215016) (lf 87421711769747) (lf 87421711769747)) (node (lf 855784546461073558) (lf 16107110512) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 69825364418591) (lf 7010555471708161441828) (lf 69825364418591) (lf 69825364418591)) (lf 3506491))) (node (node (node (lf 872488965) (lf 3539325) (lf 872488965) (lf 872488965)) (node (lf 12013838499) (lf 8412670155297269645356) (lf 12013838499) (lf 12013838499)) (node (lf 1026937276495052932) (lf 1080987063925211232) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16040878251)) (node (node (lf 1302673) (lf 17046757502) (lf 1302673) (lf 1302673)) (node (lf 2751766537) (lf 102266795671606) (lf 2751766537) (lf 2751766537)) (node (lf 14966972619) (lf 91268592222216) (lf 14966972619) (lf 14966972619)) (lf 811059)) (node (node (lf 117110136348821) (lf 8412471988117571960860) (lf 117110136348821) (lf 117110136348821)) (node (lf 97318524526761) (lf 9371972912422530613306) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430134471) (lf 96766955749396) (lf 14430134471) (lf 14430134471)) (lf 3293453)) (node (node (lf 15944730714125) (lf 126455112319016) (lf 15944730714125) (lf 15944730714125)) (node (lf 1405152774043533336) (lf 9371927886321861476428) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 140202699579599) (lf 104464745218086) (lf 140202699579599) (lf 140202699579599)) (lf 3375445))) (node (node (node (lf 7231862348606289805445) (lf 981868290979348504) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88255274378863047984037892) (lf 9371954890327439704108) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436399685) (lf 855760903269236748) (lf 5436399685) (lf 5436399685)) (lf 62129856897071)) (node (node (lf 3288473613) (lf 6862945483724127797272) (lf 3288473613) (lf 3288473613)) (node (lf 11611234467) (lf 7822338321638029361206) (lf 11611234467) (lf 11611234467)) (node (lf 132506252353743) (lf 6124985642184786214924) (lf 132506252353743) (lf 132506252353743)) (lf 8121147495)) (node (node (lf 118209782161559) (lf 837755300651417628) (lf 118209782161559) (lf 118209782161559)) (node (lf 3959873587) (lf 119860995244116) (lf 3959873587) (lf 3959873587)) (node (lf 15034138836) (lf 108861718052886) (lf 15034138836) (lf 15034138836)) (lf 3391773)) (node (node (lf 2080595991) (lf 981877085797302312) (lf 2080595991) (lf 2080595991)) (node (lf 1532061) (lf 963886876543598676) (lf 1532061) (lf 1532061)) (node (lf 123710025113761) (lf 7305793455477668479024) (lf 123710025113761) (lf 123710025113761)) (lf 3318163))) (node (node (node (lf 756683911430455428) (lf 12080021515) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8412526040113757855906) (lf 116560312827956) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13893198019) (lf 891820486613844036) (lf 13893198019) (lf 13893198019)) (lf 17114718439)) (node (node (lf 1204243) (lf 8412535036313332006936) (lf 1204243) (lf 1204243)) (node (lf 95119232770189) (lf 1035927977907241014) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107619411) (lf 87970325725196) (lf 6107619411) (lf 6107619411)) (lf 206716307161204)) (node (node (lf 1677893641) (lf 8043744272225569259548) (lf 1677893641) (lf 1677893641)) (node (lf 12148170917) (lf 126458467762266) (lf 12148170917) (lf 12148170917)) (node (lf 122060489244826) (lf 7231916398394055458848) (lf 122060489244826) (lf 122060489244826)) (lf 3244331)) (node (node (lf 1318945) (lf 9371756731943835041836) (lf 1318945) (lf 1318945)) (node (lf 140200551833759) (lf 8855419057754612645974) (lf 140200551833759) (lf 140200551833759)) (node (lf 55531981545509) (lf 8781587035567761784900) (lf 55531981545509) (lf 55531981545509)) (lf 3457383)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (node (lf 725166411895472272) (lf 126455380754476) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 6778691653) (lf 8855464095949909688410) (lf 6778691653) (lf 6778691653)) (lf 131407143526567)) (node (node (lf 112710479093893) (lf 14630871130) (lf 112710479093893) (lf 112710479093893)) (node (lf 8486322021408760414342) (lf 8486484157588052852788) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6376005711) (lf 8191029983444245594120) (lf 6376005711) (lf 6376005711)) (lf 132507124760752)) (node (node (lf 83418980840614172431630340) (lf 954846691940007960) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11745452199) (lf 8412670162993851039802) (lf 11745452199) (lf 11745452199)) (node (lf 14295916693) (lf 7010456383720266088468) (lf 14295916693) (lf 14295916693)) (lf 1148553160883421374)) (node (node (lf 102815008776339) (lf 100066832859176) (lf 102815008776339) (lf 102815008776339)) (node (lf 1107989974220062870) (lf 8412670172889455689804) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 140202833862875) (lf 7231979450987862016036) (lf 140202833862875) (lf 140202833862875)) (lf 3350935))) (node (node (node (lf 4630683653) (lf 3441023) (lf 4630683653) (lf 4630683653)) (node (lf 15235080355) (lf 8486466138791496826924) (lf 15235080355) (lf 15235080355)) (node (lf 5839052867) (lf 1035953266674679908) (lf 5839052867) (lf 5839052867)) (lf 15973564586)) (node (node (lf 1433739) (lf 1008926172627337306) (lf 1433739) (lf 1433739)) (node (lf 97318121824393) (lf 8412553067204515938358) (lf 97318121824393) (lf 97318121824393)) (node (lf 16040845519) (lf 7305703361494888349704) (lf 16040845519) (lf 16040845519)) (lf 2023635)) (node (node (lf 7822230220957885309074) (lf 94568469331996) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 132503030833321) (lf 9372026955618059157562) (lf 132503030833321) (lf 132503030833321)) (node (lf 14967038103) (lf 8191246162823429537812) (lf 14967038103) (lf 14967038103)) (lf 3260687)) (node (node (lf 1279038238836817932) (lf 7822338313941447966760) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11585104751532957909034) (lf 8486529206778466173004) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9371954918371161194654) (lf 108862791794726) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3490133))) (node (node (node (lf 581639) (lf 963856091493089308) (lf 581639) (lf 581639)) (node (lf 125905692565667) (lf 1035922480349102124) (lf 125905692565667) (lf 125905692565667)) (node (lf 180325276237892) (lf 9933119508) (lf 180325276237892) (lf 180325276237892)) (lf 69826438291503)) (node (node (lf 5436219409) (lf 9371702677753190219800) (lf 5436219409) (lf 5436219409)) (node (lf 12550758563) (lf 918834387595395126) (lf 12550758563) (lf 12550758563)) (node (lf 132506252353681) (lf 5682272791614206427148) (lf 132506252353681) (lf 132506252353681)) (lf 8523800663)) (node (node (lf 6715326495144419672198) (lf 117658213859356) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12148170899) (lf 131955623329876) (lf 12148170899) (lf 12148170899)) (node (lf 15034138776) (lf 7010483408616565243930) (lf 15034138776) (lf 15034138776)) (lf 3522845)) (node (node (lf 6375858207) (lf 8855464068462118993960) (lf 6375858207) (lf 6375858207)) (node (lf 102266662387868) (lf 9371927890719907987540) (lf 102266662387868) (lf 102266662387868)) (node (lf 6913040483) (lf 122057602613296) (lf 6913040483) (lf 6913040483)) (lf 3490145))) (node (node (node (lf 221195) (lf 12214919222) (lf 221195) (lf 221195)) (node (lf 8412526040113757855876) (lf 125356405981236) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1679437) (lf 936857582399258694) (lf 1679437) (lf 1679437)) (lf 17114718383)) (node (node (lf 10134659219) (lf 102264782405656) (lf 10134659219) (lf 10134659219)) (node (lf 11879686285) (lf 112162668904506) (lf 11879686285) (lf 11879686285)) (node (lf 14698586323) (lf 7010555458514021908492) (lf 14698586323) (lf 14698586323)) (lf 1007725)) (node (node (lf 10268893333) (lf 1026906485001322524) (lf 10268893333) (lf 10268893333)) (node (lf 1499191) (lf 125359358771296) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 104464342564896) (lf 1826911) (lf 1826911)) (lf 3178801)) (node (node (lf 18143888220177) (lf 8043600165833586163756) (lf 18143888220177) (lf 18143888220177)) (node (lf 1144019321196232862) (lf 8855446079352376918102) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 13134604253569890156580) (lf 114362497499206) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3342703)))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (node (lf 1008894837821472912) (lf 7822338316140471222316) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 125908377182403) (lf 1080983765390327898) (lf 125908377182403) (lf 125908377182403)) (lf 135805189808295)) (node (node (lf 7526974222789667537028) (lf 15301959780) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26940786663461) (lf 8855464075059188760628) (lf 26940786663461) (lf 26940786663461)) (node (lf 6375989319) (lf 8191075019440519381000) (lf 6375989319) (lf 6375989319)) (lf 1007735)) (node (node (lf 117108525670547) (lf 1035911485232824344) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040452263) (lf 963872582892437562) (lf 16040452263) (lf 16040452263)) (node (lf 1761367) (lf 6125039689778361270292) (lf 1761367) (lf 1761367)) (lf 3514795)) (node (node (lf 6862900449933387776138) (lf 837761897721184296) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8120623157) (lf 8043744298613848326220) (lf 8120623157) (lf 8120623157)) (node (lf 123710025162911) (lf 8191246171619522560036) (lf 123710025162911) (lf 123710025162911)) (lf 3457353))) (node (node (node (lf 11074084997) (lf 756688309610414104) (lf 11074084997) (lf 11074084997)) (node (lf 1351717) (lf 8412697176895033917484) (lf 1351717) (lf 1351717)) (node (lf 127007486173379) (lf 1144039658134372452) (lf 127007486173379) (lf 127007486173379)) (lf 7584194637)) (node (node (lf 1695879) (lf 1080989264223535204) (lf 1695879) (lf 1695879)) (node (lf 792726454291169416) (lf 117659958689846) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 6510223437) (lf 7305766411889671651336) (lf 6510223437) (lf 6510223437)) (lf 1728691)) (node (node (lf 1237015) (lf 8855211860285916020764) (lf 1237015) (lf 1237015)) (node (lf 1080961229026328744) (lf 119860458373196) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 122609976631447) (lf 8191075027137100775446) (lf 122609976631447) (lf 122609976631447)) (lf 3227925)) (node (node (lf 10537361549) (lf 8412670153098246389800) (lf 10537361549) (lf 10537361549)) (node (lf 12819325083) (lf 8855473095452583051340) (lf 12819325083) (lf 12819325083)) (node (lf 1843297) (lf 96768432144426) (lf 1843297) (lf 1843297)) (lf 3424599))) (node (node (node (lf 1630343) (lf 11274616843) (lf 1630343) (lf 1630343)) (node (lf 125905692598437) (lf 100067638165556) (lf 125905692598437) (lf 125905692598437)) (node (lf 1663051) (lf 936836691275677728) (lf 1663051) (lf 1663051)) (lf 17114734831)) (node (node (lf 14026940557) (lf 8043555118842196099096) (lf 14026940557) (lf 14026940557)) (node (lf 26941055131661) (lf 9371900852629469298742) (lf 26941055131661) (lf 26941055131661)) (node (lf 8855446076609906966672) (lf 7231817308207136849932) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 7986667575)) (node (node (lf 7896026205551422750854) (lf 126454307012636) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12550824099) (lf 123159664394326) (lf 12550824099) (lf 12550824099)) (node (lf 12765696389844703002650) (lf 6494001596149522546714) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3277089)) (node (node (lf 14966595743) (lf 1080956277599633448) (lf 14966595743) (lf 14966595743)) (node (lf 69823216705583) (lf 1026937271326900308) (lf 69823216705583) (lf 69823216705583)) (node (lf 15369789603) (lf 7674737351848366751806) (lf 15369789603) (lf 15369789603)) (lf 3391845))) (node (node (node (lf 1269899) (lf 12483387450) (lf 1269899) (lf 1269899)) (node (lf 88859811084653856798556166) (lf 139650057355316) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12249124497688531386436) (lf 13959651408) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 1974385)) (node (node (lf 10403111059) (lf 119856968712216) (lf 10403111059) (lf 10403111059)) (node (lf 3288719399) (lf 123157785346106) (lf 3288719399) (lf 3288719399)) (node (lf 14430134467) (lf 7674701295563557027852) (lf 14430134467) (lf 14430134467)) (lf 14093884496544902529118)) (node (node (lf 10805780629) (lf 9372026939125384740892) (lf 10805780629) (lf 10805780629)) (node (lf 34638307581975) (lf 139653010145376) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690034719) (lf 111061412429856) (lf 53332690034719) (lf 53332690034719)) (lf 3424565)) (node (node (lf 10625473221738958618640) (lf 102266124582956) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 13624713411) (lf 1026938370838528086) (lf 13624713411) (lf 13624713411)) (node (lf 15369781444) (lf 130856782774366) (lf 15369781444) (lf 15369781444)) (lf 3457393)))) (node (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (node (lf 2885984291) (lf 8855355984270085161004) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182341) (lf 1026943868396666976) (lf 125908377182341) (lf 125908377182341)) (lf 1108012517094375590)) (node (node (lf 253969) (lf 983047) (lf 253969) (lf 253969)) (node (lf 26940786663433) (lf 1035926878395613236) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027448519) (lf 7231862342004387381256) (lf 14027448519) (lf 14027448519)) (lf 1007715)) (node (node (lf 99516071190661) (lf 92369446043676) (lf 99516071190661) (lf 99516071190661)) (node (lf 62125695672361) (lf 1008908579166224442) (lf 62125695672361) (lf 62125695672361)) (node (lf 12618104419007622332438) (lf 87970862596116) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3293449)) (node (node (lf 8043618172539877081226) (lf 117659019165736) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 3557105689) (lf 963882478497087564) (lf 3557105689) (lf 3557105689)) (node (lf 140202699612375) (lf 8781587017975575740452) (lf 140202699612375) (lf 140202699612375)) (lf 3342667))) (node (node (node (lf 13221601413) (lf 837753102903230488) (lf 13221601413) (lf 13221601413)) (node (lf 55528357437477) (lf 8412724198492798189612) (lf 55528357437477) (lf 55528357437477)) (node (lf 1035941177349128326) (lf 1144046255204139120) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 7315497005)) (node (node (lf 7600842271574581133446) (lf 6346382606463792283672) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1400875) (lf 126456051843126) (lf 1400875) (lf 1400875)) (node (lf 6510223377) (lf 8191246156226359771144) (lf 6510223377) (lf 6510223377)) (lf 958549)) (node (node (lf 87421443301523) (lf 810733702887145500) (lf 87421443301523) (lf 87421443301523)) (node (lf 1080961228892078224) (lf 131955086458956) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 15101255893) (lf 96767089967126) (lf 15101255893) (lf 15101255893)) (lf 3277079)) (node (node (lf 1302559) (lf 8855401018067335692328) (lf 1302559) (lf 1302559)) (node (lf 105015911211163) (lf 1144026463994839116) (lf 105015911211163) (lf 105015911211163)) (node (lf 1585320401457250336) (lf 122057199960106) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3440987))) (node (node (node (lf 92919001325701) (lf 1026915282369413164) (lf 92919001325701) (lf 92919001325701)) (node (lf 125906229502117) (lf 8043618184630142189620) (lf 125906229502117) (lf 125906229502117)) (node (lf 13893214411) (lf 11812118576) (lf 13893214411) (lf 13893214411)) (lf 132507192058063)) (node (node (lf 11879587985) (lf 9371720692151699734552) (lf 11879587985) (lf 11879587985)) (node (lf 11068532859376786243596) (lf 981884782378696758) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5839167571) (lf 6125039685380314759180) (lf 5839167571) (lf 5839167571)) (lf 16577781975)) (node (node (lf 18143619768329) (lf 8412634117704157593628) (lf 18143619768329) (lf 18143619768329)) (node (lf 3557187621) (lf 14362280022) (lf 3557187621) (lf 3557187621)) (node (lf 122610245066955) (lf 107762474844186) (lf 122610245066955) (lf 122610245066955)) (lf 3227943)) (node (node (lf 12819095703) (lf 7896017206044386557996) (lf 12819095703) (lf 12819095703)) (node (lf 140200551866551) (lf 9371981933915436531796) (lf 140200551866551) (lf 140200551866551)) (node (lf 1859779) (lf 122058542137406) (lf 1859779) (lf 1859779)) (lf 3539301))) (node (node (node (lf 42333143965709) (lf 1144016569262653498) (lf 42333143965709) (lf 42333143965709)) (node (lf 100617059377319) (lf 918833288083767348) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912724082885) (lf 5534689829625983565832) (lf 114912724082885) (lf 114912724082885)) (lf 1657386792662171696)) (node (node (lf 14161240211) (lf 131951596797976) (lf 14161240211) (lf 14161240211)) (node (lf 4228243499) (lf 139650460008506) (lf 4228243499) (lf 4228243499)) (node (lf 8043744303020015894674) (lf 114358605185036) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 140204310388959)) (node (node (lf 1269787) (lf 8412490009113151242280) (lf 1269787) (lf 1269787)) (node (lf 105015642742935) (lf 139653278580836) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825498701903) (lf 7305658340891777351716) (lf 69825498701903) (lf 69825498701903)) (lf 3227961)) (node (node (lf 10625756950164750401552) (lf 837764096744439852) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14161600707) (lf 9371981935014948159574) (lf 14161600707) (lf 14161600707)) (lf 1892455) (lf 3391859))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123705863938201) (lf 119858310889516) (lf 123705863938201) (lf 123705863938201)) (node (lf 1613893) (lf 8855446081551400173658) (lf 1613893) (lf 1613893)) (lf 13208400238163494748198)) (node (node (lf 112709673787525) (lf 14228217940) (lf 112709673787525) (lf 112709673787525)) (node (lf 127005875364007) (lf 8043744285419708792884) (lf 127005875364007) (lf 127005875364007)) (node (lf 114362968260748) (lf 5903633718300100444168) (lf 114362968260748) (lf 114362968260748)) (lf 16175186128)) (node (node (lf 46732801155093) (lf 8412634115505134338072) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702695) (lf 918836586618650682) (lf 11879702695) (lf 11879702695)) (node (lf 12544308434414017740820) (lf 7674521155976508391444) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 140204243271870)) (node (node (lf 120407194837147) (lf 8043591156435308150824) (lf 120407194837147) (lf 120407194837147)) (node (lf 1107989974220161190) (lf 139654083887216) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 105784551419033653416149022) (lf 7231916400593078714404) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3522875))) (node (node (node (lf 2483101701) (lf 3359103) (lf 2483101701) (lf 2483101701)) (node (lf 15235063971) (lf 8855392013067104190508) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172895966150788) (lf 9372026976508780085344) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16040681643)) (node (node (lf 1433745) (lf 17046790270) (lf 1433745) (lf 1433745)) (node (lf 3288670217) (lf 7527109351664846848054) (lf 3288670217) (lf 3288670217)) (node (lf 16040714443) (lf 93467615510536) (lf 16040714443) (lf 16040714443)) (lf 679987)) (node (node (lf 117110136283269) (lf 8855193845887406506012) (lf 117110136283269) (lf 117110136283269)) (node (lf 132503030849709) (lf 1035930176930496570) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430134423) (lf 7674701299961603538964) (lf 14430134423) (lf 14430134423)) (lf 3162383)) (node (node (lf 18143888187405) (lf 131952670539816) (lf 18143888187405) (lf 18143888187405)) (node (lf 1405189058061467672) (lf 8412724216084984234060) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 140202699579551) (lf 7305793449980110340134) (lf 140202699579551) (lf 140202699579551)) (lf 3391829))) (node (node (node (lf 73735) (lf 1008889888743620632) (lf 73735) (lf 73735)) (node (lf 95119098552483) (lf 8855464070661142249516) (lf 95119098552483) (lf 95119098552483)) (node (lf 4765294601) (lf 891789699885613068) (lf 4765294601) (lf 4765294601)) (lf 69826572574799)) (node (node (lf 2214731785) (lf 92369177608216) (lf 2214731785) (lf 2214731785)) (node (lf 12550774955) (lf 8412634131997808754742) (lf 12550774955) (lf 12550774955)) (node (lf 132506252353741) (lf 7010429357724455305228) (lf 132506252353741) (lf 132506252353741)) (lf 8121147479)) (node (node (lf 100615985488019) (lf 9371783744745506291740) (lf 100615985488019) (lf 100615985488019)) (node (lf 12282405043) (lf 123159530176596) (lf 12282405043) (lf 12282405043)) (node (lf 123159665344664) (lf 114359276273686) (lf 123159665344664) (lf 123159665344664)) (lf 3440925)) (node (node (lf 4228112411) (lf 8412724196293774934056) (lf 4228112411) (lf 4228112411)) (node (lf 1482925) (lf 9371909876321398472788) (lf 1482925) (lf 1482925)) (node (lf 15101206689) (lf 7674728336952530599984) (lf 15101206689) (lf 15101206689)) (lf 3375457))) (node (node (node (lf 756688309476966532) (lf 12080734260) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 8412490009117514285188) (lf 117659824472116) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14698537163) (lf 936856482887630916) (lf 14698537163) (lf 14698537163)) (lf 16040911055)) (node (node (lf 1543675923) (lf 8486322012608304431128) (lf 1543675923) (lf 1543675923)) (node (lf 11611234445) (lf 9371981917422762115126) (lf 11611234445) (lf 11611234445)) (node (lf 6107586627) (lf 7305649320498383061004) (lf 6107586627) (lf 6107586627)) (lf 1040507)) (node (node (lf 2214797321) (lf 963856090218020892) (lf 2214797321) (lf 2214797321)) (node (lf 12148170901) (lf 131956025983066) (lf 12148170901) (lf 12148170901)) (node (lf 122060489179290) (lf 96767761055776) (lf 122060489179290) (lf 122060489179290)) (lf 3260715)) (node (node (lf 18144022470681) (lf 100067101294636) (lf 18144022470681) (lf 18144022470681)) (node (lf 860289795624386718) (lf 981902374564741206) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 59930162274341) (lf 122058944790596) (lf 59930162274341) (lf 59930162274341)) (lf 3211631)))) (node (node (node (node (lf 1597573) (lf 3473785) (lf 1597573) (lf 1597573)) (node (lf 8264866511433774596240) (lf 131952938975276) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 55531042086981) (lf 1026940569861783642) (lf 55531042086981) (lf 55531042086981)) (lf 127008828350631)) (node (node (lf 112711552835717) (lf 15033491552) (lf 112711552835717) (lf 112711552835717)) (node (lf 8486322024707362447494) (lf 8855419039062914973748) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 7449747535) (lf 82472499068936) (lf 7449747535) (lf 7449747535)) (lf 16174940336)) (node (node (lf 86321931657363) (lf 8855446045267516456984) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819226795) (lf 8486457139288823463994) (lf 12819226795) (lf 12819226795)) (node (lf 117112149942421) (lf 7231817312605183361044) (lf 117112149942421) (lf 117112149942421)) (lf 3195139)) (node (node (lf 120407194820755) (lf 8486322021404397453352) (lf 120407194820755) (lf 120407194820755)) (node (lf 9076653868811560468630) (lf 8486457149184428113996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025195679) (lf 7674701308757696561188) (lf 123710025195679) (lf 123710025195679)) (lf 3547567))) (node (node (node (lf 4630814725) (lf 3473791) (lf 4630814725) (lf 4630814725)) (node (lf 12013887651) (lf 8855401020266358947884) (lf 12013887651) (lf 12013887651)) (node (lf 6912860231) (lf 9371981942711529554020) (lf 6912860231) (lf 6912860231)) (lf 15168258218)) (node (node (lf 1695883) (lf 119856096542810) (lf 1695883) (lf 1695883)) (node (lf 97318121808009) (lf 837769594302578742) (lf 97318121808009) (lf 97318121808009)) (node (lf 1712209) (lf 7674638242969750470664) (lf 1712209) (lf 1712209)) (lf 2023603)) (node (node (lf 7822230218758660702340) (lf 7895981168451274506268) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 132503030833297) (lf 1144016568390189114) (lf 132503030833297) (lf 132503030833297)) (node (lf 16577650887) (lf 108861583835156) (lf 16577650887) (lf 16577650887)) (lf 3293455)) (node (node (lf 1279039888305586188) (lf 8412634124301227360296) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 11585104751532957909018) (lf 8855464088253328293964) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9371954918371161129118) (lf 122056931524646) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3539285))) (node (node (node (lf 1122439) (lf 774711504212951080) (lf 1122439) (lf 1122439)) (node (lf 125906229436579) (lf 1080958476622889004) (lf 125906229436579) (lf 125906229436579)) (node (lf 180324605132808) (lf 936831193717538838) (lf 180324605132808) (lf 180324605132808)) (lf 13503521126143398363182)) (node (node (lf 9731940489) (lf 6715389545532692463640) (lf 9731940489) (lf 9731940489)) (node (lf 6862972516324592599178) (lf 9371864823832450269238) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1080987069898670284) (lf 82472767504396) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 8523800631)) (node (node (lf 7895918115861830975622) (lf 119857237147676) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12550856883) (lf 14228062292) (lf 12550856883) (lf 12550856883)) (node (lf 15034122392) (lf 7231844337501482516506) (lf 15034122392) (lf 15034122392)) (lf 3178785)) (node (node (lf 10805829787) (lf 1026913082071089192) (lf 10805829787) (lf 10805829787)) (node (lf 1564735) (lf 1008922872817385556) (lf 1564735) (lf 1564735)) (node (lf 15504023779) (lf 7305793463174249873470) (lf 15504023779) (lf 15504023779)) (lf 3514795))) (node (node (node (lf 352267) (lf 12214255627) (lf 352267) (lf 352267)) (node (lf 1368103) (lf 126455917625396) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 13288562758) (lf 44535388921869) (lf 44535388921869)) (lf 140203773452495)) (node (node (lf 10403094675) (lf 112160387203096) (lf 10403094675) (lf 10403094675)) (node (lf 11611185293) (lf 116560715481146) (lf 11611185293) (lf 11611185293)) (node (lf 14295916739) (lf 7674638245168773726220) (lf 14295916739) (lf 14295916739)) (lf 208915397509228)) (node (node (lf 10805780631) (lf 1035913684256079900) (lf 10805780631) (lf 10805780631)) (node (lf 4228309031) (lf 126458870415456) (lf 4228309031) (lf 4228309031)) (node (lf 53332690034775) (lf 107762877497376) (lf 53332690034775) (lf 53332690034775)) (lf 3260721)) (node (node (lf 53328528777241) (lf 8264961094718503436332) (lf 53328528777241) (lf 53328528777241)) (node (lf 1144019320927797406) (lf 1008923972329013334) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 107598678076771388835266596) (lf 8781587036667273412678) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3375473)))) (node (node (node (node (lf 1204363) (lf 3219847) (lf 1204363) (lf 1204363)) (node (lf 1008894837687255184) (lf 7896125292435443646508) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 125908377247941) (lf 9372026973210245202010) (lf 125908377247941) (lf 125908377247941)) (lf 1108016365720846534)) (node (node (lf 7527046280383705464964) (lf 15436144742) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 2751782949) (lf 1026919679140855860) (lf 2751782949) (lf 2751782949)) (node (lf 7449731143) (lf 87970057289736) (lf 7449731143) (lf 7449731143)) (lf 974947)) (node (node (lf 117110136283283) (lf 9371981900930087698456) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040583343) (lf 8412697184591615311930) (lf 16040583343) (lf 16040583343)) (node (lf 52232641372183) (lf 7010483405318030360596) (lf 52232641372183) (lf 52232641372183)) (lf 3383707)) (node (node (lf 8043492070650799079562) (lf 9371783751342576058408) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 3691323417) (lf 8265105227498765598796) (lf 3691323417) (lf 3691323417)) (node (lf 140202833862863) (lf 108862657576996) (lf 140202833862863) (lf 140202833862863)) (lf 3490121))) (node (node (node (lf 13221568645) (lf 774702708119928856) (lf 13221568645) (lf 13221568645)) (node (lf 29139809902627) (lf 8855419034664868462636) (lf 29139809902627) (lf 29139809902627)) (node (lf 127008023044291) (lf 1080990362460094566) (lf 127008023044291) (lf 127008023044291)) (lf 7584194605)) (node (node (lf 1433759) (lf 125353654681700) (lf 1433759) (lf 1433759)) (node (lf 92919873962120) (lf 119858981978166) (lf 92919873962120) (lf 92919873962120)) (node (lf 7583965261) (lf 7674701293364533772296) (lf 7583965261) (lf 7583965261)) (lf 135255098540210)) (node (node (lf 47832447000599) (lf 774704905868115996) (lf 47832447000599) (lf 47832447000599)) (node (lf 8855234388183685070992) (lf 123158993305676) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 118211661586583) (lf 87970996813846) (lf 118211661586583) (lf 118211661586583)) (lf 3162391)) (node (node (lf 10805813389) (lf 954855488033030184) (lf 10805813389) (lf 10805813389)) (node (lf 12550824107) (lf 1035940072535146572) (lf 12550824107) (lf 12550824107)) (node (lf 53332689952801) (lf 7231979454286396899370) (lf 53332689952801) (lf 53332689952801)) (lf 3490135))) (node (node (node (lf 1122313) (lf 11275427880) (lf 1122313) (lf 1122313)) (node (lf 99517145063557) (lf 7896026217641687826484) (lf 99517145063557) (lf 99517145063557)) (node (lf 12175202411205714526218) (lf 10738376736) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 16175194319)) (node (node (lf 10805715081) (lf 8264916047727113371672) (lf 10805715081) (lf 10805715081)) (node (lf 24741897609229) (lf 8486466144289054965814) (lf 24741897609229) (lf 24741897609229)) (node (lf 1080987069898670224) (lf 7305604284502109274124) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 17114783975)) (node (node (lf 1253401) (lf 131951865233436) (lf 1253401) (lf 1253401)) (node (lf 12550824083) (lf 125358687682646) (lf 12550824083) (lf 12550824083)) (node (lf 12765696389844702937114) (lf 8191147086930162090010) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3227941)) (node (node (lf 10671579287) (lf 1144006672785539112) (lf 10671579287) (lf 10671579287)) (node (lf 69823216705567) (lf 9371972926716181774420) (lf 69823216705567) (lf 69823216705567)) (node (lf 1892579) (lf 8191246185913173721150) (lf 1892579) (lf 1892579)) (lf 3424613))) (node (node (node (lf 1400971) (lf 981886982677020730) (lf 1400971) (lf 1400971)) (node (lf 96218610196643) (lf 7896125296833490157620) (lf 96218610196643) (lf 96218610196643)) (node (lf 12249124497688531386380) (lf 5460866824533992112136) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 62129856946257)) (node (node (lf 12013723795) (lf 123155503644696) (lf 12013723795) (lf 12013723795)) (node (lf 4228259887) (lf 125356808634426) (lf 4228259887) (lf 4228259887)) (node (lf 14430134419) (lf 104463000387596) (lf 14430134419) (lf 14430134419)) (lf 14093884496544902529086)) (node (node (lf 10268876937) (lf 1144000075715772444) (lf 10268876937) (lf 10268876937)) (node (lf 105015642841255) (lf 126459138850916) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332690001999) (lf 114359947362336) (lf 53332690001999) (lf 53332690001999)) (lf 3506485)) (node (node (lf 87046200935750735069642768) (lf 8043618180232095678508) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14161584323) (lf 9371972927815693402198) (lf 14161584323) (lf 14161584323)) (lf 15369781412) (lf 3482023)))) (node (node (node (node (lf 1597587) (lf 3441021) (lf 1597587) (lf 1597587)) (node (lf 2886000675) (lf 918828890037256236) (lf 2886000675) (lf 2886000675)) (node (lf 1026937276964839618) (lf 9371972933313251541088) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 1108016365720617126)) (node (node (lf 81605370723245044590002182) (lf 1106040) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 2751782921) (lf 1080962874669400116) (lf 2751782921) (lf 2751782921)) (node (lf 14966989007) (lf 7305649318299359805448) (lf 14966989007) (lf 14966989007)) (lf 1007699)) (node (node (lf 117108257235077) (lf 7895963154052764991516) (lf 117108257235077) (lf 117108257235077)) (node (lf 62125695672337) (lf 9371954898024021098554) (lf 62125695672337) (lf 62125695672337)) (node (lf 12618104422856248573974) (lf 7305649324896429572116) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3178765)) (node (node (lf 1286173) (lf 119858042454056) (lf 1286173) (lf 1286173)) (node (lf 8120606761) (lf 8412697194487219961932) (lf 8120606761) (lf 8120606761)) (node (lf 122610245099679) (lf 122056797306916) (lf 122610245099679) (lf 122610245099679)) (lf 3391821))) (node (node (node (lf 11074183301) (lf 10200743943) (lf 11074183301) (lf 11074183301)) (node (lf 55528894308389) (lf 8486511174787770613804) (lf 55528894308389) (lf 55528894308389)) (node (lf 1035945575395639430) (lf 720652914045222924) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1957999)) (node (node (lf 1187857) (lf 85772107743256) (lf 1187857) (lf 1187857)) (node (lf 10994466657705893576714) (lf 131953610063926) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7583965201) (lf 108860778528776) (lf 7583965201) (lf 7583965201)) (lf 958517)) (node (node (lf 100615582834835) (lf 100066027552796) (lf 100615582834835) (lf 100615582834835)) (node (lf 1466419) (lf 13691191372) (lf 1466419) (lf 1466419)) (node (lf 14430150809) (lf 7231979443291280621590) (lf 14430150809) (lf 14430150809)) (lf 3293463)) (node (node (lf 2214846487) (lf 963862687287787560) (lf 2214846487) (lf 2214846487)) (node (lf 855786745484361882) (lf 8043744303011894837332) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 193520556703776) (lf 7674701315354766327856) (lf 193520556703776) (lf 193520556703776)) (lf 3490139))) (node (node (node (lf 92919001391241) (lf 1080958477897957420) (lf 92919001391241) (lf 92919001391241)) (node (lf 125905692565637) (lf 8412553066105004310580) (lf 125905692565637) (lf 125905692565637)) (node (lf 120410282221763) (lf 11812167728) (lf 120410282221763) (lf 120410282221763)) (lf 132507192058031)) (node (node (lf 14027071633) (lf 98966247473176) (lf 14027071633) (lf 14027071633)) (node (lf 97318390292645) (lf 8486529194683838267446) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107603027) (lf 7010483400919983849484) (lf 6107603027) (lf 6107603027)) (lf 16577781943)) (node (node (lf 2214797335) (lf 918820093944234012) (lf 2214797335) (lf 2214797335)) (node (lf 3557187605) (lf 139652339056726) (lf 3557187605) (lf 3557187605)) (node (lf 122610245001371) (lf 108861986488346) (lf 122610245001371) (lf 122610245001371)) (lf 3260711)) (node (node (lf 14966579351) (lf 8043591158634331406380) (lf 14966579351) (lf 14966579351)) (node (lf 140200551866543) (lf 1080980466855444564) (lf 140200551866543) (lf 140200551866543)) (node (lf 1859747) (lf 108864805060676) (lf 1859747) (lf 1859747)) (lf 3359079))) (node (node (node (lf 42334217805837) (lf 13690830855) (lf 42334217805837) (lf 42334217805837)) (node (lf 127005338443943) (lf 7896161325630509187124) (lf 127005338443943) (lf 127005338443943)) (node (lf 112713566560397) (lf 5682263782215928414216) (lf 112713566560397) (lf 112713566560397)) (lf 13577312605488510795824)) (node (node (lf 7748434236364146507923) (lf 10201530392) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228243495) (lf 7822338323837052616762) (lf 4228243495) (lf 4228243495)) (node (lf 1744981) (lf 122055186694156) (lf 1744981) (lf 1744981)) (lf 140204310388927)) (node (node (lf 50031738724379) (lf 8486276985408123666472) (lf 50031738724379) (lf 50031738724379)) (node (lf 135802505322663) (lf 131956831289446) (lf 135802505322663) (lf 135802505322663)) (node (lf 69825364451415) (lf 91270471270436) (lf 69825364451415) (lf 69825364451415)) (lf 3359035)) (node (node (lf 88521357631641) (lf 9371783753541599313964) (lf 88521357631641) (lf 88521357631641)) (node (lf 15235342531) (lf 1080981566367072342) (lf 15235342531) (lf 15235342531)) (lf 61029808365607) (lf 3424627))))))
set_option maxRecDepth 524288 in
private def p37110 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f3c3e647bf8f9e1efa3dbc7cf0f6d1eb63e787ac8f471f3c3d147978f9e1e5a3a5c7cf0e951f963fb87e48f431fdc3d047958fee1e523ecc7f70fb11fa641487fa8fbf20a43ef478d8f1a1fb23e2c7c50fd51f0e3f487c28eab1fa43aa46ef904a1bba410c8230ddd206e40d86ee90332064377481f90421bba401c81f0ddd1aa640186a89003200435447fb8ff61aa2745c04b1d153a5e07580491d2d3b86067803100c13b263748ec88df31b9c37c4e4f80ee393a720c0771c81385e02a8e1688d701e4235409b80e6026a04bc073012d0a2602982888523014c148428d80a60a32145c05305150a3e029828e859f01dc1674e0f80ee383a21ec05508790536028814c82a701440a9415580a20552034c04f00d102560398094812701cc049409980e602620a8c05102a1053e028814e832f01d40cb419580ea06520cdc075033510fe02a843e88830154220443b80aa10ea718c3fb1c61085e01b82169c03014c700476b8062033c74a47698bba008a3a0c7f70ed5071e0648320830701bc0e383ab0e82060a394c76903e9027e04f85b70e51110e02a84428e831d041604edf8b5e16c43cec4f30ad11d9e32a870a8e831d9c3a0476181be134a000c37300011c463c6879c800f001c388876082b3039c0ac81388eb3039c3ac4065809e0192711c0351c453b7609f80fe9db708841334e1b806e386a04fc0cd091a027a031c04f00c51cb6396809e80c715040314ed981c23a9624f80bc9d333a940424e8f8ed207ea745c2fb1d151ff603b830501791e2e19780bc8e7f027c74c813a8e63014c18380bc8e4f1cc404f471d8e4e027a013c81d0ffa1aa2001c0470532009c02c4001808e00043e2876104e600140018e8e8003011c38e873f00011d7e04f83d90e5a1fa43c547298ebe07ea387c007013e1ca43874ed783ba0e1a76ac05103be14b40a74ea59d4a027a769c22304c53b4618586869d9f034c1994ecd814a0cca765c71b0e453b26272856f0aa93b1e0ec8ec586120fb2761c82b0f0320743c047698e761d4a3b3c7e90ecd1c963b487c50e491d6e03980d305d61d6a388c7c50e213b063778809103a206a38ac7150f593afe41587bb903a1eea405c80d10151cbe397809e8f4f20743d34ebd84fa0e1a75dc281070d3ae6263868c8df31b342bc86f89d6f0d141e983ae904f20a44138e6c9d6b28e42bf8a309d67128405e4eb18066019a751c0cf1d451d8e15f809f0e521d8a3aec8050eb9205e3a9871b900a1c6a3bfc8290efd1db606f85c704291c8640b872086471db41914e118d521bbc70887fa9d5f1be4756c6ef1c22209a38bc717104e397a755ce050fa53aa62f58e8d8d523a343e9475b8076024a13ac06f0096087c13a82bf0eb63a9e40b87629d4b1c9c40a871e9d4701cc01880928e571cac04f4275843e09d20b9c03302e53a860758e3a8003016400081389d3f01e474ec49b017938ee71d809e8e77201439d4e9b81923a2274cc73b100a1caa71dc72d1c7604e23acc04906c2056c1d281390ef61cde40a87368e331c643ac4e97838a04e274ac04f00c53a4e40a875880c3013c0304729902e1ca2748c06f05e60324743c1f5013e1d7e743874e833301d40cc473d8e7a1fa43af4e8f8272016439b8719902a1c62399c8170e653a3641487fa84db0c4c1c5426584ca00341364e8b843e09ca744c3210edb027c3b68e87902a1c9a033c04f00cd1fd6029831304420a2a389c7130fe93a162b685c89d071b0c37b8e079c0e1b92740c00f1c3b008413143eb806e387219bc0d9066d067603a819c87d30fac05b83e89cff196c3834e7d89763922115c22b045a1ada73dc4bb0b711c5638a88109cf307bc2dd4e77828a0e2a73ac089091539ce0448407091539c636286e49cdf05fc0d44e6d8d86397a3b9c81d0ee539ae06f82129cd31b4421885189ccf02ec2d84e618dde16f4730881a9ccb1b3c37c4e638b721e9c730c81d0f91397e37386f89bdf19042188dee8fff1ffc3544e5d89961a3272dc7470f5320343d44e598f7e1f3c3c24e578f4a1ee641487b89cab1ee441488069ca703741994e518a321e943d8c8290f611dd640687749c9f0c3c1674e4d88c6120a725c6e70dea19ec41388290fdd39263728e478b721366405880d0f95133e26780a909b1391635e84dd0a05390e005801f0841390611182e3059d387e1fd8e1e9c7f03b40944789902a1e22107c0a90172083a71ec055087a1b7421d4173809e035c0b980629c771fa439e4e39815e02d40114e378d7617c471ac6ef0fae203440f4e33844a089c35b4e3180aa128c21d4e2f8d0e1a3c1858e2d895a02f2715c0f309f938a60ea85aa842f035c027817900c5084610b80a50421389e50883c315f5389605b82129c47013c06c82af00c9388606e83389c3f01e4251846a9c3309642fd45ad80f20fd470c45a98b5a02e42d44e1d809e036c0324e1b809e036c0314e1988fa126c2354e17893a10ea70ac261049e008a709c5530dde1ee4708c8291031383e11482ce9c1b20243eac81d0fa9382e377876b0fee2082704c6b50d5a0a041c545818d6a1ab40eb81d90711156e37485810ab6124c37a4e07900e381641488269c0713bc27880229c0308a418682909bff1ba42b784e50aa537f625a8df69bf718d423a46e58d721b926fcc4b709762eaa6fbc4310899) (ReplayFast.packedGroup 6 0x337e03c80771e2d334e0398075198f331c6694875a00621d400b80ab029a02b4039807502da05bc66f83e71a9a212c0bf8cd29a9b21c443a80ab002e055405683e70a6614b41e98709114d337e00b80ab02aa401c4464cc7998e345c0d28cde99a7334c6a6500b89ae121a804c5730aa9401e03c80750f39400e00b80ab20060532802c7150a09400e039807502da05bc0dd50019eea140a7ffc6550d193ff635c86e5101234363ea879f0d3a17aa669cd0d034e334a663c1a10346331a7fdc57310ed3fe6186822905153fde183822105520a2a7fac03d012d26b64da840b13593fce34b86a30a3108be11782310d6d3fc63dd87c90b753fbe2d880a509a93fb62e185b09ab735a40d18d5a9fd71b2c37b4fe983a602f27f3c4191f5611aa7f2c0dd1fc7075405e4fe1895611027efc30505be3f7611182ce9fb7074c7654fd9803e3f14701812a9faf3f5c658829f1b413f5e14d82a719493f563198fb69fa718ec71b4827904e201a29cc4f50a720ffc35b4fd18e26203a75fcebf0aa9182e29483ff0e0a182c21e4fcf8c260a42765c30907cd020676580809f9b1f344104fcb80ee0c3c05e473f80921cfa7e4c04300453f1e2c983e89f8b17647e1c6df0d6d3f060eb80f502a93efe25484408853128c2144fbd83b20ef418783e69f770ef472747498e9206b219ec0d3012d0cd619e80a706693ee626985c89f6f17342f54fb589ba14127d9c7df0fa53eb626e8fac9d5317347544fb18b763ebe3e688309f5b1be428287a910593eae2798564826703bc0ca412d8266002c0964fa98d6217d27d3c3111c8110a61fd843c883f107c00784289f4b207c38986829f4700f423f8fa187ea10827cfc6ab0bed3e7635985f89f3715cc2dd4f9988c63cb27cbc7a70faa17a47cac6a30a053e4e27685129f0b1b0c2e884630ac63e143144f91882e144a7c7c25906d53e360a28f8b8dc214ea7c4c3471ef13e1e37083889f0b18fc2b686f49f07382c16d43f78d6217dc2fa804307ee10827c0c34706d53dfe23185689efb15b47364f7b882e17e27bcc6e1028a0e227bbc5051eeb1eb44104f738ba218a27b8c4630ac53dbe3a588209edb1f242dc4f6b8baa008a2abc5730aad3da63a681ac9ecf137c7b2c7bd0f5214127b1c30f07d93d8625c863508ed048e09185129ebf17542e980229ebb13b42b1478b8d5a158a193c3270f153d6e7aa85c89eb3198c33080bd1eaa13342e44f578cc602f27aac209040202f27a9c10903593d46163862a9e9f1efc2ab4f4d8ba217da7a5c81906861dfc1d84ec19d821b927a4c34307613d1e038806b097211da7a2c49f099a02f27a1c4df0ab11d263d087489e8301cc06880bc9e23002c13148018c0a1f94400473781be3c420acc0290092030c79f81590e6e1c7a79fc1a701013cf62eb86289e77166c79cc4f30ac53cde0eb80f503293cd636c87069e670dc409c41f781021c840fb4f3181f60d240ca4f2f83920dd409c4f2d89e616242b142fb8a5a05520d8c0ef039e06c40ca42c1832a066407e8562843f0bec10f83ab06ea0b023b4c5df0ed13cae18483389e530ffc1fe86b69e4f0f24095438d9d061082160c38d05813c9633087048e33137c2a940038436000c38c82729e4712ac21e4f2180a2077405e4f1f8db2164c3844f1d83be053278dc66b0e093c662e885f49e2f19543164f15878a0fb2789c0bb09a13c462e282129e1f07841f34f0d856e0cca785c75503e938b618481e11db11d5e0f08e2c848b087415f875704893c262eb862e9e0f036474a47518cae02f2390c7210ea13c1601a80649e073a0c2124f0180163a52779c4ad1de50de61c083790d6d38b618b8e2c9dff174431747358e6a1c8a40bc81703ed3bf6254843a9de71c0c7794efb86860eb277cc77f10313bde01084229deb38cc1334ef3862e19ca778c0c903e93ba677483e69ddf18bc2e885df04d53bb6719826a8ecb1c0c1f6438d871a1d92775c3e907ce1b64774c3170e093b9e36c87049dcb03b40a64ee38c661e7a75bc1b701250fbe381831707dd3a2e71a85ee8e7b0dcc745873d1d2d3abe3db86a89d33033c032448181aa120404b47258e4a0afa741c3f907ee1ada732c6d90b261c123abc7570ec937ee75686f481d306940744829904220963e685b89047037c268481d896e11d440dc7a3104120562048502901b00d474a438d8eba3a2a0c1c14f0dc20e1a074c0e903050e161c286af0719027e066809e900b01ac74c47ff8dce3aba3fdc0331d29060e17e818282b306fc0ac427585f609d23fbc6eb1d6d1fb63738e8280b31b9c7324047808e01622abc6e90aad154e37485528bdb1aec2f645ef8d7617ba139c04b04e502160358084857f01bc15f408180d6020222bc07108ad04ee024813a8273012409c408380d6020a3f5c4b91bf50d8e35f83628a131af428445078d7a141a282c6bd0a090b0603782c088b301c422c46f58dce1bd21d6c6eb0759156637485588aab1ba42aa43b18dd60ec21d7c6eb075d140e35e85028def1b9c37b46fb8dce1bea2f8c6bb0be117a635d85e88bd71aec2f547e3901a1ffa3ebc80d0fc51ed640687b48f2720343c947cf901a1f5a3cfc81d10351e3e40e879e8e8b20743a2477d900a1df23abc8050ead1cd640287348e3b205438e47878f1e1e1a3bcc78f0ef11d363c7874c8f9b)) (q (ReplayFast.packedGroup 6 0x1b925f1c57917c5048e20c8122a2d31ae435d8a96a2cf218c8b2c89f072a21b28b1c08b091545860ec83eca2bf1eec7b6515d873e267a8adc39f135545661d088f0a2af0e545595155874223d28a9c395156d454627a80228a03142428183610a01453e0ff80bca29b1a5c372514987ba45228a5c3270d19452636d870ca28f141c8a2c7ad0fb5450e36b86208807100c1fa85f4a28308c411185f6a27f1b7c1c3513d8c821fb20cbc1d701ea065a89dc6a70a0944e620385f89edf3dbc0d751378f5a141a89ac5cd0c664032899c2550bf544c625d8fcca25f1b2c32086f4a25b0f6c1c4400185fe00025dfc5730af22efa895c4df208144a626f90411cab395482751278a06146422285b8a24b008c1ab912389ee1ada890c4df1e86395c281511f81da0e2a88ec4f702923e2a88dc40d1f2e202288cc0430849445e253868ca22b0b8434651138862180a888c1091f69443e2068e44a21b101c257848aa2171eb4408904ea21310ec3105107895e1a32882c1350a3543563d690d4a207106c880c25f0bf143fe35c86bd150543f63208feaa1f7073c05e50f98836122a87bc6e70f3e20e6404904e82170144027810b02f620e287ac9a3073e2dea879c8090dc943c60f788f8a1df12ec7d250ed96f643ae1ca8aba9ed301940bd4def897637ba7a5c1cf0425124e3758f4a82bb1af40848f68818f031c0ae44578926115a305c52f0c1507de06181f685f7077c17d508d8d964232000c29f0001412620590489fdf127c7f747fb81b61fea850c4af21413fb60ea8fec9e7f00a479f4f478c6a3d1a85cc1db217105a60e881689f9f0c547e743ef83c20fba39bc1d50e6d42a618790a8a04318f481050398dd640e274cc0311d31383e1868e0ea1d300ec13550e787ea144a872c18b0acd438e25683110179438625c85b8a1bf1afc375881e85b7090416d50dd869e0e1a86dc23d0c763eda84fc0d3213d3ade0688eb6a1b3088414650d78c6617a286ac8111ce1434e35a838aa1a3035404c50cf84360a5c13950cd8b3a3eaa5c5c03f0261288e5c5863d1445432e36886c70d9a30ea864c6e10dbe10fa850c4492141431e36f90c58b9e185a7d6c1091f59011e5ed840f176d009601280468e53057c07581a301861ca2861c21b05fe09ca860c03301da05ac09550bf8446099a85ec4ed0ac942ee0ed81329c2f1adc7418e078bb6008a060c6c31c0e1bd2040c3f31c2d011e0608081008d3cce0b380c7008d1ca60df87291e6542e6252855f0b5d42de2ee84610c5142d61108290a16700f404950b18c7217a2857c4df0a0542b640490a789be429a7e6cfcd0b7d42ae329861a8e7f125439f50a987663902853c7a70a05429627e86b6a147150c106413b8396145c09d50a19bbe112c6f6509f85da0cca041c0290186020a84ec5f521371ac4289481789d6144a0aec15d102e011a84cc5cf0be942363208602a1131c543724f91878a065a6a8c7970899000e18082990005338e015880499af20243d385089923173c2fb4295852a32923cbc7971021187e2e685e88c37187c355861a8107069c0414c81990235440d28ce29903069c0d08cd698ff13ac7c84c7b8d861bd263cc4630c5131de36b90888e6b1cd46408c77034631fa39ac73518f606946484735834e068463c4215848218ec2f8410b8162028c0ab82152119020e04187350215425e1b085eca12b04040f2817aa1271374734508d80a2013c84650918892330a847c1070a114236680908d02c631f60af8c7ca11b0144680804f190f321c0ad8c809a03059c0b281611a01422e72f8825904a20c214ac2951961422602a80530cb6187a843c2df066542160298051068e0e2a841c5cf0c394206134907f878e099a757c6d11d5e39a283ec4dd1cd216e43d887c680030584000507b8d621ad41195079806e019a83bc5d70c6141d633385d70c2d41ce23f907187ea11aa743c1c11d0d41be36d87068f3708ac144445788ae193c3e2879a83930724073815b1e6541b620186b682d305a40a74f3b88b63cea835c41d007e17e2834c1b30265419e3328e64a0cb02442435061a0c23994362866516fd418e3c287bf0aa941863638b5aa0bf20243ea85e8a0bb196c82dc6d70e09416627590578dc21ada828c63920a141560a286e120a713cc2b184290a75414620585e8a09f1b0c372504d881a3e5a280c6a30a0217ba7d3c5d11dfe3e9c314504b88c61222824c5cd0c7217a423a90478f461f6a7d0c5f70bea010c7d050458c7a01fc821c81f0f4211ea820c5730aa540fe40d87eaa07b00f404d4f0980f201dc784503b8f9e1fca81cc6e719be21f281bc7b10a3539fe36b8e7ea06b12dc33d48b38b9a1aec70848b180f201d42b348ad916622b42bc88b0916715bc2bf88b2a06712e441450319f9a16ea811c07900ee3bfc039801b0012408a817c6a9205b1eb428148a98c7a22a2815c4230a2540a631f86f6a04f194c344502584b217da811c4250911408603c80770c723bfc42e4f699ed21bba676c2d705a633b280fc07900e6131c243501d80f201d42c68566915301e403b863b1151406e26f8504a03301e403a9014a0270f4c80950178ef21eba80ac4ed0ad1404e2b68058a02312bc807c81f0e2619ea806c81f0fb217a2453c87107a6229a801cead0ded353640f867f8e2619fa454ceff1151) (q (ReplayFast.packedGroup 6 0x16c28a7c205229d4ca60e983ec9cc72cfc5b48e63169d49d61d09274a64f0e7c4d351a7a34e2dca992c05101620fb41c2532389f61592990c595029614ea98fc63524114c763628bfca4ef29541e98a5a872346641c88a72a33349dc8cc531b88aa121a98cc6dd0c3149ce827919d0dc9484e36186c718012ba636186c915d147e690991f924e54c5e3658bfaa62b29341208a9ca627090411f8982a6230fcc21f530f85722034159530d8d8e4822985c4df09ba2d4a984c59320b94c1e11e8e36a60b293c1208a9ea53f4a7c40c53038d9a1b3c56c4ebf8d9a15fc2728ebf0de94c0605485b2a5ff3a347ea52fd87be198c3834f599eb21c1297dc4df09ca2f1297cc4c9098202f25fbc6c717ed4bde8758a6ca40f1aec90352f58dba1adc703c5d91c0d4bce90e8022a5e3104428952ef89d6144c976c0430846008413352eb8d4e1552974c135070940de81b8806a4bb4974539528f8ada4a3a973c24904ae008a972ca75072a2b0a8ecd1d90fa54b8e1a086cf0fc539de3708e76a5c313d47e25153a2a629a296fc65b20ba1a247168686a5bb169438247c38f62201a2c3c72d0f86161a96dc4af090d4b6636684e50afe3afc72f52d78f76155296ac7cf1fa93ec67d88e5ea5a715bc28c52d18d321552967c4b91f991bee1e786fa97cb15cc2bc8be4a59b305c7648c00a49f15cc92752cb881a477a964c4a50b554b1e01084fca58b4a7494452c384823eda80ac18b20294b063d88818a57f3ca422152bd881e42bc95dd1450be14ae62fa804304c54ade36a851aa56b02a42d852b381721342958c4f51c294abe1cc89e6a55b0e8c47752ab8732238a954c4ad0b551fe63fc85b8a54f1b5c38352a589ea45f2951c4b51679457e8af8552a54313d435b529f8f721552731c409096a398c857529d8f7a1ea4857529b8af244ba3fcc7cd0ff14a662049000a52f101c80047ef8c0a1f7c3f750898d8e4224722529588123912949d2491fa239c2948c4af0ada16e2947c63f0e094a3620484b50a0611d4945c7a10f554a2626f8554a50f003401084208a6b14d435b5285806e0ad259ac40916694a0e34c90009f87173c7e1500989be4022940c25b0bf546668cc8a54a4ff18dc9044ad18d921b14568527d8baa092c2fc50f9811a43e293dc4bb063a3e9293cd27707232b041c889a8a4ef0e7c1ca898ca4eb0e7c4635273a4ba237a938c39f133549be25285b0a01701cc03c80a1015e402a936c4dd200149ae21d861aa4d3132c2434ae78d861b243628ae694af1b243638a56a4cf1b24904521fa43e144a932c4eb22f9498e05485aaa4c3017c0bd525f86aa0d5c011525da4262b041c988fea4b702ec2d5525986aa175435b52578ade457c6ff4ea180923a8292ac579104a31ea929c6df0502173c30c52518c82392a927c57916a53aee36f8ebaa49b128426b524b8afe31ea924c6410cf5491e5b983951571491630e8619095610ea921c579018149067198262a3bf1ba48ef4477897201fc23b4c4380fe310a70bc02306aa385a91fc2411c6d48f67ea87d9101e39c291dc6e7247312d4822523783de40c291ac7b50f7948ce3629208a46300e4049522f8dd24822916c329056148ae2ea85f4a45313942a952078482481a5f1c57317c5489e4ad81ef120148961838688a4471dd4910c6a506c5487e08d854ca43b1b7c90dc5db0d6d486601c80d301252fbe2bf857317dd485e36e854ca42b023420c848aa4270e541d088e2a42328245038dff1409483e25a85b8a41b3834372520b869e4162904c6b91d812fae2bf8beaa40f200c902c7750f9e0d8c8fb85eea407175412585f6a4030f0c4ec51ff878628028fec3a111f147ee36e86b6a3f30e6c52a51f7880e040428951f58dbe385a8f9c4ed008647c601f85129c8f391c82751ef869e0efa8f6c63b0f3d40b681687daa3d7137c8f4c4dd17cd479e120823f12f145ee8bd86e4a3cb172c2fa51e38c72103c80051e1881a140a8efc4df200146b614091aca34b200c3ba87a9081a46928eec7a9237d476e0688092a3b313743f4519fa33e1f6a8ebc5790de947560c883e10aca474e3568708a3a3203c3f28602a39f0d0436987e8a39b0cc43474f6b8bf617dc20d8f6aa3973b4434751278f9a1edc3d686cd09ba15e489351c9869e471e36f838aa38b0f0c50851c3816e0832800c6bd2001470626385c8a37f103428451bd8d7a43da8ddc4c70d0d46e61988329017946de01d809a9f2b208440187ad0f9e3e542f7506d880241b28dac17d0ac944ee89d8362a367038419951b1895e1a3a8d7c4a7017946b636f90dca357172c35b447980fe20843d18478a35310842fc5157969e455c53247dd8fb61f743bc87ad234b46941b151a7873e26828d2c6a70a0d468e06a8094a34342c4706904ea33f1eb4284519d8d8e2d7a8cdcf97107146661cc8984a32f3e2c0a2854ea32b0e7c4cc51178936445a8c9c4fb032615928c8c3dd0db61c228c7c32d12393dd67ba8508a31b103c722518b8dba185a8c4c34f1f89461e2bc9030a30b139470851838d861b2c61651819c6a17aa8bfc3170d1945f636c86b6a2f720243dd8dfea2f30e8447b5177822a008a8bac6e5209e1b1c3648adaa2e71b1c4a651718d9a15fc3ff516f83de3f32873c079004604a4873516d82263b72878d0f112a545ae2dd84d989b2) (ReplayFast.packedGroup 6 0x17240db848694773d5451d80bca673004c9cb928124060f1499c841727de17d43588513022a4ffc8b38022a7ff01cc03c8488a7fb01d403c8568a6734ce42a753fba2c20e229eed3dd014e0ca474a82baa7bb0a449ee833105654fe636f828102920e2a9fbc3a114dd4da69929368a7eb01d403c80ab1dbe22c29f9c13f07154fc618a8688a7db1ab435780fea6734e5c2e89339082e17d2940c41b25014ce60099397078a480c2e885f50bee106c9c08fa308fa11749f6916700f24e7c0c280bd229e0cc499c53ed86524ede32c868aa72f0f2c0099203276e4f9c9f793ed078a459c9cb901900464efc2c785c10d1e0cc471740cf8dbe0a049224097819e025a8b3c53322cd4fbe2e984150be94fb600993b727ce480c2e885f50bee10549cb901909da4fb41e293810a664e7c23393c7264a14449df81890b62051c07f53eda76e004c9cb90190ba217d420a85f727ce480c8b3925d078a008c08d853f27024efc0c484671fda16c40dd80a5012d4e5e2e885f7078a4e5a9f5d24714d54fa62fd85f70ba6108292ed1f924b94f9e20e9280a7cb45841c253e3870a0aa42fb93e18d661aac1c453df84f208ca9eece95056d085e10b82b6a7b709f41f653cd82860fb2915c6c32455184630886b6a76305dc15c51e9a3d240029d1c5d127454e3e0f083eca70f4ca40bd53798dbe187299cc05f01c54c7602f82b880270f2c00952ab8dbe380c9bc52a189da13c40ce4c098baa09342fb4bc197de2f04604529d83a606ea8d4c5d523514a361a78e76a2531b849504fa9821e3b72240d0cb2639004e1e480130902105c9c784171f5112068ad801309024ce42a1801322b6120499c853f234e1b9c5398a11167e2d7435f863d096a385e2bc8828890312048d38543270d12069c3853f1c3a413c25a88110f9a16e42bc9372802712041e48c912132010c2e7839127623c4495c82630dbe0a14209801300320e2c1c3861d0c3249140a585370cbe385c1f6448187921202886c81b214f26341cd88c690370e8c9554481a2b6120440d93b7098e122c2438407221a4ce410385c90a8215b45a78b8116ba13742318e6916d2429c3d9510d898e121c245840726de413c40487a7215e118c8ae4e85895e3a1270ed19514c5206e8ad8481234e38745a7881b26c211542318b6909be15cc894910d22bd44a694e912a903738745a791a721fe284459f93cd078a18f440d84552519387670e936f234e456c9b0845508c644a48ae53d9844239da8aed15d14d138762e88f4d1c3a17d29ebc3471f894f5632c93bb0d194f4e32c862aa7a316247d553cf8862300a9e6cb4f08122cfa58dc6e90dd62c6a9e5c41509de144a9e4c6530c554e9e34d83aea72f4e5c7ef93a6a2471b748914f6d8f3e15b47b6539b9c1e4f02946d3812735206e25a928d08ea1a7c40d539f80f24e7a9e3d32520ad4f1624f85b0a78702840568332a783186c98c8e30a77f0624991505789e6415a9ded31924d54ea605d93a8a7770c14185862aa7733e847b953b78ba20f149d1d3a30bed4ed618282cea7670f3c3f653b1a132387464852b3814a4aca0ebc1d7029d4d862e885f726c24ebe02185f49d9b02dc7664e1d8086387421053ad9eea4eae1848332a75302a419953a7a7024e9c9ca52b98d66089495c53a78cae445c7b953a583ae03d40a653a38ba23e849c053a183b20672788c01d1e214e7e1fa8022a73b0fd488b846aa7373dcc2e893632353003401091a8a73302ec16753978ba218ac3178657272b100c2355393880211aa9c8c38b070e07740a7538f8a26046c9c4531782f61532958d2fb26d24ac2980c0a5260143fe35f90fea457432c98b44818792120491585faa71b051473b8f8727170c4c1455389a6724e1e93a88df07462612915c3cb090200ec9158262a4df49bc2b453858f62424a9c1c4a908794e062e88f730c5e088c9b152fb868e415a6e4c45f0905371e2348f728307060c1c24caf995e371c2238dc8a3d34bec8f4537fa5f647a45e5535d8d1e4d74344537d8286078a9bdc6df26f34c9435b5377a6b61ada9bad35713190bee17d817aa6e7299c9b8c39f13394dbe9388a64a6db0e2c9b3c0f90d6d3dd605380a507d93b4635e8f7489030f2c240936701a63b4419950919be242446f9536b8a4614ac71953698dc2448a9b3c3cb09021a3a9b2c5d10c5e45049b1c62f0cb20b3a9b0c5d10c5e3b4c2fb535b86960d34011532586a24d6a299c05301664c92240c03d0901149e29985270d6d4d7e1a186bf205d29160a0817a947716542e44a33948a28ec2b78a32a6bb1284268535b86a6008a9acc49f09a14d5e1e98992a6ab0c541455353893e1a2a9a8c6f50d962e029a7c31505214d3657d83d315814d261c59349070d4d2e25a85be978315e45f34bbf977e2f029a4c30f03ba0fb28d3d1a714d54d1e09f8384a2b729d48ad8b88830b061408781ff03754d1637084f706a61ada9a1c4e50afe39a2731ce6316e54d060a28384a67f1ad41c3533d92022e241d08a7489271afc249533b95ce1b92731d32f1cc542b68568e7097933a541584bc1978215fc5e4412f8082108409783471d054ce653989a9073a23fa99bcac113520e5c47f533595de0f4c5595333830e15a2998c14b1f154cbe5b4857316e503c607880f30d6d4c0e3619302a65b0d4c1c3532b83aa)))) (q (q (ReplayFast.packedGroup 6 0x54160218426aa07010409855018712076407f54ff827a03faa7ec03700c953ee1fa84249aff194ca1b4ca59afe0a9465254f9a57209927b2c4df1eca154aa7bc5af27ea02f2a7ac0fb0329457e26f915ea9e7090450954f1930a479c4d141f78056068c0fb54efa77619643444d018c721aec3cf4c87876a3dd263ecd0118fa321a65dc449088a32eaa76c42507ea121aa6ecfa1083d185e2e7865b0dae537430b54eb89d647eaa74c0ab0142084aa73c4b90b7d5396a6b86b127f9538e26f81050a09538620b93fe90ef1ba43758876a9bf228c810c8430742219a454c8a9204228029fac0af27e95376057801b0cb6399421d507780f201dc83b54db85020ae266ec07f08f533260d28cdc9903320466454d9815a02ac1f351ef80ee01d41ee91eea9af01e403b862ea9ab0ce415c54d38efe505aa51c6d70bae528a2b5c4f30ad5534632a91152845533e140832d0565426e20b909b1ef5486e36b921aa99b007c27c94cb8ad251bc2b154c98822117c24454c780ee01e477f5101883a4402a62c59d1dcd530e3108e310c51530613782b0a97f18cc90454bd88ba18a29b8d37116b9411e31c847b208e17c2746ce8d0bd152ee14882b0a01b173480654b98b4a3c9249ec963020e24f2a5bc6630d1152d60848a9c9eab3d5434354b38d9e1b9c1e99002a963175c31554af8bae199431554ad83c216aaa55c0f1004552a61c3838b03ba4db482c814ea94f0f748d650bb8ad242ec2b150f39f2e43caa52c63f201d528e33286169def003477b54a18072026aa4fc6eb2411527612a85f6a6d34da40114f55895a3d52a4dc46321c9526636c85a70e11466e20486392335525e25684a51e79525636b86650c3147d699291f49b4313cc9c942a38e1215b473d4295853a0a54651429d85460a7414c8d8a854735fc1518da0a2db13b41a7819322d939262b98c7a812f1b1c2b78e48806300c404b4e519c8a1374728549387a60d141d653c98bae4f22a48c0ef01e61592725c6410d96392aa47c4c7090552363298f3c99a3069c0d08cd09237123448d533f8d5a4cfaa45cb8315f20f4c55e52d18382032c393449d893a11026a7cd4f052e0a846d04d4f9b160a6c6bf4d118ae638143dc92d10de9342e2b2846a99c31af43cf4cd599aa06940d08ce099ab33540d38d4e999334446644cc59a16331268acd0f03463462688cd1b03463442685cd0b03463452390c72103f952263aa876ea90f006c2114ed98ba23b62a42c0f10251520e33482c90c553b669dd8ed8a90308bc167547f83b20ef4160547d87f2108aa3dc22f1c9d51e605280b909a551de07c8154a8eb11542b14d0588923412a39c19528cf002ca335471868a0ebaa37c1db032951b60ef815298fb058c0f28d0118f951ae0218023082a5142a34c5f328a1519e00f84229d1f008400f83591d0504e60df815f1d1e04e2a32c0db00d1518e01a85f504d1518606d84d71d32133c24d8488861b08a4186828883af03d40eb4e3f806638fa780c15302a20294780494d89460fec22148f38af223cc0f7894ca44f489c5ba545f8932123c2dc465189321942a2ec58d0ac9516e0768150a8b30c54147545783ba054aa2acab1072a298aa29d44b264a39daa28c04304d5513e1428262a89b0964648544b8bb210dc30e544989ba442c28253d9868e4f649c654478c66511635d8ffd0d2e1a548c0544384b2480c70c85f706d60fe402081110045510636c87050b3a50fe252846aa07712dc205867b207642c2a1ec40d241b48342f8543b85020e1251dc4dd147550e63739002a86f175c30c54358916135c22e8488a86718fc3f654318cae18aa417c7e5105d35466a886e49d5711a42b1448da1fa3aac7ea40cd819a1234744542f8efe0ebaa16c043273d3ce62ce8f38a2df1bac8b74e9d839e01d406f8e9ca857073c0ca473984560a32399c2630782393a086c1c901ce1ce4399810c9d4b036c02781e11d4908c616782310c5150a606d85c126b1509e2e8862aa84b195434454238caa18aa3c8c7a70f213d462eb8f50a07f18d481f488f911e227aa10d4211081223e4319423111e50944448579114a1b6c8b254258dc24592a11c05300a2218c1ca886d0db60e1445283cf104d50861d08862a83f18ac15e8f48a83b1154314541b84823f52a0cc17f1d91505e1a183aea82b111c6f154138f020eb2a08ce352161503e0848508a81b203c372540b80a6014435994098d560e2a3f4c6eb06861fa2a03c17b218704842a25005a00a1b9210dc6551ee5001e10d80072185024604884889e7f030c79f4b1b8dce2c6a8b4c6bf22d105a607681689fb300847ec409f8386027a71dc0491c753f9e1fa8fe69e1b0c2c786540586de430aa01c2e31c8209ac1888f72a8031aec8f64d0d8d7634329cbc5930b914d960208e4302554ce636386e4a5af1b5c3388706a3cb4b7c73f516780821082839c5990b913d5e404817f25ad19863308f569fcb116c2b14e5b89be04142828e5b1cdd3d561858fe49c5f16342e44a3b90061ea4282900106be101c8f28e10904f209c82745918ae601620c2c62b1c1e1882009c3c907964e5c1e28f1922ce105c00993972672131c80f92812406104c01181850b22152a0c2c68f06621a1c1e282070b9238bc25681850b1e41cc9b24591898e1a3c19891cb0d0e407c51d8591094e) (ReplayFast.packedGroup 6 0x520e2ed9482a8d3089ca34544b8dba512aa02c297280948ae378922aa8071b64a5c52078c76481a7ecc01b1fb104be721812ea6a331ec9a8502f8d7a40ba9b6c35326d943de35c90f6a5c7088ca0152bd8c724af296fc6bf25c50b6e31d82da98ef31dc96f44818d861202990c6e1264147562d191d4a43b0d4490e560d87e60ff428940819c6202042434f2fa2a62da264ac55f1929001639d875d000a3cbab05c03d07ea11fc21150878936421a869c6ad21a53b1e1da8ec6a1e7103c87956098d72200c90487cf0d2e41428a6d20f0f921f2c3ea880b229a4142b03c7d9102245342f65605a5064822b01c7d50d72414431c869d0f3d4c7e362931ea31b17348c69601a28a55a2639c4cf18e557fe2bc908a836b15a40da8486a2ef105c9f785f50d621754289812322ed4a3e3cf84bb0f92403c94785b8abfb20643bf9470abe315e4af855fb8d8a57e631d92089e4b16847925105a4121b9434e905ea067136c8828f6e841f18d481941d583aa083a983c63b260d2a3631a8a8cabef0a1411955f58d7a3ddaaf9c5cb0bd157c61e987fea06f40dc37255ef82fe4a7aaf6ce3109053f8e35e8fe2abd7081c2e455e98c6e200aaf3c1d90331579635d85cd0c7238d48284eb7807a3adaaf1c5cd0c0557861388dacabbf13b48f98ef4abbb0da409655db821206a260bc41f084a00f42434975982e05fc4ba55d994e2575e55f839517094b969728b88abab117c2098488aa531284a9455d3869e03eca1555d188c60662ae7cb510212256aae6c9530c66255aae5c5a30ace158c0ec86ad0e19382e05e85a10cd6159c2b182c10d5a1ac48a4870d1f7a18c216ec07f1c160b72ae4c6651e7903de07b8358ab8f18f43cf55c588c642ec27d812b008200e4825482f8b9a44bc417908c9eab18bc31483110ce51d8e7aa868e80df01bc3b155c38b8e208aae0c0a9014e184433955bf859a08caadec34306c556ee1c4838b062654d2adcc31305214ac61a392b09b070f3c6c155b78b3a4152adac59d2b6713cc7b852218c7609043ea8773244217aa280c40d0a0140a62e58697205218aaad8d5510d623dfa950c1bb078a4a82ad7c7690c5d56b60818107129556ae1968688ab5315bc41455a789da118c85d85128afb12c42be8e46aa9f1744aa89533209600ec172954eab4b1b5c2cb95a38cde1c127f9c6d11fe6181aad0ce6d2b2b20ac975c7810f764bac1d749af832a066c0ed8562935b56544d689aeab3f36141528ca8ab3b3ca421d559b801a0074095559986263c3a8e1c0a72385031e0df80c6935b10244d6559780823c0aacac40d135903460688098ab2700f478155918dd61e7aac7c2ad0515563636b87089dd33ba4384558b83ba0c4c1f353d7893611aa8a8c8030d3a17a2079c0f322a1474621891d11ce14bce1a393d725e5468e01c91a2ab133ca421f558789f613e470a55858caa3cd2ac1c63d0c7228d2ac0cba30c7a28e27f8c5731fe21552abfcabf15721fac558557d978230a2652cca5053e0a5c651543d8c6650f2abdc021059e0c4485b557988c63c5aabbc5df2aa155d60bb87faaae700740058266aae300d4033556f8b52078473f4a8d897219ea4efcf4d00863c624c3ca8b130e277c86d8a8caadb1954383556b89d613bc06754b7865252da896c143069e44b23a8c6590ea155a620790b0aacf10642895565868e04741b5555996a62d826c1c2bd07592d4eaac8d830d8e39945a955638d321a547bb556187820fb2aafc3471ced360e6c19558aabb0d1c2e792b11921556e1e08f74aab31b0c5b552c98c6a4a628d7c4b7201d3f8e0828f769b071b143328b648253007c00781289a0f01e40298315235d33ae03c84a51fc5322e6c18cf119d20b4c6754c839906341c0b28c8a9907056c0b08c828cf319e46e64c018ade3002603cc0717ca305a69ac5130a9532560ed92c8991b323469a8161192932360b3815f1919083e10785b09edf1ab435a8388988310c43044c3f816e0a2a191cc3f18823dba179c06b05e60b54191547d9ee651f4314553980a654e223cc63d08f13e0e31e807f1f05555e0f085b0aaab0b1c31755538046177c166955188c618baaa7c09301aa3932aa6c0231c064bc2aa5c4830912552606a8092aa8f2f0437a55458d661aac1c3554384aa32427f4c3171fd15506471890107a623b26c1cd831b6a0b5c6c54d8385b20b546c1529d83b24a72a9fc30b0d0a0ce2a9ec673094e18baa9dc45d1e793fd623f8ff4aa7308847e4508788fa134a182c305210d54de02a80bd003610f2a9ac22b051554ce2e885f89d67038475955318b8216aaa97c6fd0d6d185630786150d6d18463068610aa5b1c143558628aa57123c181872a9d670c2c759476d82de1db2a94c68509ad549e05c80a509ad12ae25584428f13014c1bd86b71d0603e470184fc87b31e241ec552581ee4d9aa91c5ad0b913f267418fc8aa43077c0a7427384420aac1454005800a09caa8fc221210154760a18388a6a702f433093531e49546e198868f2a33036c15d55178c2612ac214843d07fe18baa8ac8ef14c60e8459f55138c7618e4510452f95760f4c57b45258a5e149435b550d93ce27d41e98a12851f54341475511a69a2e22a87c5cd0c0d543685a82baaa172d3c4ac810914e554269928f86808f011c6164e3b81ce38eaa83c5971e49)) (q (ReplayFast.packedGroup 6 0xf0c1e5961b00220f1c16890ff25ca1b9c40c877f046e1ffc2b68fab02fa0a842708a5b0fee2952270c395282e2a92150c8190efe2964a0b8e26846f0f1c87f83c325ca1b9c3cf8809269a39c4a45402f87860f2cb0d8011078e00bc11b8b8921fe586c53a8afd0dd62d44ae79563241108de01783c30796586c1e3853f267900be27982a10aca0f2c00883c71a9a00bc373856d16e6256453986bf0f3e1f2429f8e7911fd00be27985650ada0f2c00883c705a2389c87f86e710061ea43ba879f10561f245b9895914e6228444e950b169e40c42dc8e7903e23ddcade95630a1207a427184e10ffe1bd401783d307aa54aca2f870f0efa08dc1d346f381fe381a150c2a10de6353600890f685430f2c1e1961b15fa1bcc35c83c307960a842cf94f51e6e05f4b0d8011078e1bac40c877f14ea505c1e7839507122b0a379c3cb0786586c5c483c307960a842cf94f51e6e05f400883c705a2389c3738a730d7e20643bf87f7282e2b041e783888cf3030c04242a189e635341e583c31e6e414c29d8f7105410ec6b15838485430f2c1e18f3702fa586c00883c70bae149419f94f52ba602dc05281d925660e1430982812c5a1a1ca58938922b60cec8d39169057a0b8c29f86e71ae20a8440c877f0762264a150c2a10cf21bcc2db8d6c8cf319e495142a18dce0a843798828854336fc1508d8e9ae3107c6b889ad1bea35ec6e582a11b3935ee2db8d7a9ae337a46b885b71bc93536279856307960f0c79b853b07f6586c00883c728ca02940c795b320a6175c2928359001a08bc71980952c2a4f24a58953305e218fc8b4831925ca58dc9f595d90dce12e46a64ef99b4a09d46dc4a5994b22a8c5308ef90fed5196279856307960f0c79b853b29ea1adc2eb8428a7b70f1c873d63b22ad422e67087c90d7a102425a8ed10b7e069c821459b927622fc1d089588023422caea96290b3e166c2c490e709e600423b5c76b20f25194245508ba116585c59f508babaa0f0c1e596212c52167c845860b0dc2439cb0b84f3078e59149ed94f50f3a118c5318b391662252459d840d1ce21c54a075639806a05ea008c3cb078653349fe84632996004400584251c9a412c17680d52c72135ab22d6290a520f0c1e596212116182c370961709e64ff41e396450bae4d14a6584631c3959161408533070a0e2c7ba87570d661882aead62907860f2cb10859f2116182c37084f30a66591435994f506a20d4c3ce95d5285a17daaeac6b32116585c27993fd078e17e4177825504be4c94aea919594c6465459f56459f864f6ab14d629211658b6279856307960f0c7d58f371f160fec02a93fd2c5a3f0c648825f264958b6279856307960f0c7d58f3708523e2ab14d08b0dc213cc1e583c31f563cdc2b18f8b2c520e14b0b90530c2658b287ad0f514d958b623194b105c21a24b1646158c2a0e3ab1ec4c70d1d58b659c8633167958a684583cb07863eac79b860b0dc245840ec831329ea0e2a305c4f30b3a5314866962d0ac6129c79b860b1f15422e1e1963d078e591453983c72c2e59145318f3b14aa29d436782d1078659041e9886323f2150453591992c9215b42cf96291cfa422c8d88a70ac930f1cb0b95b314c559161e3964524b9591e2e8949cac8b0f0cb0b84f327fa15048b29645167e2e24560934d16e63cec36796470ada167c84584af09762e14193868eac8f585cad98b3eac8b45942a0961709e60e54558839f131a3dc456186c32c2e2ac479d8ab909e64ff42b6859f1cfa58a4b1c8abeac832a94b208a5aac8752741c85133880e44cab20c3951c4d58fe30a838aac731a3c34484cb0ea1439e8739638ac7b167486686d90e12076477450e7878e439cb1dc53f24b9439e1e3853f27120f0c1e383cb299a3cecb1d86e109e64ff429e962121ce014c13e828120a616742cf93db2c5202f4992805b23e60aea873c53f0dc213cc1c586b306a658b4a65853321ce559c8f98033056d58ee37084f306a208acb10838aac730f1cb0b853f2a2958dea2a8b3ea90b0f2c1e3910129094f6e1c5838927b656eab14c325065653dab0bd6172c5214fc78c96172c5210749f783c3078e0f2cb0d925d09e64ff429985d1278d58d67008291062a509ab14d61708da58a2b19c509202e56f2b18c39f132558be80b8362ac5b13cc2ce90cd0db21c248be962b83b253d2b14c3c32c455896b109052a12b102425a84532696142402b9094ac4717442fb8fa11f4d585eb0b863907960f1cb1196252c4f254c0848b48ac4b18e453656238c720f1c53686390c6a2de41e18af716f60f2c875839f12a62d244d18409281e1ebc3d68779102256f47388235299e2ddab10c52d1e6e3eaab0fd1fd14d914be2978b7cac3b036c1585617878e585ab0dc59d298a433436c8f370cca414ab0cc6552989585e29f863916f629b431c91fcac2b1acc02a8423273e08942fb561381f6066ab08c4e50afe1462b07c579241d302e1e980588f871b1c272856f0dca1f0c28c4adb8d921b0c56d4aeba6061b545754ba5ac1e2e9425a8c0aac1f15e425a8b94ab1f2f0460c558b8226047c01151f5827e47d28ebc6cd23ad533622f94ccaa1f1b14a874e4b8c66392a96fc6e725bd31de63b8e7eaa530384a94553f86fa562aa5cc3072b1d38fe070953e8edb07443b6416b82d638faa4ac5d72929) (q (ReplayFast.packedGroup 6 0x1e043f395bd1e923a9c11c82be92874b9499e8281268214fc1e78b511086505a476c6150206042c1f584e306860f1c93a83910a7e49c480d840d0f4a4b143bf857311da456a30ac0110206042c1e583c31286550c44988950dba43b48fe86150502344ca298177007e0ada4a1c10302160fac1cf89a31922173c11a85f5080e49d4b19853f133523de5b19543133d23be4d2964716ed138e1f5810b0206030c00883c716c205fc5b084e30742491c8d388f705024d041e7853f282e2d1c421c7830f52406a271c3a116c223dc5b786c50a7e2d1c26f900483cf079c40444e1846a533a1f5c3eb00220f0c0858103078e0b445798aef203658c43d696411022138457c8281209e525457e44e18786004408183eb15de2bcc86a901a87d70f0c08583a109c10a8e2e794848217042c1e380c3020600441e183eb02ae497452d8a6b14d21b840f7817f1cde1d1c3a1874d10161dfc3e88e791f360a8a1f5c3c711be0f1c1e18a5b0216030c00883c70206138c9f58f2f02fe14fc8ab901b0f4a1ee41f590090db24b92271c53f00220f1c53480c30dc2042c081817f07d70f1c5358a6520361e943d687b90efe20449449009054715b453a8709079e4e9c372410b878e0f2c49d410387960f1c081893b09c6069c0d0816303ca0a8c370810b018600441e383cb020604041e18a6b14d2299446f81450c2a05ec1f58a751caa40221f5c3c709be219c4318a6b07d629bc7388809101e20443d387bb0f2a1f348578f430aaa425420384550ada298c24187090e0a036c1f2866124990fae1e383eb14da103489084552b910fae1e3886710c629acaa191e51d3229c425d8cd907d65182271c103078e004453480c314d6138c0bf810b14ca137c7f88a7510c6210c15188ef1ce21b94537869b128647945384943897616fc3e4878111d923be40488110e8a1eec3e681ab1e864d2c2df807b08aa4b6c53140d781ae3c12421c103078e219a0cbc19b01fa007c0cb4615ac2606640ec8f7885470a8c1e3810314a9042e1e384ff21ce0f0c1e383cb0022030c080810309d6144c42184110216065e37096130332065c05c81db2662076430a843c821714fc108810b09d6559c28984110a7e408499288e30b064162471d3250046177c82c484382020f0c00883cb078e030c2718103108614fc3758a6d2a2a221631c960890970024a4348438a7e084408584eb0a264f2c20e963b298e250a081c2a3020200441e583c70786221447784eb0a2614fc9e5841d108650844a1893f0206238a421c84b0206210a4a1c4eb264a41647e18f5f0b06066405c81db11e310f499848ef91de22142e8949d24e123be1e5888509c60d0c37586b9002204244a784df073e2474aa1825512aa1b1473888090f4e009c85785cb2271221600883cb110a13fc0849627129e137c1b091e1081a1eac3d69606910b0f2c442853f11de23e4081895291df14fc1e583c711de35341b0944691df0f2c29f80c3002223bc478810312a2253c4ad839f231e250a478c0c3002223dc47a8901073e250c19688c691df0f2c080853f09d6144c061801107861b6432a8ce319be1c1435985dd0bbe15b42d3852d033203fc1d088f710824534011956711dd22161e580c300220a8c0808b47168a221444395ad16922acc47886e1028a0d849389447169a0cb44a18b512b0a19541f183e50e0a1a349a980df1d4a05ea4a1c5732362391a476c66520de360ca5844e387860f2c1e384e285470f0c1e383cb0546138e4a18a5b0212040c57784e18a7e23b2151c3c70796030c6b884e100221b241b693eb1e5e0e5449d8e7d0dca15cc97286d910221f344048781021229ac534817f28e20f3c15144e1818600441e583c71ae213841b6810914d629a453884df09c64b941e984918ae61242271c17f2b0a0f3ca3884e30f0615b4405905d1ce229ba6b8c36d27b535364ab8a71020623f2671c65529a216b43144ac3a2aa29a252cc1d31dd124f61f6830922fd238618b83ec907f0a2c7fc830705e1201615e94b08e1f007c00781308b071acc358814901fd156e5618399135515663348f3c89c7418ca3844e1872a24ea248c17f2b41030e2a080c288e304247b243b19ede0c4c8694237815a4c9411b41ed83da250a190c63304890a867e38eea84db091c129802283f70324190948903f507b60f6895a846f1b84136950883db0f4c49f41e78f4e406a061c53d00220f2c1e383c305a2030c2cd853d03da079c8ac8109267a0e8436c85930e1223d447683cf20360d0c0bf942f0f4907b629e8a6914ea299453988df0db2164c38294e30f5a2044738866514dd079e29e8b69169e00bc5c48e2720361b642c9870902fe1e941e794d281870f1c1e5859b07860b440618a6914ca29cc46f910b29c5030e2cd86e721fe030c5b48b4f005e389c44e88ff02fe137ca718e5b1eee1e943d781e703da1ee43bf874d0ef215642aa94171ea656f424883d508e2338a061c59b0dce43fc36183a111ea20fc47888ed02fe137c08485051eee1e943d78e050f721dfc3a687790ab215542ad94171cde3d4cade858307aa11c401580c3100900461e583c300224f4479b858909e60f1c2a0925d27121b847c590532c7e0a041d8402f805e24f40828103150500be48688c102122382008c011005e1b841e3963a802300bc37086dd0d82) (ReplayFast.packedGroup 6 0x29c1398b2f16c2013c3b8957101421b7c306837b06da02fc06b8d131b7e05dc2a285b51a3a342407581389b7f08841558035000e098a689c221055600d403280a704e62cbc5b0877101421b7c3068dbf009e3a0c7e486b70e8e03f46894dbf806a019413180a50142013c99283cb29ea1c3c689437b86f605145d68788965f088401a82ab0ee201940538b2f04e501b60368ea09b3b157425293929b1f05fc96c4d83815655826bdcd6719e2068c6ac4d718d761af45ea4adb8d8e2b6a6b2ce030a2535368949368933b2ad45ae8399133934460d1892899c71b7c63f4cd9833203fa63fc34707112fae2728b44975b1adc5c7c4fb09f2008a55dcabb16f60e644d14b7f923a24fc1cc895896c300d413485cf28c51bce35886f2968f1c1c2d94b2f8442431c76d83c704d129761cc8abe92a302ec33c494f8ba215647aa494b9716540c2fc42998fb21e543f285ed089e0a643034943817211aa071c05f0416038a47bc8fd074229c247acbff086230da477c6e70dd62cba476cc1b17e615e461948438bbe0b1431548139c0218aa3f3cf91077d1f4627d80fe8f5f01dc87143bb83b20eeca7a4793814e02ec7dc4791971e10345d6478597d6307a3c1c5dd0bbe562a0e5ce4d25223dc2025c1c3039634da024c049009634ea3b8c065014e0a223a6c3731a811d1e027803329551d0e346870501b64d62392c10f03751c7e2ee84690c611c6e233858b0acd19e607084d68c2b131c347848701a6155a163c2c7284d15d6207919f2ad115c635786b30c31155e24390b3090513a62748bb10c7a2922274c63b0c72287a273cc9105d21a3a226d4970b550bf6722879108990b862e6905085470b142ef93de848b1b6c2c687088487017c15841a988c63cf20cbd59d0c41040e272856f1d5d03361a98edc81870b1403dc5df046501be32a8704804f1b2c2b98e5e8023065c2c140078206030c5b980070022040c5b44007800e591c081806f169e0a8c4d4839d0a7e23fa003c1030aae2e140378b4f09d60f2c4ac82d11c4e05fc44e88a101860a8c5bd807b000e144c29f8101042223fc0f7839d035226a43a387430e9a0cb43ba877f0fa256f4a0b8f490b7616fc2f382fd0aea03346b2400782062dec1228557170a0f2c4ac82d11c4e05fc00882a3080e001c344868705c216b431640079702173431f8655000e2e2411f8d110fa617b2003cb810b9a0d0c44e88a10dd21afc31f865517121b2c2b993511a2220ac41687d30f02009c97587d70bda1fdc27484e70c0a090c003407b8206155c5c283cb00de25641688e2702fe2d3c374824502062e042e684eb05460b4471383430d7e208440f880309261d2c3ec9205057a17a411a823f080e26a4289832d02020bc403d81ac8aaf040c0378b4f05a2389c1e5895905461afc2ab8b7b0c6614fc25d916f11fd155e1e5810300de25641688e2702fe2d3c37482a30d7e12ec2ab8493201e0af431f94268aaf18d459f821d882e3c62037c2a302060f2c1e382d100de389c0bf895880df137c27f8e2712b22274a8588432036505c7a487a50f5e0bf43dc874d0ef21554aed95bd0ae215d40f8821d00dd138e80b901a89c318cc45943eb83de396a1ecc6e90dd629721eac6bb0c665642151c3c7020629ca122c103078e29cc06181030796004412286dd078e0b447138b69068605fc151950b169e210c1d783cf07aa3d9c94443d58ada4cbc3848b888643137c3758f768547040c1688e27048a00445b4817f01862dcc36e832117120f541ec8653170a18cc31a8b7b167e31fc29f82a287b352c479e82bd08aa3d2472c855687ab0b4471386eb0d7e124c40c82bd1a2218fca58432182060b44713824500222da40bf86dd07aa0f3ca0b87850cca1c1479e856d08aa3d3a15fc4bb22dd0916081823987962562085c2e705de17e47d1862e820700441e583c70206042c1f58239129e0e7c48e82452a86254c1ca859b127e14fc4a5840d23be58cc27095cc848b255473888090b361e9c29f901b129508e6008810b07d61bac081839f074208e40bf899f11ea09145b286c51ce2482440487730f4e56f415f8b630a7e2d148998508857f179c284853f16890916008810b02060fac1d0823902fe23d41e39153073e267c37588f70a7e2d1420696332c0a08d431994cf16cd08e6085810307d600441d0839f078e08e48a988f5133e09145b288f705024d041e7853f282e2d148ee8782848b267c1a186eb05a21b14738920910121d143b98781035a56f41d78f4900f608d401582bd05fa0c84178832d16cd08e6085810307d6138c1cf82d1057e08e412288091ce223ba122c3430e8a1dcc3c081ad2b7a0ebc7a4802b05fa091211cc3430dd6221430a95bd0472090c1ec88090e8a1e0473781ad075e3d2433c82fd0e490f661a186152b7a090c375888507420e548278e7111f61c6c3a687871cde06b41d78f4903d219e417e83d90e3d1c6e3d7901b0a7e2d2a30ac6eb0d721dc43bc877f10261bbc1d7904f1ce218cc1e78b832b0a2dfa15fc10302160fac27183c705a2185447685fd057e1bac442839f0d72250c3f383cf282e1e0c3c287870eea202c3c9874b0f7e1bbcade86e51cde06b42f382430d3219e42aa87230b6e1c6c79984528fcf1b741eac6650e0d0afe36185730afa413c41380c11cfa20241ea864f0ee6))))) (q (q (q (ReplayFast.packedGroup 6 0x3d6a703c0151c0d452e00a92f4a28b0054a295139802a4dda89ac01525e51d4600a87509d3f005474f4fc9802a3f22899c01528593ace00a8eb29fd300547f45129802a5532892c0152a1143ee00a9352a1e700549bd4f5f802a3d7a873c01529ed438e00a91249db3005476c50c7802a51aa74ec0151d3942ce00a94428cc3005433050b1802a453a850c015273d427600a93c6a12b00549584f59802a3d62842c01526b541ae00a92f8a0c70054992505f802a4b9a829c01524bd3dae00a8f6a8ffb00543fe4fd9802a3f627e5c0151f950c9e00a83269e8300547a04f45802a3d123abc0150ead38b600a8e2c9c2b005470a40bd802a02f2011c0150045380e00a8e02a08f0f7478f50358bba4a9273cce790c5d39761a783dd1ef1382e2c68f709137005432a8cdf08c655e444d90252b960b0c1938e5d1c15409632a84632af231e411886ab20430c3cab6489b802a02ec05480b91135405e32a87670e0a1ab435586db0aca3ef4a114ff18db258923c5c78b11493f4600a86db0e120f947ac4fc78caa16344528cc10ece1ab436d94231f7a51727d1c5cd0da24bfa160c2c10acd3e4623195c89f170d1cace4f77881e014c34b8699205a42c27a9c2351ea304047c04f4f802a407c2638599064e3ffa7a1d3c30d113cfe11194229e671abc359834b1e3755b47279422830b175c0c24ef3898e3abe32a86869d5738c40c24ea785025252752c0152a0e3d148a54e59861e08c472c947a912f3c5c44b94229d43005432a8687284a337ca9686291c5a1aacab64e57a15e395c2a94e799cb21ada737c01d258d387ea518e1f2b91396e03f81ac9cb31ab49c98d9d1e3539562eb86650c61389e2e691849c27103c3c44d099c261ab46844e1388c6174431783b91efd37d62088de9883232fa237c0151efe06447b88463291e3934265846f0ea20b2c31643bd802a3dfc0c98f7108c60ef4ad7862d0eae132c6f2c087090d372e1dc85689b7f107483585129b5b026c81e80390a2535de04d903d007654ca6bad3bb1a8f034c19c4d3b9a6e0ef47bf4d3788c6554431685d71de534767b8949b0d62344a684c015078a531c2e88d092a9d344e231955128fe159a684d55108360b341db8bac99fb0ecca134ce59f42158a667c015171e3aac0114cc18b1a1ac435585630c46229265fc01508463dfc0c9955299771bb434e905f1ce1326e35b8769802a1da264bc20b1c5d2d863328f50914b1634382489f802a092497385dd1759226e2338e0a912f1774a1f48938cca416a447c71108b122263748e1290e70ef40cc42ab8dca3f44155486d81da053a431d525029d21663418fd10dc9214e64781671a6d1d360b0815f192d14ce34a869f2009094626e95f483fb15bcaf741f989be3f8a04ec1fd013a07e205ac40d0b9a443c059d14521ad028e35a851280ab1ba440140538c7243ca027c6390b9a504200ac0b50a66005405180b300a6013c15c833904aa224c11a825110c6015444f91650e9a502c9bc889684a3094429948418536326a128c053009e005405180b310820944a6a4841802a02cc0518053009e0ac41e383388e9b005491e889a8a67005405980a300a6013c429833b1fad02d6029804f056e329442940b186e20dbc69d40518e9a369200ac0b30162014405a886d22ca218c1e0887307ce005445283d31a8202d48b2886310da0f044398015114a0f4c05880b307ce014c1b98da4802b02d48b28863078202c405983e7002a55b205ac015113e02cc058805300a2013c1c5838521a64214a05834f10c60fb41cf8853284651ec19682e30561005605a8053002a1aac29988970ca64ef2299c533111e21042a680b10146014402783c90426501a420c89f111e1b0435586d90dc2229443686e70732214c1e388592bf240944494533913e14cc44486e110da0e6c2a088408a67227c355805300a22d8436d8385114a14cc1e787ed0c7e0ecc3154b6188620154029886d1b5a10c402a805106e63512597c40d09ba40ba582cc790d623dc23c4c6bb22691dc6205807f096a411a3b2c60d198250546f647238c5218bc18894808e43523422a8dfe8c1b428465d8cbe89cf12d425d8b0488df130c26594f686f7105c84e42998b9a0a62155c635206909ce2ea82210bed09a61f2949883930f74ab6413ba49e456a075c07521f502fe6a48d7919fe05646984029809e00d411082ab00ca1dc405080a7015209cc014860f017e0fcc9928d4d087500a6110803505561dc403280a704e600a407583c1006a019467194a31ee902fe01a80be82732d9c5b8856f16b503ae027803504420aac0328b2f01421dc405382730c1a00a41a38d4d0dbe2eb43c480bf8bea4202042d40f021258ba014c04f006a0884155877100ca02840538273165e18341348b61010a098c1e18028810b1054955402984420aac74c803500ca036c0538273165e098c1348b6109ce013c3b8957101421b7c306837b05a20db406b80eb005233f46a381591aed00a601a826305a255c40ab8065017e029405380d71d3204e469b8d7319ca039c014846f010a1c8c39d813b039235e43b28d6c88df11b423794dd1ae904e601a826305a209a4ab8815700ca02fc0508e99009e0db409c85b5097612d42a28d4d264a104c59e41398e42039c09c4721999e069c3908f3e81d70884155803500ca) (ReplayFast.packedGroup 6 0x764439566d8c66187ab35c4c70915185e30b8c76a933174ca4c4d718d7235c2978c4ef25e157be37595eea2a31aec8a855638dd256a28a2c6e122890bce06282f28d231a44ab1473384461cca81dc639207559a63628606a39f1afc8e7410d82b60432b33d3f1170159961a3938c88ef18f423b516fa9c245ba76cd4c71db12b8e36186c915d218cc5714cc39bce37c42238cc2acc7376465c84471ba5595e36e86b32cae4212b30c32505650eee35a83bb28b9597e7418041084d240e206840b1205502e36b940aacbb1adc741850f22cd596e35a84f109de417c1b556598a5e18eca864ac5881a2b1257fc40d08162bfa046c08d00894cd699a8b50a817381ca054d83815a360ab2bc4370c4159561a386df05020e2c0a492e120bd594e35a92f11fc70d2c97a95672109250635c879f1012413c90486990d9223ac56a8fe312812fae5f58b4294b329643844ee789de4bd2483c39b120d352e19c828e867b0bac19e4be989ca15fcaf74a5d94ba269a5f1d01b1f6a2fa23c2cbe30f0933462d38ee695bf1b243628ade999306442b4428f851e0ae2662ccc519a233246a5498bac96262a564c6990d921b145688ac923c62b7a56bc6c515ad5946b228abca7e32af41ca8a6ea16b0aec15c93f12169593e1cd893eac9b082c05e564b8732264ab24c6a30bdd2b5e36386c915ad58c603f9630ac8b0e6c47d5641898e105cb1e848b0eb617eab1fc4f11c2906b60be81aca9ff53fc55f43bb8b1a0eeaa7fc39b11f92cb698085c892eb25d459643bb87761c220c6c18d29fd504ea09882aac771b0c37b5631820a332ab17c69f0a0558b65c7818f0ad158ae1cd88f8a6b3029c9ac514b9c0e452ab14ce070c31589e1e083e88873197421c861aac4b0884145525b816e496ab0bc1df0b5553462f994d0ac2b02a419c547fab46541ca3f80bcac130c2c15c56078656017c15d531da2ca4c72a8ec3e52a39581684185f4ab0f4db4ac355dba84e3bfcaeac66b08d5574e078812a81f303e41c450838b9e420c1f99244ab5f24744c9817f133d56b635995baab470f8c331906e9d5b3ab48eb55a18a86487aa69c5cf0502420ca6980ceab2b2cf431e8a0eab2738148eb558ba67e158aac3d4d32af3480c12d8022a8eb15b4a3a556f8afe39422eac5d30baa4bd2a7bc6ab0d661ac4add80ed029e02dc0ee94f6aad74bac70a5159a2b229924b2c9650a0555862a09388aabb080c0bd5553ac7a0ba47a644c5899a1314790554d8ea21a2aa95c5d1268954961c295099ff24d5431555038cae41c2a7ec1492b7548961459355244953de2ea828b2a8953560a183db07092ea653b863d13b92a1e994838492cb137c26e8a870d4e137c26e808512c928fe51f863d1751534e1f985f4a9a3142c35b54aba56639aaa4bc6b3292d528e1d1891ca92f1aaca4b549b80463d7ca4cc4130be93dae2fd84131ed54ae695c85f6a49f493c5b7549787160e24139938aa9134fbc20b837b0bea17548bf548784e639daa42c4cb098602f2109c0a90172084a8f2c6db07ca4792a3fd165099a1a3a9fbd3f711f551ce3759000a8d70424afa546589961a3aa31d1650569518615e8f82a8a74ad42ab4f7d879e3df2a21c021001e099a602c1d707091e163c28c04a85f1acca40862aa85b08c4316542182f653f428954159f2651cc85e541189da42eaa05ce030d6d501e279859f26614ad605292b4a7e7194c34353db89da1ada9e3c0330a254ef670190f2a74f05bc1c5539f82860e129bdc3e301793f660078fd8a5eb049c97a53778b62076c2b452858906564c2434c17898e305ca47460f8d62183c29d4efd80864a122b8ce77228a4d048e4857100ba196c32f82b7265200fc0bd45d985021b7c32d905d0c32186c2ec8efca6d30a0436f8d7ea6b7046c8d852e789da4b9a9a9c05d056d4d4602f94daa69b078405e532581de066a290c42b026a1482830d06124254bfe3759400a5f3082c7f442dd8c7a0b7297ac11700454bce36f828125d647ec89a52eb86a64fca338c1890fa119be338866f01794b9e8f98eeca59f18d496745378a6e1ada96dcb8f22694b5e9b69390a58f1374084962f0a0947ee12b9564a29703cc8fd44f589ea452a2c8c3d30b2215cc0bf9594a47f18ec91f52c582220daa958c4690c514aae2b987fea0eb199c33480bc8947199c83a84a31e790c8e03f8322a54b076485e444da0ba55bc2264f4f8b2e3d3a951c02902f539667e4836a912f55b43828e59112d3aae33285d72b921b5c755529189d6452a944c4071c6d49d60908f808877199421d527181fe497eab380229fe316747f8524d864a0cac05e5205a8f217228fec5c928f23ba221dd0b70876528a712c0a71c4932160b0815b190947d605480b90419428e85182128b4b169405e51e58b321c228eec6d90b4a568a730c56f1cc140562319014a3730f8c96b51b1824644a28cfc1dd0a753c1e15b8f070565463e15b82b3006e3c1a8c2c6b12ad5065e35886b5032d35960698098802b00546b247af802a1eba075c01501d52eb600a8bac971f00545c746f3802a1bca6a6c0151a991e0e00a878291c70054471426d802a09b28bfc0152b1508de00a8236a2ef00548fa4763802a1d8a8b7c01522ed459600a91b8a2ab0054ad7514f802a55728a6c0152b0d33ae00a8cea81e700540794f5b802a)) (q (ReplayFast.packedGroup 6 0x37ee185833897a314bc5e89510991f383499d4c85990a0c54b044c858ce658541474165aa8205946428c8e97fb14bca889659266a10345e8cae72419125624a82f2979b1b9c6fd48dd97fa23725e3c6f50f0a493c2e685ec8c37186c3cbce3f0571114622887970dc92e565e88bc724ae2f325c6d01b1f6a560c5ca4a15971a18e431d8a14880b11a42024b91979e2f7c25c8b90ac5732e46ed84491bb100966598cf31ab600926e8c6330c722ee2571c52f2a224cd420685090f561eb43ec88110dca1a5c57185e89927107c2678dd1191b32346498bd49ba337546e84b8d944a18f45c654bb8c7618e4500430785760c1c15b4c458d564d8a4ffc01f08d22e3ca6549478dce1bac6228947161201fc4ff4ffb8c5e5a843144ae9a88e2ba47fe4c93881210345d84c8d881610345c84bd7aa6642843914b938d72286c3cf880912361b9487b869117ad246e442969d21ee2e4a48cc05f26b9211629f8adb16364822246c48d1232245448d8912891b2114a7f94112c8a123448048e791ce23fa644c1ef16e5314e6638b2091d718d43198bb091d30844373922718a5239e413890091cb14cc84d48a78d62535c701487d9b72370c16a8cf690f318ec2e6918082cf0fa480c8166909330ec610857917f5211e2228dd2908b23a447388e5091a23aa41ec0b71e1a0a3a41dc40d166116be2d985c882cf21d405780ab042216bc0b38161191a229c43c8ffb10f9059e41d8847109220f44198591108905860b0816702be32220b0cd3302c2324a1a4c349210a55ecb5851818d764602791c43d1e4610a405d942ca7374f242eb948d0ca64e6aa08c9132c5623929b1d3630c514e66850936328f94b7600f958e9e1b02dc0528338999b331c45f4b21ac9e256258bc0b7014a0b3c9e4862b05223c341584ad3867252ea520c0b706720aea51ece0f056128de22093992d4928d64b18b1114522e445e58ad300fe05fc66649fba3d657d24fcc469282125ae372920910121ba43758d0d162d24ce36c866b25b9236637486eb16310fae31b863311b227e45128a35147a0fac499493592d62c8246dc8db126a27ec5138a4107d628dab58c6b31b5e4212b57c6e90dd62c5ab56c2cf158d563e23494caaafb2c6c7688bc517c2258c5e58be91621467e35786b503c2467a937d4d71a9922e6738904f117136f62ee969f1c7219ca6d7c4610c5d3586937856483f325bc48a8bdb03f2304260dc40f17bd183e30784f4843f37746a48daf1ac2087c6de4a4789723e924a0c94121ee28763758b249437287431b86350c66286a50eca1d148e18f45d74a1d8c7218ec50e4bfda49e304c2b78bfc91bb493c61148d792e62f7c60a8b2b12320fac61248d58c6e18ec61848d1978255f4ac7856f1805233e5288a4b07aa27fa45ec8cf117a234446b88d50b222372590c6370c7624424b5c6370c7625ac60d8b2117a60fac60654eb9e12343a891d00b0ed13c868458c24921324243b24cc5883e1d9239ac735053e33126eacdf9177212d46124dcf862e3c826e2c52b0d6d24262889364889727144ca89b71252232c1f589ca888f37144848447089637526e2cdd1196611246e74d0f8bae13d2658cc810e6a111c66a8ccb1962068c68744f5a24613d40114d1b88523c8c7b94d19889611246e24cb19a32111c68d4ca78bae53aa169cca319620b4c65356ab890653de2148764996f173ca7b4cb58112135a487c6530309242665a8445196d223e4478726920b242448784b712095a9671896a4ad5338c47f08f72a86350c42354eb59d6a294a484c4b509762422b53d53321423bfab52cfe10c614ee6b4f8077217e1da4b3993b8ad4742fcb4f4ac7aa7a18aa562cac5158d5a8618882cead3f18ac31680790ed1567602095d2a8af01042124d458ade39a2429cfe108091d363a688529a0b2b5c9044cad803e003c0954cab9e5238e4ace4c838d7a0c825f6ccab088a32b20b2cc8302ca05846824137919626fc4c88bed026e35125f6c9bf0862274a5f2cbe517d92e5e25b84bb172d301e359840495a72f1409b8ad29803515ca3687088fbf1f7c3d24bed97da309c2bf8c0697cb2f946008c068ff31fe434152bb881a4aec887569d8d7a207c3ec840d0bd21a8c800569b896e102417e5699820a15d62e68574ad2f459434756959ebe418c82c5693898e3d3c2e4424587ba0912b48c6db1149325e8f295a5237241ac64b80bcad1f254c0bf8b62ad1b0d3ca6690629f8b3f14b45ce0721e55a2636286c716b1426e34892089f3b0c543834ac9a9c2426c7bd8113023e3d7a556c2591f3a3e3a554cac92411028e051836a954f2aa45568f77154d5a1e3e6960eac7f5384090963ead0b202440587d522a15a0e0bf9120ad030e644cc567f9f7a1c2ab3ed1650d1959ee2038f92acf31b5c1dd86b6a167096485985fb0012006c80f842097d74c2c5f550b3a1660964b3bc6b30bed58fe20b85d525e258fc28956758a86455ab39d4991c2a3daab38c4152109396e4a98a0b1cb62ce2a78d1e729e208f44ec5233a4662af2b37c8d30742276279cc4291e712e9e25d8ba68b4b169c2d24307860e0a42b20d64f117d17567bd94e10baa426a8b7c4310f8543c68788b6c9fc71ad47f14357a2de59020c6c35703191fa635f87e88c1f1aac3074aeb8d8e2baab08c6cd2c210eee35783ba90e7) (q (ReplayFast.packedGroup 6 0x16c1f483c91436107c0f6848d09ce175c7848e0f0c56199c7e7884728f2134c759951889cf0f041e385d70d6a1abc39185411c621872246c52f266a54445c9840d0d2a44120f6c41f14360fa44678dd3005707b499a84e715c5009642284210782175c78483c707920094abd94570056044408e8023290609ec67a89028057175c6b5802b04fe031e67a82ba805735ac460848c804b0f241e0805b108a10840808ae306ce16d41f483c7083e0094088811d013620ec679894704f63634015829302ea05b40bb8d691a7e32cc15880c71e1a04cc6ad49478136175c784802313fe251c707862f0c5611949c98610928f17f41498da304ea4ed4481c177056109d6b5882751b6d20ee1e483c107d20f1c422810115c6047404d8947143635c46468803101615048ba4161881620ea012c8450842107c1e38a1b07920f040808ae306ce175c1f4959b195a233c2a586dd004a1adc707862f0c56199c6d040258bae3c2414986dd09ea1adc3a3803909e60ac49928f0d27764ed47108ee52d62058401248cf991a25041cdc90308160e6a422c2591e99108602d8f090a86175c1e083e9078e0f24210853d2cb6144c2038845046a09241b286b70d8225842ac91331c62582ca33845d08c611f42d78fdd0c56184446745af816e470c2d748cf8bfa0a4cb1596b31df115662eb85591fba18ba422c4211e12596c289805b0a7a0f042a185d707d20f1c1e4836b0d5e0d2c1a696530e46054481e90a11c6200dc0c282bb0cd23c347108f3118fa550466644218782016c2a183c706ce0da4093842104f63c1a246ccf51ad60ac2210c5d71e12380c210862b1c1e0b3c9da80a7179110863088f0680b7108402d836504ae096412483c707920f04422848d119e3c0c56dc4250d5655ea467c23517fa10cc1f488472a9250d405380e101b60a3a3edc7db0d3e1eb48f0448d87820f1c02d824908422114805825704b20da411a83c925e214c482f8407147a229c80583e918c634a4246853f15a616a44678ddd1a0a2342569c4631ee258b49e29452919f16a46ee88d115b6233a246c211091a058c6b64a3dacb22f42422c36504ae09241e083c729d6175c7fd84630a8a16a41e0825920160d9412b824906d208d41f483c7002a380c20386b70a9a1b044b08ddd11a22114467c8d117ca1b94319863710121e1446749618a5e5964906951088430f1c02d8259099e095c1248369046a0f041f48421088e14c45fe884708673c8c21985dd146d14c64538512888f108ca3390a10bba593a210c25906ca095c124836907823c24a7585d70a8a0054a3390a10c5e1564720405b888e0dac1a586b30842402c1e383c907820d2402d853115a65ab431593bb147914c61e483c70842402c223836b0692016cb2983c10d5e1ad4359872308c6584c7a685310a89016e751803700b650d2298c46316362e4c80583e9148200f42a78f1d02f614c40c2863f05760c646638ddb12a635c43cf87f10cfa5a744b04f1d9c4a388415d4ddb998e5732520c45d008a021c5208dbd817a4eec15d4b938a5e4cd4b2c969c888f111c5c985449ad73a8c3fd848a9927029ca1a44479726111c1e083c708663d3422381010842402c1e083e9078e0f24571854f022204743b48c93190a58ac15d96630c5203848434b93888e10840908127022e3c1c70091232d3e0c545634447888e2e4a649cea300be50d4abd9456888f0f04648836702020fa41e38c9315c6111a693d69d169d33d690c833901c2122a223c5d70dba3244acb854f0a4a05dc0c284472a520aea649c367194d319e3b48dbd00ee5a7a273c1052a811086210836b069a0d2c35986af0d6a0f041e3872309ce151428990a1006e0c1c48dce31030a19a4289854d214200dc15d8e211e1a24160aa817a91834eec15844e787820f1c210836b0d661abc35a8723069a0d2c26783e90792241421996ad277623042a7891b1436139c649491bac6a2f5c02e82b09183133c2898f1d21421074460490599220f041e483c7099e10841b586b506960d3435986af0e46286c27388c1083e153c482805d008a359415d490587820f1c35986af0d6a1c8c03c83e9210a10dc42348c194360fa4289853f207a42841088037123605844828d271ad633d463381a71181319e87b8900923714fc6ed44e7899e54442978f1d083e4cd487b891b081a2dd437584e718cd3c76289853f21420844aa0803718fa376e9d28f1d029a02e47f3442188422e4e2a28b2182421532210c4cf07820fa41e395c117262c842198c930ba254cc0208421250e0fd4b274c93883e211a219c4291e460ffc2198f5496432e4cae083c10792048409381170422133c1f48f071bb635b47008905244e5a7c590943319112e4eae0836702020f041f483c70dba32442eb8ca70d6e13cc58d8b93192557061b38101078e0f241e0950d2d6e3d34571812109d6049c08b8f0701363804b4f8c8b2b8237eab5bcc91194e2b8ab5acf291c724afab59c2af10f90e6e1cd8ab0ad6336dc6c682d719e54d3e6fd934f05652b4eb228dfb15a60c5415852cd831613e42348568984f4b346134fb38b9a180c7d985ea980f1ad460348479bb2211c6ed48eb91d6374461856a58bba55eeabd8daeac9f3d5405d96acac8b029c05486729b7b1da431280ad1b79585647796099c6e2dea706c5dd26c5) (ReplayFast.packedGroup 6 0x4f4c14840e5a66a54445c9852f2cb210348de86eb19764e6c594406b82b605dc1b4816700d6480c183406b87820f1c041810106d201ac0ad811d02220d9c0af83e9018a4ffc072854482cf020c1b4815b023a04441b3815f289a0adc13d85450dba565c9ff914a80d73d34035415f82ce00940ad83f902be0dac1fc815b02e2020c2a283c1078e0094157839b07d2059c2fe83eb083e1ad4357853b2852211a1fcc3c707820fa4012808302ce17f420f939b07d60e6cb3143ebacb212320b3c08302b60da408e93e902ee059a1cdc4291e46087e0108e0c82cf0f041e38083055e0404035841f02b60474088836906ce0fa42a280e500320c1a072c7690a4a598a041c15b0a86059c0ad812104fe101c01285fd0a7e0f041f483c707920a4c1cd83eb06d608d471180290d121a3c25082af010601d403b80ab10ea4064a7485ab147a087c66988ad1099020e0ad8121055e0e6c1e083c902ce0fac1b5823504fe0f1c75185fd080e4bc423684ff02ae0fa482f80e502f228f404143eb8d66535cb29439b878200940ad812102ce09fc978853f078e0f2415786e30736596cb29836b0d6e417c1f583f902de3adc07f92691e950fe60bd813d216a0ca419894850aad0fae23e86230d0d0e6e43a94e902f50d260c780fe84ff4ffc0f64167804a056c09085fd0a7e0f1c1e483c102ce212c77b94672cb6150c9cd86e31cb21acc1b293990e460d2401b827f02f50d261098fed285642f4838427f962e05520b3c12103da028c05080ab10ea150c851817b02bf388c48c415b82b600941a485fd04fe0e6c1e383c902be131c0b38ea3006e53b20b3c025069217f413f815f098e407c1e083c7055e056c1cd83c902ce470c8fa8eb7090e0fd4212800d04ae0a441b582b10d662c5c8b241678e7e0fa48e0854b0a5a16542c48199107600f421283f92af5057e0ad854e810734a467b80831ad9056e1cd8025069209fc20c92f1055e0f1c1e4815b0a7a407c26386e32cb6421435b86870c4618520adc3c1004a0d242fe839b04fe101c15783e9078e0f24108815f216a059c28b965b046a1d6c51e815b07d20fac474941111ce15b47b88fd3117917f612c85fc8c371acc1b5451786d60d2c183427f87360abc012815f04fe107c9438259060d09fe1cd8025055e145c425815f1dee0c1ca3383651f9209fc29e86e28a2f09649f3851684ff0f241e080250736057c0b38ef728ce0f1c1cd82af004a0f04183825722661da49b1415b84fe056a1cdce1907820f241e38025055e186c2a7839b098e204e2458ea32d550e6e39f83e91ba632341cd8941142a10244838ac48e7f4cd4297840d07d5186e0738349869201041b482af004a0f2428b85af8a22108228bd20327b91086656945687d7522ca88852f2cb2323c30f434986d200941a480332a363a521a4c36907920d24acd82af060d0d261b48025055e049c1a4853d0dc6546c7838e95060e143411543498792049c01283692a36045c15783c11e0e3a54700816705765a7c8aa952929ed0bd612c8257083e10941fa8614855f0f041e3939b0049057e01b8e1b239a3a520adc15b02c6057c681415b9a2e056c6994165926a0fac46d40e78146144c1248257114d01ae99a965911ca544202dc5df18cd00ae2e59180804b0f041a483c704920094219825904ae0d940b280c50792016c1b4823507d200ac0358d28818b3c0c56d841e80d7376442396632a92036c01482af19ee20346d28dc300d603140ab817902e2170417a8d6d1a8237740738517037e1cfa0b2c05b06920da429e802507820f1c12482570a624c441b282590792111c45385430dc6108463381651d4620347808e1b014a03fcae8848682cb0fa441e815301fe06647b885c102ca58aa210c7232d5a11f422e84630b5d0d2621083488bfb59dc1b544e7883a59c2210cf4d084200941e383c1083e139c1b596a528ad108601284e70a220daa1a4c349004a0f1c1e08e1909ce0dac2108f23004210ca273c3c707821acc1a596ad014e4eec9a78813056510861f4810115c6211caba96628693028c0908117024e00941e38f071c025a7cb228e95190909fe9d28c5284eb2cb474a41edacb6144a012c05b07820fa41e383c91e12175c4228421004a08d41b4824904ae0d942ac8d0f1c6200ac0f6957b08ba417c21288470992152c13a827f005202f409e955c84eb0f041f4805b108a1084012836504923c2412b8d0f078e156471883c9046a00ac2eb836903da55ec21288472a9217f41498275055e4f0431382fb90fa3be213ac3c107d2016c4228421004a0d941248f0904ae343c1e385591c620f2411a802b0bae0da40f6957b084a186c42341ed846a00ac71883e9083e211ca3c849b09a61d8406d854b02f63cdc0aa94770b82007c685402b8a5e59645749510804b211421083c100b6175c78483c7079200941b586b50d5e0d2c1a6872303da0d2422e84632c2600ac02e8a410b5a09d4101820b1b7909d617d85c88057118c2eb83e90056139c13a8e0f0c563f3c46085ad006e58aa460c3e91ba509d601585d707d209d4b05803705623c349dd8e21029a20ee63e8ccc84eb00ac2eb8f090bfa0fa41498a411b463a8c13a82cf062250da273c02b0bae3c241f4840714823a8c24585c7198e59044b6840d12c507b61e083c7004a0dac1a588450842)))) (q (q (ReplayFast.packedGroup 6 0x258680c834704ae245c08b81ed079213b496e89470845226641d8053068e3e0409381171131255636d89418ed21adca5482791c05226636d8917128239c43729689206a226447149418d722024460879e922f40641fc40538792014a29bd4452d5e48243628b7680a720ec1a3853700a61b7c14091c7070e07742eb8d8307823dd47b190750c55014e39f80528c370d1cae2846306d609247fd86b10d563dfc7b88f3712824f82029c3c10a6e186c0298b1b11d31ae487b880324121ea43628c13122e2f74a71897080a714dc029487d8b963fea029c0530d2343dc3628b828a6f186c41d83470db61a4414091c70cca0e1c0ee85d70c4214dc431469187821cfc30d883b0d22212e35c887d101239c4372869510061ea4425485f8dca4824407869d0dd614cc3f28605161d186e1e0861a90bb12b47aa461b90760d1c42f861b0dbe0a0489f91c71cee360c7ba81dd0bae41d41f6862101763e2a30dc8e910be20ec4aa84810dca20243d3885d00a71b9440486b921ee1e7c3758b251626186c0298b0890bb286c42e84630d5a1aac0adc15b1ff5217e41d83470db6217c14086651cee23ee2eb94c290bf217c474c83b0e7e0d1c35c887d101239c437286970d2a1a6440187cf0f5222d408088e906d522d62828b4a90fb1f543d3879f0d3a1bacb5785eb1ea621f242fc83b0db61ae434886ed0c1621743d687a9102239c437286c7145a57a45fc485d943620ec42f885d0c6e2f4c5f988b511f5217641d885d144a23ec515485f8c6618ec5138a2f10be23ee7da89471ea123a611a85eb16ed1a4641d860b0d7223a473886e50d2e1a54363880317e22f0c3e785eb1ea61a42474c6b910121e7c375869511f61ae440488e90f3d25567c4955f04fa4e3c8b08faa928f118c1248ffb23f60d1c44f8b8f027e4f847b88941a8f634da48dc6db068e47942c69691203a33041608bad0c4e09249ef483b87820f2439f80251076246448d853d11b622b642388ac92371cfc012883b1232246c4a08adf2411250641d80251232246c39f92092d3a2b4249ac5411a09246e01286eb1182211c20f8c6915fe2c342048b0292331b5c33285d720b64a9c4838e650b3218841f38e31061e395241dc3c90782009441d86198dae19942eb8619120f383ca57483b878220ec46ac9070e7e2352483c6ed0dd61a5446088fb95ee186e37284631ffa5a1411a84071c9a412caa4800d0072186c7fd483b878220ec50d8aa911d31bac34a8aef15da014c57b48e5943622ce56b86b911661bac76048b395f22bbc5788aed231a2bda41dc3c1004a20ec459866520ee3aac65390b71fc522ce1e088b31182239429f8ad7119d239e39f920c91cb230435c873f0f3e20247389650907722cc0128e1f078220ec29f8a1b1166236e4608d0490770f0445980251c3e286ca7f883b0dd6235690486c50d922af241dcaf315f220ec57648c18dd21bac57948b38782009480c84ed116656d423195c915ae23041e4827f2ca6532c203836b003a08d47fd86e50b9620243ea85ed15ee1bac467c73f241123062768125217522ce1e484ed20320f0401292dd2c3623044598121006f3e4c77b9467084600dc82f830691670f0445988c189da4b7480c80250dae175c9ed834b069a4bd4a65905f123522ce1e08a1b09da406435c8ad729fe5904372880910161f543c788b32b22454420381ed2176115457a8aed08ee27d245ec655284a1a1c9da802127ad22ce35c88090f3e1bac57b48ad8b1a330427692dd0aca59e445681b1826606c4a3c8e2e915b3e4ca0a8ef7084602dc78682911df9225e32a86d92c32225a43ec6e90d3e1414585484d8caa225a425cb65169623eca718954908f16346608e0b1a26474a41dc6e9263d1cfe39f86370c762de239fca0f0c66282a2cac3450d9e1aec37787ff11661e1c2b684db236a51c22c4c63d00a914e615e817d2b6114be5d9863d149514b637386e91831125650a863b0c7242bc50c448d942a42bc228d583173d10be2148f5d270614e47df43f98ed24f6a1f5c8ff1912256217dc5d104665a9a17acf3b08c63d52179c1890ed10abe2b6863f160909ee20791472ad1078e5f48b6882bf02ec148415b803a532a072c5c10107171c0f1906a80d7235452786331491012661890f122623072012c15b004a020c03590b3078200940ad806b07920f1c041827b1d46017402f82f5083e03941f482af02be0bcc42386e30cea0a4c17d8e2300521a2432c8e41083e211c751817902e250a402442fb85f61a24159865905220d2c0bb836a85f70f1c1e083290d0a05dc1b586b5285d0bd6263848b29f6155a13dc02502b601ac157815f0dc60f041e483c7010603941f482f32cc6107c17a827b02cd0bce7f0849d0d0d09ee1b3959682bf056c2a0806a80971d44b3e40499bba012c6ec8db919ee370c02484951bb901ae1e083c9078e0094041806b0bfa03940af815b0cea0fa4149939b0736059c124825706ca03149ff8847095e5524265848920961184011827b1c4600a434487510c4e188c0de813d00ae0fa42a284f722721b041798b4f05f625b45918ae1186a303c2c88c1c85f710346e942f388a236e467b8dc300920bec21782f284f715140a084f7148a03fc7128e9c82cf0dac35a86af0d660d2c1a6957b29ae1c8c011845d00ba2c5c8b282b11c02) (q (ReplayFast.packedGroup 6 0x18aa4aec52f0f2f0aa4b1e8544891b08c4589852f0d22095c1248053091a0f0409085310edb108ca3390a11c1914be1a38f892abe05145e8827d022213dc07f83c122c112363488369091910165c78404891b2c4c24082310d22014c1e0876d0c7e1964246895d16361e5c0b8852f27660e123cbc63f0f2e151429780c10fda15b41e785c913f305bc1c2495d8792095c12494e5171e2e7c9a38ad28f0b44cc706448d87821a44029876d04620f248db8b13055200a4347839b0cae1204ae1854502f613342e081431e6e341c3a88567207212323b6c2310d22095c02987150eda5a7c31586ab25d51db60298691078212567ef8688891b1db4297904f10121e9c904841f142a32c43c2849509191e16204840d12b914be29792088e2b0aa4344469180a608c41a38f8107921c5434887850dc2245c093811713fe238c03b807300f20284b4f84871d2a2f2248bc34707923e044fc87fb2b361b8448b80790c463534ace8039091527e659486868f0b1a4438a823107823e045898785024e045c5788a2717b9245e243848300723c0a348c2311f020d1c1e08b1313f21b845f48127022e416448b8769163622a43484be9846227e43708715068e0f241e08f811626014cacd8cad11322b8c5f48bfd1832314c3fdc7fb1791314e358827d2b362264622cc451f0e052c0a4812b0012546c3a84c45927a4e3ca8b9330983318b4609d3d70d0d2ff697d93630c56195c6d04ae3868e0f241c58ed715c52fa6279827d173e58847c34be3aaea0ada5dfce0f2d3e55d45e44ae99f02045c0938769068e0f241e084ed25ba4bd413c823305922ba24fcc2311f021e140938715144e27e2574cb9f03060e140ef8f37217927e61188f810f0a045c0938b130e2a2bc424083c90782008c4fc810116361b9440487450d2252ec574452faa2614ba5cac94326c51e162a5871584623e04080834707920f04589805323f604840888ac517a2120438a801b0ed22f74abd827904660b2421284af290a55242638143018a0e1424486e5079e115440487a7172a209c5df91bf0f092e565f18b94884b2fa4313842509052fa63469219018a122a00dc01b084a4ffa5eec7692af6008a5e8d1fb068e3e24aaf8d8304f21da46a6471596260f040298231068e3e041e491fb0242044438a4bc99c7e0aea38ac481158a2c6c080871497674c042d98757273d1c56372871524112e360ba85c88e2b285438a8b8c9133383c72793b511320e12562d4e50ed22b1435690bb08d2119c011827904660b245cf83852182050ca314b9fa2c24e3c2b24b93804611a48aa4b2dad3e01dc3b492b100452c4e02982310db62bf632a8cdf084355b438286871c5a5092118c3c100a6009432a84210d0e095c1248afd19be08c45898e03165a130c1b486d91e6a144ca3d85ad1e2d2cb644b884d16061aac706846528463f7472780b72a621d9a589c05315fa108401286550d0e2c4c594c4c70a9d2c4e1188249004a21345898b0284630da401290251f8e586479986550d0e095c66f83c9202e2b4ca3687d10abe3c5c9ac823088432bf402980250caa0f04799836b0792108409381172d3e383c7834b258caa337c09381170ed218a4b4f83c113f2405c23392f50b460b248b280bd2c3a1a32210c655164a1b6479a8cd1112e1c14acc83e7245a10846b54b25995a566c5928b03084235ac1834b038caa2c0c426868d0d564ed4a114b259f8e152257ec053004a337c32a8b2515fa0f04090965b1e660f241b5824904ae1a1c2898b29098616b4a3e4b2984ae337c812946715a52c960298b17804a1954668940319be4594a124afd95fa014c1e08aff804a092457f4b138d56383445e94228987195426384c3161e508c355956d295a1c12587cfdd1c9e02dc586c5ab0ecd2bfe32a868715fe2c244268b030d563834a1184651fba02dca988e4f0e152c262638544960721349eb8c4495ff3f1c2a24afd80a62bcc012424399be405c23385a322ca090c05e4af387821954579800d003a0d2cb4f836b1c1e2be60bb82b695e70f0432a8af306d604740bb81112d3e383c91682ce95e71abc3598f1a95e302ac6c194d7029e4f82574caf72d1e396a571c347070e3e041e08ec514592b7e36d83e31d792b6e13e93bb05652b4e1248b8f2b1e417a568c317061e18aa562cbad04f24d241194a4b8ed220ec35b80211c5528b61c58899a1820ac241dc769004641b4314862f0cda0b3a029c83b068e014c44c86df0502175c35b94a902423c24b2d4899878228b444c82350e7e14da522c0112689226602984ed203228b412b8249113220ec1e4834725ba4bd452284631efe3dc47fd8f370d560e2c1c4827d271d291622385309483406427692dd004614fc2a18ad328cd28f66b580c68d231a449044a2d9076014c7c08117024e22641a3805b20b2535c5168a1b147928b67c08121024e55ec5164a3d89021b9440486b90f3e43dc3758afc91330f0444c4a2f9f02048409386db07920d1c4ff8a2da5ea289e13c8f0693ff1044836954a91331cfc44c49618db60f241a3901909da586c4238463217615344a3836a9133258444c82350a6d17ae4ff85ea944b1b6c70180151f9204fc76e838907ca066250cc6c70d8a2fc24b0c89904ae20ec36d80530792586c48d89610a9927fe3ec880f2d121b924b8d6892411) (ReplayFast.packedGroup 6 0x14e35686ab0bf242ec94390a0801f0f1c00740378caa2fc4ab6400f801e00dc08e80530486246c861424380a6003c01b811102420474579865519be2bfcb4f8b2d0ed2380416482430c512bce029800f006e04842a281b18b1a06c42b286ad1801014e007803702420044a508111023a4c940298af3068e1b6c426965f1a2732340d14c1b98362ee2687c3451f452c96410881f0f5a1f642f786a30b9a141c5ed4af38022003c01b811d0242044402993252942107c64681a315fe2bca0d1ccf908ca35740d181751add014e70c8b25250e014a663c6db23ca541c8b280bd099a038a51bc4a70e09026e0228d65056100de01b800f23f6026c48d8845146e151204dc3c7006e1b6c4268c63001e211451b91fb0136004420f8c8d08ca34ac6ae81a519f128de8fd86db068e28dc68993da946f0d1c6874099880a008a01bc099006e1512156cb7b17022cfc5ae918d169d02664228037078e003c008896f013233041dd858d06d60ab420f8249236e1ab46468465146e158c6958cf9034e119c6b7876102f2331204cc00f006e25bc42283c7002202624b7c3c71e662bfc1b54099991a107c04c8d2b19f211940d381a51ade3574101819888cb25bc4b3896312da02d44b94037998e119427692dd203200da232c011078e331c04c8d0f2c261192687c3c706d6092412b8d0f191e39e4689c6b10bba40aa687c6ad0d56144ca3390a119ef18bc314866d1fb9331e70c94c709ce3e3a600c58d055928d61b580a30d5e24561a5891492ab04bc70c45478a2217e2007c00f06ce25540078a350776151a592ce191603576c1fa8efe946b003c1a586af078e323c4aa86b3002218ac643809b18ad2556007834706961abc1b2836701462456681918e8aeb1c8c31580a30cd641c2156ccdb23f9003e2a5800f078e004427692dd2032211415681012942045c093905f12aa1da42ba94231c022c922bac4e9115a0c8a156c845001e13b496e836b1f26095c211400f801e04041568cad198e00442ba490d8dd21bac34f96af160209ec585490b943623645c28d7116f6242c51a8b3f104247ac2079136855b003c0088117024e0ab44518954855b003c1b48011001e228c1e38a112942045c0938769121a0c1c78382ad1c02322a486c02103da380478341edad3e5754317400f878e00441b591b718ae003c00888a3078e0dac124825904ae1b6c0f694671075003e1e3836b122a0964008800f18c63004451890c922b46dc0088c56921b0dac12b8249078e596c07f883a801f33dc007490b92162454709890c99ab33448b24c5798ae23fa665ccd51a2a332a685cb5d1f6a2d3a681c2912b723e7245ecea1109a22f4355942299b7170c52c4c579422256459f9631169d0c8e1088322856b084435d90f118ad02668db8d651d46026404d82b5014e003414844659422256459f8b6915f605fc03f8cda801f1ab4355800f0a2618bc211846520e133de35686ab001e144ca338ef721420b3c336862899eb16641f34cf3a8da054c0e8920499a706640e781db240933365b48321169d0c8e1918a10998f459c70c4c8f859e393c05b80bb0cda323a659c2cf1c9e189405b80bb191f2d1c3864c89a74206740ed870a8aeb2dec5c08b3f0aea2d3a191c959167e0fac19148b992b223fc5c08b3f2d322d3a007c00f0d5622e4643952d0c56250c3854c87801e0034336866b059e11ac3174c858c5618b42ee846a98c706640ec81db0e11314eb3f85649287393c18783e70042250a617c63d0c6e2ee2008c3c700212ff6232866b0c512fc6787870497d309645e1c5d50a952e6628786b68dff230490440838cda1bf437f80830b912d4e273926496273a0c85240f380821744a6392871c8603cc5eb495d8db20dac35a961b0e4624cc83848b98dfa50fc3144053a1420b3c3368f728023211402980110ca641dc63b9369004922d6004801a8f0b0cc42ab43ff82220ffa348d1652c7919868f286608a771b1c3628b5317862e6495e8bf087ff1b841a391fb1f1205146c1938f1a9a03cc01183ff0a7512366c18b8f173d08c635c882124121eb434c86c5116900461e08785091a1a4412b8249046a2c4c029823112ba2ca413e82a907922f441b4839b068e49bc2e588170d1e101c5f4801117ba22e440487d50bda22525f4d019280e52125e8cb29055258f42a7495d8f0a1234348825704922c4c0298231068e25741e48bc9002e045c2a691bb0c2a58f432b8463055245940a38bc697932bc45ee4bc7a1a603fc474d5e707091e161e086910492095c474878500a523a61188b130d2223a44ae8b2984ae09241a386e124de0e2c1c385dd0292360c82f48e987821a44474805304ae09243c2c3690a62108ca33878491d30f0434882a9046209f4246825704922c4c029834712ba49bc35883c90d121a3c32b86230736153c99084cd1e5a02f458d88a911d125762a5848d8d22095c1248b1300a608c41e4852f090212344ae83c10242150c13f8a410dca202440788070faa1f947028bc7179219645e88bdd1652535a5e8c13f25d64f949f64bc98d0e16b49b1862d1c9e55125e3c407046a09bc15487150d1e18fc2d68bc726c6172c2f68605185d25762468b1304621a4402983c104ae09244ae836914292ca66c19544942b006c5ee813f25d64fb41c286ab190e07647dd89ff8ea2))) (q (ReplayFast.packedGroup 6 0xafe15a800f0092407c26382bf171a16642cb91651ffd0afe2a1896e856b15340248ef3001d01261e3804880c72364401891310410126007801100920ad429f80632b6e557c8fd82791c1e0afc0808111117201ac6b88bdd115621ec19088ae9173557c13c91fb04b25a9a15fcf8907ca05148fd955f068e003c29f86d91f023e3c0148f0327fe05ecb5582bf1cd5018e15a961b0022012400782b50a7e018c08088b900d635c4666891a92c328a4b4e8a489237004457d48b982220474080853f0a820d9c12c801111b2402c7af85f922fa101c26d8b8504ee22e435e8b4e9173200c3d48507169d09de31b8a1080c7012415a853f0022018c0358d7104ee08d4b0d88b8857f150c8f291fb068e2b7c36d800f1f1e41ac7818812856b012415a91fb057e246c8618049056a0afc00786db068e00447c7806b12c228f49fe88ab10f64ffc26d86eb252d28f67c08947001d25864b0800e93f72c4c2fc42b5856a0da415a8235002221144fd88a9946a35c403588a893f70ad411a82bf002221140358f93080e28d4b0442b5809227ec080800f056a21140088a2f146b1bac57d4a2f9ae201ac4b1c8030f52342a489c7a90f7e244c4b18a2f064228d24b1c9631f6a259a51acfb517cd28be5e28bcb28322f3a489cb111f6a2c5215fc011057e21144898b8493f709dc024491396f62e045ae80b5169d1f3e6b888d910061ea45bd8b5d0a2f443c5a7427786d60d2c3578d030a2e0acc02f8276857f0044422806b0092003c09082b5046a004400788d904fe101cb0442b582420dacb2985432015054e8f5850680c7003c12c8f8f155a1ad435786b306960d3420d8bd68093003c03195b502a6018c02486db068e003c15a824904ae318c8118bdd06d2160c6a642b58f9e01241a3800f1f022b7c2d78a3c82a700443e7806b00c601241a3853d1fe2054c82c88d9046a172c15a9181164625b44898c31057e30723e7c0490db6227c00740638092003c0088063046a096403587cf0c36235e6b888b991b222a65bd8e3512291f3e024800f12c20044031825900d608d402483470db6003c63195890f9e22a4203836904fd22a646c8e368f9f2c8c4b68c2d181e2fd40bf83ff8862357a031c049001e00447c0806302a6186c03588d9020227ec5a741538022012400788a3145d018e5e1800e8093003c00883ff02a6012403182350f9e56d40fccd7100d6236446b8b7b03f220f696a88028f9f3c7c45482a080c701240a9854f1cca3c7c15080a5107a018c006934e8093054c36c801107fe01ac29e8ff109d6236415a88030f9e22e411a8049122b3edc5c048b99172049c783822b1a0522e6051891506d522b646c880da30217345c041538a9a054c2a542779bf63cac383415387fe22b413b8249001e22a440683692cb6594c0a9480d814202b44068d4a91530294406883c82a74bc40a9819924e109de51a81271e0e003c2888d6b147a09dc18343ff801e0ffc36c889f84b2175470c85d1298e104c20d95d306d61fee3599085083617e21ffcbe9001d090e810803682e73cac385400f8792003a029c4b7174d003e1e0800e808f1aac3568ad1173d003e0078025078e05cc029848d020200441ff84f30dc223bc422804709d2090c1cd93d1264204ca246c025200e3e0412b82490dc20d1c594889f04fa05242468f8687ff003c0b9853f07fd039e252916480a71fec008800f004a0f1c0b980e700a613a447788a9117125562188fb291731fec45c81110202003c012817301ce014c00891fb11de0f1c1a38ac5008e016c3568adb01e62e7c15b90c1070922e6008800f004a0f1c0b987fb01ce014c27488ef1f0222a611a88b891330c5c3444053a3f60d1c12c8f8f022254cc029838c81cf003c09080e68ff7152c0b9800f07ff0ffc08b8127203200945698ae887ff003c0734323804a0da4571417391520da40078025078e2c6c0b986e106460ffc4548101008e14bc656959b068e2b8c44c8c190ff6566c656889915e21ac413e8c44808f004401283c709d235c46468047103e08d43ec8ae316f657cc07948a9801e00941e38f81046a0c8c1ff8b1b002213a445c43ff8646003c01281730dc20d1c12c836b15c609e413e83ff001e00940b986e1064609641a3895506d50c8e007802502e614fc1e383470022039c29e90590202528408b81270ed222a41914af3977a579461d40479ae2207c3ec8b7b164a011c7ea8c1a92bb4ca49c7920507d905ce00783c7108a05cc4ae8101002235c42748c8d2af92bc6a18936292bb003c01283c71f0200444228173046a13a458d8b7b191a38da45ccd71103e58543ec80471f6e2dea3b6c6bb1d1505ce00780e706d2003c01283c70eda0e6c07381270242045c5788769144e4e642a68173177e1a3ca5c876484eb15fc5e6417397c60adc0b982748edb003c0738447824e0094090811715e21da41e38447049203ccb5680a727764c3a223c025078e3c1c079c27904fa5ab2073c025078e21147c0824904ae039c3b68446801f0f1c0798897001d090e4ac8b3f16e6422c5a740f3801e22e40798a1b0486004420f84cf191a31a46f18df9172225cc7908bb8921b1a7448640f38db209642e88e1901e6257245cc00f00223fc445c88d916f62e04af28b3e9173174470c94c716a5090e008800f108a14f42a088b916f5) (q (ReplayFast.packedGroup 6 0x3c00885431e32101c2d38ad711822974904863712f120ce5608b8116ba2bec1a286d30b9a476486d48178caa3c5c31486ab04851e5e7ee91a9059d1bce4cc89a7134211dc4bc469195822e045ae861b88625782309c655284a1a1c9d48ecd01c24eac58645fd8caa213435594230c52250c3b384a5287e16ac01080b7059d175632a91bb1179169e4e289b712525a0c4ca457591b22da45bd89a914222b045c08b5d15f62e1427286bb047a343a219c6e90dd627da0feca110c6e07f21b3c9bd138637fc4e441fd91b22da45a7895916ba2bec5b98beb0d7a07f2008c00f06ce00441b584331f8e15d432a858323e615222c1d5732d4515d61b58fc7049e09849c08655202e2cb4a368c950fa110ce1b58433001e08d499b8abb288e53fa297d2ed1f2510ce219854c888f118c7d3443386d6003c1b38011229a16342e88f710d6e111c219854a891b003c8534433866a43647c990791fae10cc4d4444798a6509a219c6c10c7e53fc155899886cf01d400c800900e602840558875051a08340308c7d106a1cd441942fb8ade2222150cc2f143e18d4527427f8ed207b209bc6370c6a25ea008c0110a9901060078655008255cca21813704ae130c00693b884af1a343ad8fdf0916010cb4f40418caa093c2e8942700822ff45874249abb650fc39986270e1504de4268b030d563cfa024d3cb28850046008800f06d6510c2e996a517fa4e547d340118022152a020cb03004b130ca1193d51fb90046007836b00221ac435585d10bbe144cab98e588023003c1b58011004a099cab98035008600ec0cd85130d5a562466d8cb116fd00961b582611c2a005470184170d6e22f46798cd327d90046007836b21b208d4006801d0446093c0a8819b03da508c317862b066a253433680671fae04dc56b80110d6e00941f380a503a6024c3a6850b196222ea012c7090a161704b5540118d5a144c20388e71575003e1e083c9004a010402480111146003c1a386dd0502471c0a4955f078e59541248ae30dba0a0451691c702962b7c8ee8c77017a388407093970a9d092609392908083003c0248025068e3e04124825729d500961e480250092586c00888d9004a012400783c7108a09fc03580411a4e2dea0cbc05d05750106020853f00910106012804900820f24b0d4041878e01042a7819706ce0bea0cbc4330a9e0f1c0128049001e4c247328f1f054253640ee8f0d03b2065c1a6919f086e184c82f82b2832f003c1b5824904ae065a015c36b0d6e08d40154433809213ac1e38025001e1b742eb8665120e329c83b96570696594c12b8575084b393c38343239e3e4f440ec82a085f70094024800f002213ac08b81272436228ca05427fa0ba39fc2d394b707cd065e37984f48093003c024827f004a0d1c36f8281238e44fc0a18d8307da4bcc05d8317032d0126024854c855350645b4427f84fe003a024c00f00920d1c36f8281070e0bec19182a923f64bac1bc8ae31b0609245c78fc486f31994b48432385f6003c02486df068e0a041c391c703ba0aa48fd92eb06462b8c6c183ed20be381c18b8f290c410c8e007804905020d1c8e386df070e0bec15492eb0bae19941bc914307fa13f217dc5430553012400786df068e0a042eb92d684ff0f1c755405b8cca52c444992a7058633d2024c3c70083003c48c802480371b444aa4017995e34645f6400f87820f24024802500361b8400b8041078e003c297889f17a2245a00dc05b06d2016c00b800f0082012401283c7068e3d3413f8111023a006c5ee8769004209e41198b09084909fe00b854a80b7005c0078041009200941e38f810bfa092412b854b0f2e285200bc05b024e045c00b853f0092009437083470022228c4a0405b802e012401286e1068e00447c0848d102e092452288a31cb1005e0248025078e003c00b8117024e04845e48249144d005e007805b008201240128347078e3e0413f824904ae229c00b8a4108c615347bf936304b23cdca044017809200947c0824904ae229c007827f080e08d402d83c7068e0044477801705522f744308fd3116d0aa676e813f0332073c9518bc6802f01240128f810492095c00783c700820d1c5e4854d002e131c343865704b22f1c0a3869084b30aa4b1e40c78c76284202dc2590ba901060248025068e0f1c17d852f0dc2111c02d832304fa03cc358804104ae10ca020c049004a0f1c00782fb088e1b84297805b064603cc358827d068e10cc0208033018d10ceacd86e1025603b41c483ed03c210cc998405b868e416408b812700b5111e01286e1068e3e04246824904ae49bc3588c670b0622ac0cc42fb80920f1c008861b088e0bec6b8806b020223bc4b142fb8092186c223800f004a0d1c1e382591c32174420d854b01e6044417d80f3115e3c3448148af9ec621ee0b683848c37012401283c7001e3e04124887b115e186c2318ffb0d621aac9fe8946915f21ec0088049004a0f1c7c0825900d608d446b487b809200947c0800f078e09fc12c8407046a004443d48ab828e540243dc06b2c2901261e38048857f09a4a0181678caa337ca42967c8093059c00782bf00910c8636d951c857f0d1c56f86db0caa337cab683e5290a1a1a0b3c049162e059a15ac5a3031e4c8a0b3c2bf0a8a003c024902500920ad4090800f02ce195412484c30d0d) (ReplayFast.packedGroup 6 0x1d367c080108e6f0f1c1e080110db60d1c70787370d624b5a39bc6db28f65204336906e80230f040084295866a0a52399d10d266d09c61388b848de7394c0dd46d588ba02f2309c111023a008a23fc08b08fe14bc31645fd938a26fc2b789ca8bab2534255862c8b8b084c71445af859602f22bad4af28f65632297c66d0cd602f223ecd7111b226444ca89b3136e27144e7847d13a50cf601d833c88fb173426f86d3068a11f2008c3c90021139e01a8fd6891b003c99b806990361232008c06900221b6401b95850612509223ec40f1d190c8e5da8639185509c618e8a1080d301a4008800f0bae199498c8665061a52c2034c3c700d1068e35c899b134a2664460804f134501a61918b85064601a4008800f135209dc0d195b516e62364508831d04e22d3c35e90ee84e30044191800f0a7e4cda0d1c323001e01a44d48277066a2bec5c08b7314222b0459f86eb04e20c7425c8fa50d76316c0d18b7a8647003c1918a5c88b70af422a8efe869727c431e8aca864700447f8832311820d2c1cc923286970c8c31b92ae8647003c4bc863713161bac35c88031016499c738898e855b1744a638b531e3101a60348b85001e004419186d918c63994a2c83351352284418e8b8115f62b044ac8b6904e205fc6aa4069801e2974007801100d20ab437586b90db2164c52c8e650c7e40442e440698b263c7c77580a51cca516419a863712f215040348fd6855b264c1cc8aa480230f1c00841fda032173c27393da802318641e38010809f103c0274137801e2aea041c00f266d010655a9419154900960128ad90da22b92012c6d30daa2fea008c041004a00441a586b3001e3ccc7fd846311aa15d2020c041004a003c00886b50d5e1ce41a68f330106532c22a8137055a003c19a86af2bbe06c66a789a8826f286c56b88b3001e0cd435795df1a9e116a041c0111e66009400780830ae9010600883bb004a003c79980410ae903160bf89c4808300940088f330776020a012c01106ca59da008c00f008203140128011026e05566b88b7b13522bec5a786eb02a904de812813715760e64a5d8aa70dd62aa209bc9a313363ddc4cc4011804a03140088101001e11f409b8a2f0dd631644ca89fd047a2c8a09bc025018a0044080800f11aa04da0d1c273051904de56b85c524121bac2998aee81af04dc4c0863d1361018e0078d4f061a5164b4f404180c60104007861280c701040088101018a035c6b881a311aa01ac03141a39ae2286c4868d0500c5035e062801101ae047408881a3298e5a945258e151f3d068e00880d70222047406285d1298e292c7cf8fa119ed035e06280410a9103160088b21008301047e380110082211c0d8404180220da42ea80408107286c46d4041801e004401280410242035c08e80c501063a64aa496aa81070044020811d02220484007802501ae408c52580c5066a4c940b6817501065a7c1868d4f03fa273c4db840d034507f639f88c11269035e99294a11436107c46d8d12808300441b4854b01ae3bcc00783350022003c09380d71d620094b52843f008255242d787648083004409380d7001e3ac4012811703fa0104652830d28b218aa020ceb128b616bc24585c70081035e45e80112942049c08b800f066a07f419a945b1d62035c4a6890909364f5c3b080210e9a0a346a788c683fb003c35886ab0bbe32cc3b487391916353c42740d79d620cd4a2d862f0c520c343358fe11a9e24243b080418e9a231a012c01106d23d32008c01106d6009406b81fd008211f20aac8331421010600795730caa010480b85830b4600d40aa817b1c4a1cdc729868c88fb08d415688d511510ab647282ac83fb003cab981fd0a5e184c2768f93299611f434791cb1d9a388c72989048a5f09fc2fe41fd801e55cc0fe852f09da1a4623194ca8a5f08d42ba8ad715761cfc7fe41fd801e07f413fc00f0a5d07f619a94432ae6436411a81fd1fae00d485f8267003209fa0feca1b03fa22b44e741fd94362b5c7fe8aba81af035c1b5824f0ba2508ca7782ce81af00941b58011001e035cb1f8691088e07f45c2469195ae3e9c223845514ba23043728d05101218dc3dd92108b8b29742d3c6370c6a280206bc0250a8a035c012836b1f2610bca6884070d82169c22a8fa68b4f003c1b590d908b61a4437288090f1e0e64abf445b801e26a400786e510121e3c379891c81af0dac007826101ad092631b89e681af3e9cb1193cb04910096008836b004a035c7e3801106d600942ea80d7801e035c42382350a86116c03587ce88b72b5c39f896a81af035c660858d2ae633dc2338c010d5a5174a158195014a3ee206bca1b0a86236c3e7402586d6004412780d70b4e131c80f8615004a16348a68e2f08b617142b245a78a8620d42d345c58416472c07540258ba200922d3c00f0a86098412786550ba22c0ca13801f0e661e5c3b380a7016e4f5478281550b8a05ea06bc36b0022035c2d34835a03a16348a68cc119c9035e00785430ba23e9c41a8fa7066a436442288611e323f5c23f80d71e0a2e1450880a5063a06646bd8b7e90c3150c7d385d11f4121167d3894d066a43644228f191fae11fc06b8f05014a06645bf899d073232042188abc908b230452e8399157a4c7c55845a78022150c1b585d11f4e169c41ac8471f41169e1b58fa708aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdac2e8965d2a65019609383f880c701941b580490dc60a54031854b023a1da4138406386d65284080800f066a286c0a8811d00c6068c23e4151943601240cd8b1b02a22aa4485429580920dac37181270a1a326a032c36b00921b8c03281271ebe2e642fc42718d6e13f4737906d26c5059613889a880cb17444fd404987920f04024829502ca004403280492abe003cb328ff9087b08b4a1141fd89964a12032c3c7009210f41e38011009207f4032800f09561b6c7e395df0a8912ae0088165009207f47c08fc7218508ae0ba91c083fb0594024806503fa08ac00886db068e003cad18321106a01ba115c0110db60d1ca8392bf001e568cb12838b288655cc2a1817109fa44647198765098621320fec011068e059436d8f81045607b2032c01102ca0d1c36d8049001e568c0fe962500c9112e2048e5084631b1c81b41fd809200440b295a3001e07f4139828a83fb00441a38f810db607b2024c3c7002201240b281fd120e557a0fec3c70092004436d81650462112c0fe83790a8907f600781212bbe07f47c9444b84620da4118844b0052012400881650cca1b6c83787052a7e05ec2e185c48897525402442ad8b9e5812118c049002205940078f812aca04441e38335055a08c41428e0f08964b6a118c01102ca3e041a3823088cb211490442ad878e0ab4707800f066a112c0b280111f0204841a3956502220f1c36d8a4a855b00441a3816500923e04118c16d238d012602480110db6003c1a38165028a56ec279853f2cca4f64aaf83c7045a3e040808273066a00347fc826f02ee149429195970e0a1d9431f9549191608c403588d912c108c639f82310d2a217a024c011001e0124156801102ca012411583c7068e0c847c0813302425594007846504de1b6c0b695bb09f215140ba8d7102025a444238e2f084618fc50d94a1095e344c42f8695201e4182115cf8102421b6c00784ab2a7e1c1c9aa8e6f045512ae1a3800f18fe56ec737938a88cb0124008834702ca0c8436d800f08ca1fd4127962504c231fc9aa80ad017604fc3868e151ebe2d1c27c86b688cb00440b28049001e3e04ab281110bee089e1168f5f015a0a2a0f6c16d0715012600886db068e05941c5816d00220d1c0b283210db64bac0ca83870716003c7c083c7009207b4113854528860cd4b48871b108e407425592f902e246dca828fd719622472113c00f02ca00441e38f8103da510c02483470db60e1c1f18fdd046a0c84975819509fa22a400480350076010c2ea93a70a8a1d94658906b08ca286c29d896a83db00440b28347078e3e0436d8065a5d6093c13094c71075012600883c71f021b6c1a3800f00924f6caef85f31f2501260088165068e003c1e383351f020c8436d92eb032a012401a803b00863f5c9d385432b121834658891f1246248404b8928809305940088f8100ca003c84082270db60f1c454834700920cd41c383e31fba0c8497581950b0607b42ea87030a860e2c9d381710a165aac7eb860d198655242fe8cb10d72249c48f892512462484319956280cb003c0088165068e3e041e380490db64bacab5824f04c258fc05080af2d6a134c03294d10ec905961e08164852b003c4574165878e05944838294889701cc455443d801e21d214ac73702ca175c332931882cb00440078165052a0ab611087f526aa41ba14ac011052a059436d800f0e9a566c3e74295801e059439b80110db60d1c82c84eb045a18443cb41f9991625e20b2c0110e6e0594a0195a304d2337c32a80bd284a03843434165878e07e41b4800f002207e439b8347206a0ab426a82950c160594008800f066a212c6a7844a852b566c19a91e51cca3c7c2c989330cda393c7589457087a0a543b2911d0256002401c906b191626b440d44d5868e40d400790590a7a045c09385df0ed238e48918eb1087a028426a8908855b1cdc00886db055a22b20fcc3c71166153c39b81f9071f195473241f98e9a08d445980110e6e003c45b9443071e15acada81650a6e07e22b5d1e51cca19b4ab89119204641acb55438f801e1d3445b9573046a22cc0088737068e46dc45c90570b3a0e3ca6283e50c4606542b548b9943614dc62b48b780221cdc36d83470716174429348b3878e1cdc2758011068e4164007874d044e22cc133956725dd22ce39b84eb00220d1c82c85f30a2522be1e388748ec31d8435b47378e6e152a456c5d12b3a54ca39bc7370a9922a60078ef48e6f00441a386db0e6e143435b85d7115122ae645885a91531cdc0078117002247940a7850d0db60d1cadd473787821cda43ac65b1e8631da3b0c2331c051cde3b08737295d21163638b428ed71994a1347618a9a0f1c3b0800f10ea1d34a2195730d621cdc00888450ed6554427e48458ec21ac400886db068e21149ed854a908b1d3443a800f0ec21ac439b95732886211243ac7610e9a004436d86b123ca218c1278874913f531c29748758d620d1c00792d707620a2a3b5d1e50db6142c9ff876b2d5621862e0906b07c61c22422c62b190e07b241ac8330b560ccc05790fa8ec31d842a54611801e1842419c0a524c50e3e36d838f1daa1c223b0c76100221b6c28988331f01184630893549067003c719804320fd206e4be898112fe260c65d87888f9f4d543cbd38b0e0d1d8600883470db61adc3a685f31a69) (ReplayFast.packedGroup 6 0x1d0c4a98b5714da2db4363930d21ee1b9437486eb16fa20244088b6315ee1b6c3c787a70f9a0f74ab6911107862de45a48a0b21c213b4a3a847693632a64545824514bd21fe3a1864f1e9a018c5ab86c7026e43dc5be92090dd21bac5b1824515ed04de09b863d00c63d341e38a0a826f18f409b80631e9a21fa09bc1370c6a193c0318f4d12a62d5c5bc8b6d15ee1b1c372880910221eec3e6941916c6583c5be901712f715b49074137826e18f431a864f12f5263e22a82bd0c5d25ee0318f4d12a62d5c5bc8a0b14da215cb0f927310121e9c88889498a862d2209bcf4d00c604dc97b48f98dce28723a1cf4d00c64bda327c743001e193c0318f4d11f249d455d48f99e9a018c3a1800f1103268c1d188f88f1b09e473b47438c9e14fc7a680632c3d193e7a680630e8601245be86e7001e2d2455d8f81078e040432747439e9a018c3a1878d10ff0f0c505478d969218f445e47439e9a018c53689531692042457b86eb25ee0e7c4d18743213618d45bc94cf08122ddc86a85088e873d340318af70dd6254c5a48a6d0212193e505863d2135020e00383cc80c7018c44280828afb4ab44cc4083878e01240418b4080c7018c442898f1362001436d88831c3a1ae45318b330d8e1b94404880f0fca15f4a229591048247fc576457d8de218cca5d8b3d065a19544bd84312a1e1d0ca604005aa2a055c70e82931292220443f8b3716662d042be92730d8e15e440788071cfa209c060916b1c8e1f943d8830325a207a40f8872b0f1a193c2188ff3000a147a4d8c8852a2a14fc442888313621bc44a48b3114c604242068509075e1eb43198811167a39c44bd49b1910a25245988a63168204242068cd7209d263e44295150a86263a4d6c9491662298c5f581092009263e4c789a7910a264659889331665263e44285412a29079e0f3904e93174c34533497f92fe48224c0d17914d525fe3748ac28b2f479436d852f0e0a41bc2cb937a917f528c45f497d881e141a4adc6db0cca0a0447d48718db6072242bc6db23ca195466f95a31d4a1c12031c857052646641cc83c110e2018a02dcb6100b5004649d801112b5215e4be91990782215c031c3c700c525f6007897492f72d0463b8b3a92eb2214b1b496f8dce57924b5ca67072a2ad24b1d249088a42324b0c6e71005255605b830f13fd253e2e682410dd64602442c6391109251e1208c4292870904a2244d98d724b3ca73869509b1250620783ae910b102cb4286e50d2a221249ac5e72b7924ce2069088924f1394af749258c822392491cef706b12486372920910121ba437596af209a2c2a48fc4ed25b90dd629f95a0800b0dd4002491b801e599248bc00f27b118462ed861092271454575490d8bba36ba09dc13b234d242e374929e921316d45d249078d9a57c2454c8a91dd9240635d8fa28217174408541038dd2040a458c6eb0f110ef64588cce838b0ef469d8d1c80db071403648e78176253a17fc6cd2bfd001617f800491cb1b1c8e848db839e42f216dc2bd05b5235e33292a691ab3594868868e918f406427690f2917b10241d745d58baa288245dc5a7141d22e61f1827d268122de80e858d1eb1162659e8a0f0b122d9a459c63f283922be4d2839f14dd22b687b915a90cf219c1cf88569157531ca99952b0e0d21d67c9917f0a99217e13c95be909717443179503284d21169938a70875f1ae41d788090dca1a54941483ba71a4e221d7c7a7075d206ea84938d26823dd48cf8f6313fd1fae31f91488f9f573c53a42278d561acc1c3871b027e089a3cbc39f13b11d363148d9d0e1901a69b7937300d2456a39bc975184d1c6e35895ac8e0f107420a96948a2f13b428b93da8e07148c2e4461186a257da306d4970bed182e79b95ba8bfb077c85e45358dc214d47c345d58c7a18d4528456ba8f206521a5c56b0695171637486eb15550cfe407871310121e3c19f45378a6e278431e8a7a8ad718dc31a89e88a771954a1345378c6a18dc4ed45258dd6265a28bd4f51ac114362318c792aaa3d5425680b9058113e62318c792aa20b140118b8f0ad23dc407d952e83f70bdc0fd44d583b602f2269c6dd21c5130e101820b0ea112ae5c990a1171e372a246d053079911f62318c791eaa5914250855687f304244ee43afac5e1e7a19fc7eb151a115431f8f72852b0a14afb91c7267e09c60a18f6283374ea434641518092003c4d5804907462402051c19b033200745ca406380c63d3402480a3001e2aec886853f034652ec8de40a3801e156a031c06302a209c414a80a3009254446b884e9260623bc19f86b5001e1bbc3ff87870ada26748b88afb075e05f42b28b6881470a54138815100c60d3435a80492a2213a498188ef001e2dfc55d899d266e1aec09087ff0a86028c5e08579080e532c5d58a4308aa11e214ad67700c509c60a88049171105467a68049001e05420aace31121d054655d855b010752ec87b4069a2163912031c06300d24b14041406980c64b1403440638092003c031815102aa23bc6488d7109d2200c3d48abb0a2e26720aac15106d6018c007804902023d342ad86e700ca1ae450d88030f5226747da81a282a30dac090848c80cb194c2eb868929de46cc9f9406386d60124371806300ca0544007815502020124007899d0ab651240d1c99b07322aca0a8c0490dc6)) (q (ReplayFast.packedGroup 6 0x101ca648874944b28f41a9811314492ab69aa8ff70d192aae3fa838a95531b0c8ce4aa792664dba54cc5d7108642dc9de917f2acd19be33783ec91c31b7c8e383870c42050c47044c5899a25542624a8d8db6568c517865525d643ec4218705165a20ca545cf0920ea23ea4c6c98d267929ee47d86690cce29ea4e4d27310121e9c35d80b729aa050c1c290d3173e27ec3cf863312ae2722540c281145e56948dc8a7ba0d602f4926808b01c529d60a1955c94bf00f432b84c314b32ecc8e04991932218e4a224a5781760c5c884473780ba418a09cc3c320161b7c97588fb14a218fc4fd86bb24e620243dd879f0c6604e4060873694a313b4a66921d22fe497a525c063149308d4522ca0128890116047811f083201121c1ce0314821aac1c18853004645fc066817b04263fb40e78f710331214e20890b708c2214a520ce03147a0d4c09f811327f6033251ece030046326c20890b708c23f8460342e5921a104423082e5091128de32a8fff2ada1c140f09484945f0f949cf400580c608d4a228639000928b691e8b4a944f4824a2283610a652886319895714e128761ee90dc92af255c5ad9111169928562078b4a941f00741a8827927210c8e2f085ed0be217343198322940318cc31c8b3c93f71b9c3748b6a84871ab4358824293ef037407542018402082402542f3878a539423184ed26661c8c1798d60809706dc243807908ba012a4f8cfff0caa500c66f8cd493d709ac1118eee93bb4b34b5249758d621da40c48f7e90bb2174314457588c2008a0c2ceab09d61b7433285750a52061244dc4ed202a118c0918f7f1ee206243b48c790dfa1c8a1ded3bf077921f640192232301168627685a08b2302ec22e8591285916862d08fe48b231174250848287ab380c64d434599d628da0e2d0b70c560b34011404188c6061c2b3401190fa0f0c2c8893500920d149f580410d921b9440487bb072a00444ba808314b625ac1ea94192bb207148a9487d8b2224d4024834527d6010436486e510221f341ca880913d625d44ec863b28024414374840722a613b40e5404192ea27ac2c88935068a21f41e1804927d6020c4b586c70dca20243dd804109da226c7b895d90ada39f243ec591126a01244ba89e70c7621f44ee95d913d647e4a2282410a7e25ac52b930d0dca4414374880f080e27c24eec0492332337c63b81c513ba27be8a986e91a0921f62c889350092279c31d89eb23f221f42e2930d0a7e25aa4f5c591126a01248ab89ef0b2224d402489eb0d921b94404839522ae276431d904c93e3454c38985ae93d7164449a804922ae27ac4f7c591126a0124003893312d527ae2c889350092455c4f384e18c7616521a2c591126a01244ba84e1072a211c8a986c9068a1ba41e180492bf22762270c9750b2224d44238049068a454c8fc854112d61b1c1e189f0868b164449a804913de0e5452d8345079a164449a804912ea211c8a991f90a8225ac27286c70dd2016c4f5966709c257624f7c591126a01244ba91f90a8225ac363884722a61ba44fb89eb13dd27de4ba8591126a211c02491f90a8225ac363915313e31ba4afc89e68487090ca1149358ab6003c972492b8a5e52f243ec9752b6a118c43e95c90fb22b5ca064595881a0eba2c8c5950b22003c5bf910d078224ac1cc964b26ae267cad7849125b226842a0899c92571644373904f101250041e389e68b23165437889f112560e5449d85910dce413c4fb8808925716544f893eb125624d4373904f10120f0ca0089e6926b47e482788090f7614fc020492b8b2a27c48ab904f12560f0c49a49f7a80248024f8d04f10121e9c2ca915323f226f4b3a492b90221f3440487bb0f4e1b9ca00892a934b05fc80445958b2a26941e0919893df52fcaec49a5801e2694007897508c61654373948d0786599c4f783952bf627622cac5950d861b9c4f8800f297e29724f8c595134b57644c6c63321ed16562ca898d078e46624c6c975001e26341ca8a5b07a60aba4c6c975001e165449a898d22ad24d636186e7126a48224c6c463007a539437884ed000e3d747bf92b503b605f48278751101218b43c082bd14aa3d245524935a09e20243b987a714aa2a9449f8109126a503a2cac97508c6523437383cd001e26341cc964b26ae26942ca8978931b0f3400789e70c7625d4231948d0dce1aec40f87d9131927be4f386e72bf5165631d8594855f1fb415788268c0337643008da4931b2af44f390db1319164653a8a5b14d6164453449eda5e213b47c99567197d16be2318e4d20964ffc25780d50cf618fc58295cb0c5a16842d74041956e010449f47e98b9a1fa24f5d6931e9e131c3b38fdb1ffd27a62638653222a4f2201ed01f098e118c7268487007a022c17682e70d1a56c48aa818f0ea127862e6810293bb1954ac2940319a20f7c0b341c599be195444d8c790d621aac0e2956c88df37a423749db89da37d4726487d89da118cad394cb080e007443e85e888671aec3cf8d0d07b2090421949cb9c9222cc820492b925627bc4f589ed203640240d08f9a93932a3c4de8a80938b118c30a4975936a25d400789c3ad022ac24dec40d215d26d631c806310ff08d4a2241379dee5142031cf4d00c604dc59c464fa89226d209bcf4d00c6193c09b80490e8743dc5be464f826e193c0318f4d10fe) (q (ReplayFast.packedGroup 6 0x3e4c2298a6b14ce29a41bf8a7088a71aec120835d141a28145048103140d0bbe02b80050bc20bbc11a843b8e7e51121bfc4bb012d0c9635a86ad0502382475d895b0286295c78a4319800a015c11a82ef2d121b9440487d50c3e28341208a6e85df046c97886df06fe0a0420c92eb2252381c8318ebb0716050c13fc611061e217c4ad83ec800b00144d342178d4609041b08507140500162a180570bc2001402482eb24ea0f04090827f163652ec904400580ae178410b82ef00c600141e686db07ba464489692e7255241ba177d68900ae046c1e294bb05dd085e1929369063100c61e2811b0502546c63b9185056e4d742898031042e05c419493e503750c6618c8325910a465218cc0571496046c1e283250dbe29242f0828125d60dfc77b831900be00c402e8e0700465834310817902e206ec1c281d9062e19ba18cc0571496292408d83c5064a0dfc20382810bc2286c158831908761a5c36385e916b61f543f88b970d0510ee02b8a4b1492046c1e2832506fe17842038a1b22090dfe14086df02360dd435886b509de382499f93a7028605c452b92a11a8e0ac2192c5e114365a24177c6e5101210cc7c9840722090bae0248aa880af0f1c02b42e58a3e0ae613792e8848f3a6478280db0915015e003805681ff08dc1234069a31e0adc9e38f0680af015c9c4806905021b7c6bf88f71d4e2632034c06900ae4fdc2e680ff00ae537c9c4832d2c7a1a3c3449515099a198420591a1267903fe02b93f70b9a01a4a6f938911ee18cc73885eb1012203c11a87d50fca1c4c172966d05c2101c4b19515267a47942cb906b22c501a62a68057800e01a49b980570a862a9a02bc06926e62a9c02b806926e61b1c8d380ff0dca201c3d88e0510ce0ae48ad91d70af21be431f83cf20662a6215cd3730d8e03fc36f8139894610ea034c05726d2015c36f828125d601a4a258f090271058639e8d5c827309b41754069879601a402b82810dbe178452580e30a8622d454089c9151501a61e585451496015c140895b0271015e00382b900ae05842a1936f081a215c03442b98796015c0b0832d2c7a018c11a82ef132105861e58160831f09f419282b882c35a2402b816126e61b9440487a70a86063a0b0c0570bc205841bf854311690dfeb4482ef06fe49cc404880f0f4e1f9438984530b6e11fc5ad8e45169916de2f385e5081a2d445a58963169911fe319910488a75a24229943d221e2d6a229ca2d16990dfe02b816106cf038c2cb432ba3ca1b6c43040e38992022c19580e28677094c02242ef8a86015a0b0c0570a86018c11a8a012d1205849064057800e015a175ce770e6e0ada172c27d2cc1091e1f6938f017223c2047c92b0179015e1e5805707865a242f0808f2072091c9048639116a220a123c08f00ae219c196868f095e4064448888b012e2232047c0572016292a02bc3cb00ae023c9b996890dca20243d3818fa21e4dba047c057234e4dccb4486e5048e023c40387b11c0a063c36d95a32ada3abc1f29484848f26d48ca408f87965a2402b93730dca20243d386bb011e4dbc5108fb5288a0d84ac883c314b5023eb448057234e4dcc07f86e5100e1ec4702808f031f456c8eb86f90af218fc1e78843216e40cc8bf9567004604fc9f09524811f015cb4491a701fe1b9440487bb0db6063c04784110832418c190824708fe0b94011883f25d50b9600e850b19350b160118e031489091e7fc82c503f74bac01141bd880e17b428591aa811f0f0c36d86bb2b4e06f4047863311824a3a0dec1bd01163a6419d89512d5506f60de848a811f1b6c0478351058a210c19082f1011614ba047c1fb011e28f4089801483f720fc2448d4f08aa0d9a0c7c0572d121b9440487d5046a063c20385ed0b9a22ba0c7c23500ae0f0cb4480ff0dca20243dd95a7288e063c71182eb2d5606f6244845d0cf1063e17794350916122405380db08aa58947eb836681ff465437296031011015e2a283cb00ad02fe4fd879e80af2b1400280bf065a015c2768f7f08c63dc41e189af031e4ad49e2954c80af2b1493988071c0a203c3f287951012001405f832d0526055c16885a901fe011415d82b30786015c1378279157a380c355837f10a605dc0bc80230a2603340cc81bd048e1a2c31f81fb13f65a2435d879f0bc618145c18b6f23ae2d620fdcd631b1636446cf8d9b0b6e07ea123c407095e114a07fcac524e620243dd87d5000a08d4123825305ca380c136917f20c604fc07f851302fa101c2f686a30b9a2e0c927855516c92b1605f8ab5865a509205fc0bf144b0d44061c279048e030a05fca25000a0f0c55a8045017e14343558abc817f28940028ab5008a5a2437288090faa16a470183c305a20db455e86ab10a645fc0118513019a04fc2038199039e02dc56382e7017e2f94b3688dc957b290451e827d25d52ad6512800507865a2437288090faa08d455a94cd10ea101c2f685cb0a192ad6512800505c60f0c1298e0305ca09b48bf813f019a06640ec8ab3816e4f845634a258db628941a88279048e0e2c0b882b6944b1b6c512960700c6011470185a10786291451e45a18b425a3456f83210179011602e8044948b0d4c09f811306423362512c6db2d121b9440487d5046a094c5228ab307862892559c6db0b425a349ed8adf0642172c05e85ed0116) (ReplayFast.packedGroup 6 0x150c44385e1116a2504441402d8006003c1d288871eee220c050802d1122221c7bb888300f201cc1d78407090a12bc44586c7012e289c82588688143000c00783a5110e3ddc44183d90876222c0508e5d10ee5a72050c14500f202ac05780ad014201d478a8edf26823dbc7c682812a6d10ee36386e510123e5c20393fe87b301dc03a95b0874b000c80c83a510121b94363853f11150e9602b80030d7602fc8f7843286ff1aec75442178502471a0fcc24102a905d60ba816f25e20e147b7827d04f2559c0668e390179055635d887c8007000c0aa81510dce003c02b88390d7607e41d191ed12f107e635d91ed11a50556001805702aa07e429e821683f3000c0fc815500ae59bc31d9445056243dc11a8a67267a018c363884712fd0c668e380ed272107e6001831922b2015c0fc431982aa14f400180572cde0ac4533933910124bfc15fc3c514b50a663ea922123ee08520c2c6e7201905560018155030a260402b966f0c76166c35d82b121ee511446f933d046a07bc03195b5158625fc37486c5206244c49fb856d20ba23da0c2c003030a456402b800303f10616001829915861ba402b966f0c764e2487b933d2bf64fdca538184856318ec4a1429980ae000c0aa88852a2a062627581231efe27740c488e2842f45640fcc4e12cdd05562a680038006150402b81550006557c0248f8906260f049c791611f560f3c1e481f9042e18ec4968a09142627d42488a06842f012487b9445047a284a0fcc00f03f218ec4bc41f9801e0f24aaf8f89009221fc1e08f812ab64eb4707923103f104363cb8978805b015c01688b905323974460810d057e0f62086d69d021900b6016863b13b2280c509840d209e085c40442998dc256dc8668281294e4bac517819482ab000c02b853f02aa18ec1ec89d91406103410b8809209e39c45098c771419085e3ea87a70a061424351909682ab000c02b853f0b2a04365328943140500b687b944529e643dc2ca8a84800b0d443c6400380060bac1e48049000a015c2f0802d02aa043431d873f14062814509892d138a0f0426e8a0713ea1b942bf8f56821b000c01682eb0219072e7e28e070529055617583470092015c3728809100e1e9c70287b1021a18ec5018a09140a284c7da857909ba06f4080916b0a360dac0f2813525450436372880900ae04340aa823d288905568268a02821b0124007920921ee1bac1e08996805b150c00181210bc2003c02b9275288608d427f82eb00920d6c0aa843f288a18ec4bc8a0d1412281450986e5086215e440788071a5e0a6441387b1005a043428f4155800600141e480570782003c2f092752ae60bac02486df05de2c6c904873f02aa156209cc63f2bc5000e0018139154e4dca069c2b101a635d479595448273000c02b837f2d121b9440487d50f4e085c09c831914dd04e60e5840d02710dfe1bf85b50006001402b83a5192e1764a5383d90866202437286c72ab24b2c5a143a58502015c93988090f4e085c1d2904d14c90e9602b927310121e9c10b87d50272103493988071c0a1b7c5a88b4311f618fc9258c7b2c762d142b683cf08c6562a09cc1390be10dfe001854486332994206861e842f18ec501910f1409072e5a592c3140506f637c8579079e4ba41184139842e17a2001c54300064dcc36386e510121f5400280570bc2469c09c88af0b9a10c447287c30c7e06f450389870c76479c7db41bda34e20443e688090faa13b463c81cb06321acc35581bc8273000c8d393730d8e1b9440487bb06fe015c09c80050d760e9421d863b0e42281a21dc6e51012113405f43a585de45b41e640038a8610ec02b83a50c76000c5038a09141a45bc5024003874a18ec21d96890dca20243ea8293027200140ab80570bc20db42768453080e10642088a0d0b9a118c65f85ed2176000a1d2c43b0749114e1bf8139000a015c2f08f93023e11fc229826b044655da23fc4ed04fa09e443a8dc9299a117c664948488a72be47c9443ba6d20dfe1bf805707b20c64a22437f80ae0f642a1837e82d70acc15b816b00be3cac1c243d98bc21cfa1bfc37f074b5a2437288090526015c00281570d760db4a22823500060e9408f8113017e1b6c2198a3d0f060d3c42f43a580ae04e4002815706da000c08f968d085e0f641208a6f074a299a1ecca0d140a0e962188c6f26190dfe02b8139000a178436f828125d60bbc39f83a512860dfc4c543a5940a281c374930c86ff27eca5383d885df13b452882ef231248748bf42ef89da2944ab3834f1f8904e600280570bc2046c978813905de09949b9831906fe22bc21f84311b2d0dfe36f83c506030554a4642ef800a150c08d815700ae0db4149813b2d121b9440487d50006511431d8a0d140a0bbc5044003ad121b9440787e50f2a0c0431d85e30bce2834502800314110c06b4486e5101e1f9440487d506fe29bc53383a50b9a10c4472877b0c0e0c0474990ce86ff090450685cd0c3e59ec22942ef8b9a10c42f687c3080e3e4c50340039bee10c447284bd0c0e000c227413b82364bc436f8281230a033c97585db26b504e6002805705de150c9b986c70dca20243ea85e104ca046c39f83190be2101c1ba8f9302763edc3568139115d04ee2d4813b1b3d0c662f094f085df015c2f0843b05de015c2a1811b0bc21cfc18c84070bca)))) (q (q (ReplayFast.packedGroup 6 0x50c0b8813b245a0ed48b041378136000c00c83230a7e003c192833902021aec2f0852d00d604dc40c82351c0a0f645218a53149e28c494d8a4c8673000c00c809b064a0c8c29f800f0b521aec2f0852d11a201ac40f8d310fb2245411a836107b2278a192c323064a1e0c23e432589da14fc00785e125e2144c21f840700d606fc3738c6f279e30ea191d3690dbe0a0497582ef001e0c8c08085e100d614b450881f914e50c8e36f828125d614fc97883250832381c067418f801e0f3204dc0190006063c04d427f973a2eac583895f28322e8a0c7c5e109d2003c753827f031d0c8636d81c9109909fe36d81c90799063e26780571baa31d20b5cb9d17722eac5d18df92ac504de35d881f0fb23edc0aa8a9c8137006400185e109d2003c04d813729424da402b86e702d625dc6148a53177a08d43b84057837e063c02b41378136178400184e90032003c9b481370a7e1aec2968187031f1aec40f87d9037e3edc0c7840b143d061e1908c20826f17847c98407026e40f40df816b8dce25dc5518a53128e2ef204dc01900061784274800f013604040c3816b0a5a06fc29f86bb0a5a207c3ec84cf0b5223445088df3031e37e40aa8a9e82d7178408f84cf09d2003c0b5813704d64b9c01090c902ee1d920b5c53f001e05ac13f827d037e101c0bb82bb067202a42208764830f044c08f85e1001e14fc703818704d6008406741878bc2003c1408e0706461b7c2748187069e46b41d98760864713b446391890799026e267801900061784274800f0d76026c11a8137236e14fc7c985a911a214b440f87d9064a0c8c6f98cff1f6e11cc5db4325a30a144a0cec4ef0339026e00185e109d2003c04d827f037e101c29f8f9307b2284213fc6e718b22a8c1208a52837f1aec018900d1499026e00c809a831f09042f2905114f9061e35d852d10321ee446885a9099e284453982411b3237e44b98c2517fe2caca0c8c1481370a0436f85e1001e0f341a791ad23920ecc308809b1d064d4c211409b802a05c404d413b89da358200cc3cb003104d61f1827d030e063a073cd9f1a6235e46a481bf0eb102865518a8925b22a4200cc0030bc2006427480a10db601acad183c52ada195451b83e50e0a039ca1640a18032028408d85e1000613a4978853f0c7628c400786bb00d6278c5218a53027615e421f8a4d0b9a10c409a85a9147234b41af8102826b3e4c27694690269028608d85e10006006427492f10a7e18ec518800f0d7609fc05089e3148610fc5268a390b9a040c218835d06be347a190cc11176e2fec25a9562811b0a042ec82b3056e023402f8f2a84ff14fc09d4175976e2124907408d830e0ada00cc0030d7600640ba808d148609fc44d8a3884ff14fc51886e909ca15bc40187b51cd204ec526408d878a05d42f0811b00321b6c001808d01a61ad456f83211fba1ac408d8cf70c56117429790b101124a82069d567115102361e2811b25e202348318adf06421b6c13f8375002a09e486993a702e24a842c8816701a509fe44d88d902364bc4046906306421b6c29f8407064a1ac47018279267e09fc007803087471b441bf432582364bc404690630a7e003c35b85cb0bd21f4c3dc877f0ed204fc7d4838902fa0f3c19283a31d922a24a0b8b1487472c74a0b8a92864b2c64a0b8a9082eb05d40018a10814314fc5188a4314a615e408d92f1011a418c27682f301423f1452783a5149905d61e2800300320e8c219843b0bc205d20cec6b50d621ab41408e091d76295c9e641758d62003c2298591064a05d413c8223267e113486941758b22046c27886b10a7e16a400790e9091611fc2658485033a27fc7e58175254112160ff929d0b024df223fcc932d590c96358811b25e214fc192445389e21ad435886ad08325144a9c89eb04464cfc869845d089b18ac7ba8dce88772c6c11a811b2512144a219c3c5011a10cc1388e02811b046c02e8419011909c613c907b267e09c486944338a7e04ec296800f0236144c203803080e701cc35b43d98b5223446cf824115462a7c5498a9d074b12ec72543a38236006429f800f00063e4c1e2840711de04ec01840a18a7e13b405086ab02690bce09f8670830f05c41c2413598f23dfc7b886570cb2061c95a90e68143046c7c984190a7e0bca03bcf7108c62172039c5df157900660018a1100060064039800f0a7e00b41e288d9086600c43d9840708160dd45ce8ba317562edc26d8d4480e7006436d811b001e000c2f092e71f260f14203802d00621bac62c8c4d06c22982018c6bb247e403454e402d8a7e256a00cc003005a0064508402d8a7e003c35d85e1046a00c4468852d1a1a460471b87b30d2e1a8c2e6840706ea00b402b4031823604dc7c9402d8d6a382475d8135079e146c3ff8c028033003c0018019005a14b453986bb103e1f6491f82411f6e00c402bc40b176d00b6007811b0d763e4c20383c511de403491f80311539006629f800f003216a4468852d28021f240168a9f1526438453e402d8482367a00cc11b1f26101c1e288ef247e29ca004cf271f01000e02b8003005a02841d185e100120064133807300ee4f0c64543a3909e0e8c41b40a1805a000c00794de805b000c004801900ae1784016826710ce0f2493a80a0815f1b9c0fc40a1916a018a016c00300ae216c31d8003005a) (q (ReplayFast.packedGroup 6 0xdde2f0806b186e4c1459586eb068615045ff84dd07450d862f0806b17b628a44a78b10833b17840ce80b3000601ac00c800f0a820d845418a611512103437584dd23c6477c53e8c9715210d8605985410bc20674001806b00322d3c0018afb0dd610340018361247e28c21b0c40d000613748f191df16d2325c59f42cb801e29ca0cec003003206745a788ef057506765a785e100d6003c35d82cb260a06720cbc40d032d0aee319969c8037090400d418d8dce385a0bac241033902ce15d80070165031e20686bb031a0d8480640b381660aec1c08175081a000c00783830b9a003c00180c706ed0e0e35d8a4d262a103431d819c8703051437082810ae10aee00c8544827310c43688e451ca21eac2b687e502721c120cbc5cd09ba432c72282bb0f561eb40cb8aa286ef06fc3ed85e886c31b9c5514175803205d21afc24123010a8e8258591196a393213fc03b2a9109b63738641201d020613f825304da381c30e8e31086a0a8c0404323a58e25da059c0b30032000c173c40d169d0b2e2068bde858b1374368902e85771b2c21885791ca10ace3d587ad032f1f640cb42a38116135c24140819c620204244427f85660adc02e8e072c52491430e952907e657b210bc4630e4506767ca869d0d3e40b42f741978d7617a42f686ed06ba1aa20bac003169d02ce0ba801900062d3c31986bb0166207c3ec90010d46435a059c69d0d3e02cc8f041758032003c00185e1153e2f7c0ba8c37031a01ac0038544831f15b482a418d830e1f6c30f41758006309400c8bdf001e2a7c2f08175030e01ac00382810dbe2ffc4ad88fb1c8a30f431f95930f49061e35d8ed106c23e520bac6e70dd630f4a538b2a82d746041b095f4826f1b9c3208eac826b13742bc8e6881cf31a471b40c38db62872050c5e1142a1e4200cc5430031023692691b926a202f2022c3f50e4500b60b6943a803300b404680450032026e29f8783013613bc4294019811a0064050802d008a000c1968113023e026c27780c30db655b464d83770a7e2a32061c53f0786247c0c6819c8143000c00c808d005a011404d853f0d760f0c6e8891f030e028446c95e48137044c08f917f04da418c1514045805a0114046853f12b604dc0818461121a0b9c2444045811a00b41408045065a4ec2022c019000602340168dd10d7614fc4ad8281013614b440c8e050dbe23ec31f88d102da2e2437d8384805b02340168ab5008902865ce8bab12be2c1c5d1856f124d00b600c8045011a00b4978833b00e70f0c36d800f20c6030c01182c51c0604fc7b884630b420e2469b92e32c0d00b602280031ba2023435d802d0a7e0f0c0398f93030e2364af2816a80e7101c022808d005a006400185e100e623640cb4073a8ce13b448f94cb026a108c136846700ba581c05e81430b46236c0bd4045831e4bc404680a102ea14fc00c829300060db4022841920c60f0c03985a911a2030c0118e03027e03341ec819904fa0e0c0e7802901cd065e35d900d170101ce27680730671063e04680a102ea14fc00c800f00061aec0c78f930786065c0cec6bb030e14b435d88190f72579413f41978c722e745d58a7d160e2edc5d1834313c1063e2f0840728ce3bdc0c7876900464284aaa891f031a23bc35d900d030d063e1968253032d063631c8b3e82eb0cb436f828125d60acca6d826d00be4bc49ae40a1811a02840ba8045a5e2144c35a84f104da0114151853082eb000c04680a1078623bc978853f02060064007843f080e106483181750b5223446f88d31031a18cc47a418d8d7638dc8068361153905d6276850d00e71aac03941038dbe0a04975826d078601140ce968a81430234050853f001e000c26786bb1ba2040c2038f930b5214b446881871be634c42e68df923020d8454f41038d760f0c4778821201a1f340ba8c20814302840018dd10dbe0a0429f86bb11f618fc4688b89179a1b345ae40a180320a0429f808d013713b436f85d711f60f0c28b8669173e4e7a046c0a10136040c046853f0226047c36d8a3d06a209e40f6408d8bc214fc8c2811f0db622a40464137823e10442879063026d040e050809b00321784081853f0db6063c1ee912d0e1241bc419852e8207003c0814137a2ee085a081c9ed079902860508113023e000c09b809b00320c8c29f87830866071432b810322fe380c429410384f2535498e82ca814304dc04d843301421ab4358912d05960cc4a3240a1813604dc219843b069e4bc40018019064614fc1d288d10a5a16a40078513031a172c35594690ed204fc066838902fa0f3c05081031a420d7c9038a1082071aec1208102831b0d3c21f800311a214b42d4800f0bc21adc36082bb031a5144111801d04f218aca6a863f0ea21f9c02f83cf070205ec20581e50c76290c7d88a52831b0d3c42f8d9500460634165805f099632842248d9885770d3c11a885f00460634165805f06620aea081ca43146228e4526835d020510ee20c95670d5a1ac489682cb0996021c24542cb93fe1d4416586d50c5110ce00c818e88171aec8018b8887b304fc47480cc874b026c29f83a5076b13b43c18338874b13b409b809b00060064191853f0bc20c9619286ab06733dc463c95511efe4ad40ed87ae864b13b4ab392f120c614fc00792e7064a09e413e802322da2902192c3870716) (ReplayFast.packedGroup 6 0x4ea017c34306fd006e001801b005e013c02b904715f62d3c833838f17022e1420688b080af006c0018019005e2d3c027805726d2003c99e800f169e103437381750119015e00c800f267a000c0078019170a1b9c31986bb081a015c8ef8b6880af3cb47cc8455103a5452027c019005e152a018c6cd04e900be00d853d00360064017834f00621b6c8f283dd20de0e240eb88630c4a0efa018c02f0006006400d804f0062003c1e18a110c762e0499e86e716ba1aec2f08057098e276c5b492c12685015e0078a110c764cf43738056806300bc027800316ba000c5c280311701013e0078019069e178436f8281235a472450794a907b621b4358851307865144034402f80360064001802f009e1b6c8f2947f0006003c00c8b5d003600bc027809516d22e1431991e50db62e0457d86eb0b2e029c06383cb016641ac73981be818f02a4007859b18c605fc22083fe816718cc1e58056812b000c0078019170a2e04276858d1c163d74a8a8455096e4122027c00f267a2d745c08afb009e2da42bf84e5012a166c0bf8555246a4d0a04ac00f267a0f2c508934325fe1eca027c00f17022bec37584ed009e579404a9514809f4cf45c086bb170a18cc027826d096e5452017c95b0006003c00c8b5d267a1b3414086df15f61bac00d86bb26d2175c0178b8516d218cc401857f09ca45c43da8bcd079e18fc1c285210c4102562638463007a06d41e640318032003c99e8003012a2da42bf8030812b0064007933d0c821734027903b2a29013e276933d1ee215b4018c431105d00be14086df0bae52a435a802f016e163c5cf8c050ac900be2eb82810dbe218c1c28f7507da3d8c83a871f14ad006e00180b30062006c0b180c707ba1b84001800f00322d3c5c085cd0bc20f0cab6806b170a013c374869f16d20f14ada802f04f65452027cb4f0d761e7c3c4804f0fe2101ca8a85af012a2da2063cb810272003c0638b4e82c700642a441398c76471204acb4f09be18cc2e6816b14e5006e09c80950006003c00c8031169e02cc5c085cd00361034ad189f12c3209a45b49485215e5804a8a4139812a1b6c001803101662e045ae8b4f01ab103409c4095800602cc01880951702003c5a78175018d02560078b81169e2dcc0cb8b5c8063025406a887101aa0254001800f003202cc018920b030a545400784eb267a1b9c5c08b730bc217742378162830b000c007801901662e044b7933c81ab0254001801901662e0401880d504d2568c0078afb0dd6500caf281672a29035600c800f000602cc5c088ef2bca545499e803116e603540b1cb6902c605d631d80071421058e2b986cb0b9a1aec401879f201a46045e687ff0fae1f24325864d1f3620a40e084bd088a2274450872b0c0e1d74a0240d589d6001c7b88f7f01aa5a942cf94f5032a3cdc7c3800b01fd04c60dc801481ab001c0c44095816600c404a8003001e00645c2863316e61aec25d80d5267a04c4807863f1eda4522098cb8516e612ec3748c7516d256d426740d5897609b45c040b3a6d202cc00c800f00062e1404a94a7267a1b9c15d8b4e8037006c5c240b3a6d202ca05ac281087209a482e865b2b4645942d2868b01b6536a059c031012a0d3c653409580062e145b98019001e0a4c00188ff14e612ec31986bb113a228457d86eb2b22403c7d291310f92517c17c81f303d6058c0fc8e88806300642a6401b969e2bec37582ba8033006400188a28033006400780030062025472e94a710e217841ee906f0c7e1b6c1e1806b003604c405980b516b902ce5fd93152575006e5ed8a831452006c5e2409580620f0c04a80b30032003c001854100bf035435d805f13c62a8c54e840d0c76061202fc1750c76017a0baca31149a103426e90cb221e173415940d597c22f6c5418a290dce0d7a04ac03107864da400c80030bc201ac5a782cb00bf103435d81870dce05d45294031816600c404a88570062001c0018019016600c402f8095169e003c06a91bb0c7e297c137840d11de1aec5c085cd033a1a6c30287e10faa1e9c2f6910f06ba2a220cec2c5180648ac01e937f1001035620688ef011a2bcc31c922b173a2edc53e8b0709ba17349af409580be00c400c800301aa02545a74131881a2ffc09c8c36812b103400180190166003c1b385e1083e3744634808d8d7640340c38a9c80bf00c40598019001e000c2f086df0a820a04975808d065a533c0f085d90d12536c129841f191a197432f805f017a050c101838522c20f2c04a8131199608e2046c0b3006203548f295a5011903560018019169e23bc00780d505762a7a06ac00300322d3c20688ef030e18cc5c24031816600642f0819d00621b6c8f295a32a0e331c8b280bd01aa017c2a094db088258f46624031833a02cc00c800f000623bc1b080311506278c206863b037d00c60018019016606741b083770a8200c21bfc24106fd00c6477800f081a0e0c518863b00610e0e20688ef09ba432c91f910f149a27f43f487a486ef23bc5ed8a2906bf173431d835e86c315040f08b4f16ba23bc26e91e3167d078614091bb2c7a19748b2814304060e140f091c0833b02cc00c800f00061784035819d0a820d8454f8a8313c60e8c206803086c30064059854100061784035800f06c20ddc001838307471bac59380b516290e0e2068003037d))) (q (ReplayFast.packedGroup 6 0x642f080af00be510c0278f892abe245c11080290c260f040dc404f807a013c08283c10311041601e800300be08d40d8405f807a02bc00192751f0204440808049078223bcab2804f068e00644d48a110c7608f402f86df03963f1430983fd121d02be01e83c9015e1b8401e8049068e000c09981b5194e0f04aee88ef142218ec01584f311fe25645a78afb16d2041464141b5846a000c01e81b180920f044778a110c7620320b1c98310f2274a099c04f007a0f040cb803d1f0204040018049078223bc00c81331352284431d823d00bd04ce01e8f81015e1b841a3811709d6049c64d40af807a0f2401e804900061aec508863b026623bc0574133878200f2057cb7317122d741f59186809f00f400c804f02660f240574133878e3e24aaf8313028a1b841a3804907824e3c707932902660a14970860f0c2658e4ab241338e362b1a057c03d078e0064001833502ca02ba027c03d079200f41e3803d02660da400185e10032059419a813302c6013ca21803d00920d1c1e081b1036a00d40dc91c703ba0fb405d831724d506e6143837d270d06d636f957328863b6c70391c703ba295c1f641b1807a0d1c1e080030bc200640b283350266058c36f8ce3070e3cdc76d8e0f007633c46928db51b8635641d581a51289013e36f80190bc255cc001803d068e08449c880291db600fc027837d030b31f447f404f807a0d1c36f804900060e24a908549009e23446e641638bc200640998235066a000c0b2806b18be2032099c019066a000c0b2803d00920d1c1e08f81026606140b181112aca072c70391351c9e008c200862e82c73e041a38163030f1b7c18c4163868e058a0c2c6df007a3e041e08003068e01241c383891c1e0a140768f37030a559496d8afb0b5223446d98dc10756355a0c2c3470dbe0e1c0b1c2851fb24bd42a44133807a0064001804902660cd40d88ff927160c4c1168ac682670064001803d00920f047c0833502ca2bec0998e0f036104ce6e18db5075635640998f37156502be10883eb1acd017e35d918110061a8c2e687a90a0a2f6a01ec003114602bc0c28019000600f402f854115120f2c4c489e30a8618ec11e92bb1505017e01e83cb030a02bc2a0801926e2000c9898a110a8618ec95d8b4e807b000c539803d015e000c4ac805f10ae017c0018019170a18cc0dc8b4f021210340da823f030e1bac1e1899480bf000c00c8185015e4c4c5088543169e042420687dd042900f60018a73007a0f2c0c280af007a078c2a18541078a000c0c4805e807b06fc001801912b2456c37380af030a078c0dc8b4f02c64654263803d16d246ecb1e84c30b9215b4176931b08e1078e001801922b61b9c5c2863303722d3c2068186837f000c00c8a110c764c4c4ac915b0dce1aec0dc8b4f021246920dcc0af0a8606120dac7dd0be10556646841f1b25043e3a88686815f000c53981b9015e043c36d956d07ca0554a0181b482ab1b6cab683e502aa3c940dac3272849055636d956d07ca195438285ab093e3aba087c0af079602bc1e1800300322564057810f02aa06d40039370836b2bec0f18b4e82ab000c00c81850372043c4ac915b234e055431c91950106000c00c89590d764dc457d81b516d213b40df41b586861b34373817f09ca3afca0c863f0f7a1f043f187870b96507a0aac6e70d76208471b853f02aa1efc203937102023e4c1548afa821f08fc4d440af800629cc05783c5037207ccad186db030a00640578003142218ec98986bb0caa1c14a16856d08aa08bc087961911b248fc41091810f7e1a8c2a9840d1795043ead18655285a1b6c382956d07ca06d441a8119021e11a42ae9063193508be29f811b036b568c36d81b483e700648ad81f30dce000c50882e7247d07ce00c915b030a469c057800314224c4c29f811b26e215e436686e70c761aec686923f0ffe1ecc20383cf2066144a0dac6550e0a50b4a128c951d9e1bca057c0030032284498981b9030a0f34057887122b502be8d3863b1a1a20ac35d86e7015e48fc4109181036a040420387bf0b961a5c351853f1f26551c31f862908aa41045b441e386864b1a0dfc46306723dfca4686b30d56182a0dcc00314e606e41e581b903c60f0c0018b850c6628d400c80030d7606d440f8803047e1f643d481be83c700648d38003170a06e41e1800312b2078c51a8633030a006400186bb103e20843ec87bf03d608fc0aa8e371f6e04042038b812b9214fc7c9845526e237fc5b441e3800618cc35d88ef0032456c0c281eb047e055471b8afb0202101c29f8f9303c64dc20f5c019000626a20dfc501136d06e60018a730006178400c8265262606720dad50b02a9067619a81651b15065e36f93c91c1e35fa0c4c6df0601058e31c8162815f18ec057418580324e220bac7170f4905ae1a38aab18fd058e207818682b31bac4c9414f8d961b344dd413b9b160a9c6518e9902e205dc0bc8ce9191634e469181591ac502a61a383c901520dacab993910fea58941c480b7029d04e61e782b8818f16fc2dc88f3244d02ce37385248153566c054938b223e4e42054c389070e30fc43640a19b0e0a9c64e401b853a210464c4019801e0064a6f801a812b38dc8c085cd0141023642e8f5c80f702a422e84c10aad01a69058bdc80af0d4413c8e33045e01ea027c1d70bfa) (q (ReplayFast.packedGroup 6 0x12049398e7d101e15b4389867b0c7e028487b920917062d7cb548b050862133c63640a981521b6c0a5813304ee05520b6ce5d000a05a6b5280232af2106ca9941618ba23dcc63c845524ae281a0aaca7317021afc25d814b02aa05841a783dd018609bc0b4863f2292174429a41618d7e12ec5088161146a403a0b0c6f106da18fc3228643284e0af40b0859d02c5058635f88d90dde3e943c3831f15f622744508b691e923bec0c0875e82ab12ec0a586db0ba205541a783dd01860e2435b826f02d218fc8a48f730aba05820b4d00f0cf61a7434a87ee82c345247b984a52c2d05560b4863f02aa05842b6816282d312ec807867b0d3a1bac34a87f3162a1f5c88941638ba21b6ca138c791b8e383c9b695792a661c34a3d8e4f09da4a1a0b0c4bb146a20a20aac4bb16ba558c5b4414b80062dea054c00316f602a40a4c6df0267173c64882812b0e1872054c00316f612ec0548133024f1afc53940a98cea18dc1508a53149a1744054812705ea15cc5034133970204cc5c4413591de14b41a785d120ad04ce25d826c824f294c52680e71461045e31b90f6820b0a6c1538d7d193e3fe474c8d8105aa339a07fc63f01db174463c40e98af2449c09a907d10621ecc3da84bd0962475c37c87a70f9619347da85bb02123a1a073c5790151028625d80a116be558c5b540c58cea1cfa057ca17293217447a6833909f655e2054c5b91f5e44ba050c4bb0dce09b446e8828812b3c44a9c40678c6e1fe4414831d0d7e2612030c2212a11017e005801f029213dc07f9124809f0d3c01c403d89da17449ed891f1b7e418a01cc5f50bee010c6a6402b84d651448f8401b851639bca9a401993a215cc4e040098826106c83140038006228c02780090a8200f41e3801b0012013c01e8019000600ac36f803907820c0201cc5e100d6510cab986df068e175c35b82350782156401c85432a0a178464680e68073118c2a184fc805700f4004801b068e01241e08f812aca04440e58fc51c0e008c1fe840111c2383c317401b807a0f1c00d803d06d200aa019c221244900ae01e83c10036002402780490032000c0158033007202dc32c86891d8a55149dd403980920f0401588ef046a1784720854300be00ec021966b0071017e2f09573288608d43b4858322aa130c32b80352aa200e62748094806b296423540338006006401e80490792006c1e0802b0bc255cc11a8165066a017c6928fd71d4600d46789081217e1da42c18219158e36d418b80b71b8606540748d58805723bc11a85e10442542491285cb00d6460200dc009007a3e0408883c72aca49d41e083c9009e012400c80030bc2006c01580330072011c43d4039a64a00e401082c900c2019ca5084270142130c32b8bb3191a2e3467c8d6f1aba46cc6a78d10814350b434493a908d5019e03d822b17664c04199868880c3059419a8d4f1ab224a4062899480732f7472793b5059e0e1405b80bb062205a42d986890f2500ce2f08003003200f40278009005655947c081110ed20f1c93a83c107920d1c024969f0c5e08cc4a690a1094e008c5ee8405264a2ecc01980a7062e19641c281691f7100ce0ab8b8d191a46cc0b68d4f1b7636a40b08d42805700f400495651f0204443b483c724ea0f2402780490032000c2f08ff92a125a7c01082832a7a515c01594a1191a05546dd8cf905ae2842015d66b243258f200dcf8102220f1cab2927507920d1c0248c9b03da1da40ab85b51ff25424b4f862f004239bc141953d08c615742b0842709861724a508c8d02aa46cc6f38d5d19f235bc64581c303ed002601e83c9007a0f1c0158009009e14f4019803d068e577400180490782175c97d801b21a63e1c1d8802926520612019c019007a013c004802b0a7a3e04acd8003068e284497083c10dbe01242eb94eb25f61d1cace80391352006c11e8b4f1f0e00cc9d68b3f081e0282019d66b033900ae01e83c70006006401e834700121b7c2eb92d700921aec508863b07820c044778e0f170a0594315863f0f3e1fc433e4009807a0f24004401b8d620d1c2934009807a0d1c02780610dc214f42f0801900920f1c01583c103d60024ab9801b001a48941c5838702963dd49d687510d11006ea8f876907160e1c26281048013000c00c8a11047a00f41a380491f02566c9128009070e00cc9d6801a8057000c00c803d009e01845c286330bc201240f586e1068e28440b28335047a362c62f853d2bba02bc358802a80c300f41e4803d078e000c00c8067007a17841e083691352045c054959b0d5654240048033194900260018019142208f401e8049001203b41c28f75275a018400d41178006006401e806706d226a47588117194a0064001803d00920f041b48eb1142226a411e828319460a9c6c58ecd1ca64eb4767906910da358c6c88ce91aa61ca469c4117822e049c3b49509194904160828133016e24f2033c003003200f41e3834706d608d41e0804900be019c2a54133820a4ca49c785c8820b060c1c281d103be1722057c335020a099ca8484e680cf00f41a3836b003217841e39573078201240578133001a08840338fd71d9a4eb40c14133aae6099c02185130d5a48949c840af866a02bc082c00d0442160c7eb964500c102be1338043006a144c7eb86b12a11017e4778162809f00f41e3803d0092) (ReplayFast.packedGroup 6 0x20443e688070f622f9490780e9036a2d348498188836b019c01e816311ed06265fc8bd9224e30e2082d311090503a65da8b9b17764d0c5d040d980062de2057c2812896418c9fc957880d31b7c84c80af031100f65b98a7300ce00f40748069052603642ce9389170a4174adb40d9807a019c07486db00d20a4c5c295a31e4a31dc220938914224dc45c0823b0862151436d829309da0284a9a81051afa28bc6c4829f017a036464f40e981d229ca0c4c6df213232448418043289d03a6034803d052606240a58013271228448ad89590dce03a437084f3028a14fc5a781d1232a06fcadd834f079903a601e814b0526456c508839d0d7e01a49b881b5232a03a45c080958dbe4264648908300120252074c6bf1422456c9b881b5232a228444e938901d22d3c2768417076a144a034ca7300ce00f4034814b05262e1463b938916d22e040f1819dab46397436d819c83c74dc42b784e51cd21ecc3dd922908aa086a034ca730312052c009803d052601a42a2938922b62da44ac932f2a162d3c73180571eca06fc57d8455069e4a3477f82292719072e01d91da837f426464880ff88360024a43826280d300f414981cb029600f435f829311a216a42a68a1122b64dc40da9195082e2b2484c82471d022e0421f8431197a1744030829f1b55015e0848f67134900f65398069007a26a40c4805701fe13cc2ce80b51e72465a07fc18900ae151204cc6db2ada14ec1ee8e4e80af58640a5804589da1b6c2e8895b00ae4f6c6df96a906a60d3c8318045013100f635f806900ce000c01e89d51306273c4eb80130dce24a40df89b701fe1b8427981d11366078c1a792591f8620ea0f1c5d1042d074631e908a81ff26dc4eb8003139e1afc4df81b5224e26cc41880ff23ad06fe03389d500d206fc0e5c53f271106fe00189cf0026275c4c189bf036a26cc20b954e836b18f406fc4b5031900f6034814b007a15140c492031e9a1744a958f1904b6415c84e9133069e087a057c281210500f6034814b007a1b8427685d1115654ac905872308d255e201ec069029602bc35f8067036a004c9f393ef2406008c43a8407037e45b4477803d0ada3d7422a80df14622e7491c896681bf23bc508857912ee11e45de403d802613b490193e727de008c09f906322fe0d243e8916d1f8610bc7a6803d2702011c233855f070a09f401480bd2122037c0bd41bf94224cf4a8a923b0b3506d635f8c3d036a2ffa057c4ed082e153493e8f9306ea21d408f80ae836b3754150818c80d301a453941b1880e3c62034c0691351067632a853b0e0a148ca40406980d2052c0c492032b4606742a785451cba0b3c29d419da4061b6c9f393ef1c06418c2e886b68313019c5c2418585424a645dc40699352019c034814b170a2e2490181b1030a0674ac04185a40615cc0c2818927463d342e8834f04b635342a241898ae606149019281293206240114185a406004c9f393ef1c0645fc0c28023019a04fc7a693691e3254ac68d884b0b5221cc1c2802902f6084c411909083632da435f852d0f3e1f249018573241e2cfc0ced2812932008c0c28189aa5615120c2d49922fe0dea034c067170a000c5bd80130b364cf45b48573142214b40c2863d2a2a01a42a741858d7e48dc47f418184b6092c9f7917f1c060334abc40698ba2105c7bd854d24fa096ca95806880cf019c14991a7030212ec03386b90526043431b831d0d061fcc40586e50d2a49ea0c1c03f0bf506060338293234e019c149867509760cd40b28a110c6e0582050c4ed0141058662f8c5d1f49019e03391a700ce05844c0818100062db450481590c6e2dbc36290f716ea3974a4f8af4830328245aa86370d8e482487b86e50d3a1bac5ba880f15ea1f94a5380c316de09bc218966882db43dc6118b1f0d8a527a0b1c5d1082e2b2493e825b1c060054429917e82c3019c5b9415999220a0412d9144814347cc920406781424e240b0816326e625e431b90f722b639740ac86370d72055c25d8fa500ce403c904913106360c7c4c2885510a2126434c81c30e3a14fc3a7936f28d607d20b1c6b909761b1c73e86e50ada15e4404880f22b61c4c4bc86372b2219ec3f5899282c302844d441338006587c29f8b48819f173ca4c80ce815f117caa540a98dbe534a050c0a9014202bc09986750c6e1cfca9585a702da59ba099c63712b65a2450686e5101e1f943ca86750c6e1cfc25d85a7140a04cc0b080c30c7e09bc62041338c6e12ec33a85a7140a025c6fb8a07080e0a8caa740af81421ae425d80af02661a54362815527ee5a248078e5d1172001431f82cf284d0556a529252826712ec73e86e50ada203c389867b0c7e45249048163118102be05080032c3e02bc72e88b9000a14fc16794af0006587c72e8b770d8a56dc49040af8006256c25d8b772d12482463a849d18de10c45ab40a1897619d405086370c6a1cfc5098e470ae6281c09985790b9e32441409379015e4d1421b9578826718dc509904f100e381409984f31f0a169a099c6370976120473e8155026628320aaca0524aa284a099c6370cea18fc3208f730baa118c51940a18976000c3a180a10dbe173c9298c9105024de431f824b04b64db433d80230fe610dc40592728143000c3a180a121ee4cf45c186c51cfa48242b6905513f5028635c84bb0cea))))) (q (q (q (ReplayFast.packedGroup 6 0xfdc0638a3118062e744b386e70c7a102403f8109104211e40ae87ad08aa05f42b48152818f2d3c063801321fe3d3411a80fd0dce1a8419140fda19628ec31e8b3e818f432c5a79203149a287c21884091ca215b475a8f4d27463c648c9825b0955027630a91bb1e9a130c32b846304b22962018c14b029229cc063802d000a052c018809d17fe2f7c26e8067078a2cac375808903090276063802d000a046404e82a1169e0f1407e8bfb176e2c9c26e840928e503f60828b5c813b011404e8b808113081c05183c50db6165c2e896a50112132487c8e7520c62c4c35b80fd0e4904c62038e50813b081c0cf8157052616d41b68b5d074e10c43be8753013a35ca08cc031018e00b400280670295041659f84312d35019e36d83cd069e0f7412283890ba204fc5898f188063031c016814b170a2e045ae90ff142218dc018806681ff12dc17e4031942243fc31b80ff17121904018807716d103fe31b8b4f1712256426e86e728d501de2e884632aa201dc42e88e721ca0b3c7ee8270818f00b42a54045929a1274082402d82960014022806927ce0d5c90196a927de150c0118b5d14222e04a8a84310c7a00b4009933d0b362354373807f079a311c40187b52c222da48c9858f0b161704b4b4045808a29ca05ac6db141e04640634045829602a40028543000a052c05a86db141e03fc1e281190ba201146478b010be9046620b832b0916485409840ff800a052c5c08b5d086228442cd80c72a2a01fcb548d7719f5036606183cc818f105c1958812816b00142a180b480cf2e045c48b85167e1b9c03340b582962d7499e8b8514222e0486586370c821b9c35f900f179a12bc25b857f2a2a2da420b8e4c81470cac71740998dd21bac5918245181d019e32091ae809f406c2c340478ba211f201ed4130ded0036374856f041d001600291a7000a019c0018b6d16e2480c04c8003000a2db40338b71001a009e90185d1009e0362006c5450006001401e8b6d00ce2dc47a6825b1e321744939880f0fca01a4b5496890026480c4c0816303024fbc863851120c604fca68802722da16a44258fbb070a4f8c137802902f652ac34590910c7e003446e4027a4e6203c3f280a302da011c1c2826f1c1e18ac31f8a3f001b31045aa4005807a019c0068005004e4e24422819d00731b6c32a956d0a761c147b983e507ba51ec252855d0b55009e002803d00060232002c00d004e0014016d20301310016013800d007a019c47b802d000a397445c82cf0ba254ac77f853f02d23e82016c03d00ce2d6c36386e51016009c006895b005a2d340d89088805b23dc35c804502c61622013c00d007a019c001961f16f200b405a8e5d16ee1b14013402d8006019c01e8b79001a1b6c2ec8a190392009e01e86e510221f34001806716f20034ad186db00061954ab68705285a0f942b684a502ce483c59c400d818e009c0168003007a023400993890ba200349058038801b54ac2e88145032e14fc1cd894b103600340108237224a4ca47ba8f68818f009c01e8067108900e67a693611e3203fc7d04027805a009c90180c7069e174401c40af815e3242063c02d004e036406340f3a4064a04a4d40d9a4063d34a95938122663c62063c067170e00b40138067007a23dc063834f1ef20f3c3f6863f19f9031e01e904f100e3814016802700ce23dc0ac8005028a1744b5680f311ce0ec49a084291efa3e32057c25b015d012e2e88ac6804f00b401e80032c3e2df40a286e70d86413c9048807102238143e6873f0702031c01390550ada483c4138c7b16720f3c31f93e118f1009e001961f07022ddc5be904f10221f344038e050dce1b0c90480d900960d3c7bc83cf004e2d8a025c381000a051402f804a81b32ce42288573241d012e5ee805d023205ec0f2820503fe16fc257804a818f00b401e80032c3e2df437386c30266482439f8381209e201c70280c701b20d3c7bc83cf031e39b206cc02d000600f45be8133018e13cc37386c324121cfc82788110f9a587c29f805f07361a448cb897b1671031e4a98a6d0212079c5b1402d807a00b4063806909021b9440788070fca38143d8915b26e622bc37c84310af20f3c1728ff2818f000c016803d011b268c1cf8a6c805b1514016808d00d200f424086e510221f3440787e52406004c9f393ef0046418c06c8f4d031221d4a3493db018e45fc09f916d008e0e1413780291c1e05eca1381e50c7e4d2c59d8c411665031ea8a84b5018d0626046803d005a03647a6920327ce4fbc011801300d2120437288110f9a3c64425854d22fe060409f8873070a00a40bd81e522d616fc484857301d315bc5af40d9a9121532046c02d26d200f400184810dca20440468b7d1692449c5ab408d807a120437288110f9a000c5be808d1672483c3a185790c7a28aa046c003007a00b4046961f09da0ed4192408d807a120437288070f62000c5bb8b7d16ae4d0c5b1402d807a019c422803d00ce023436f8281055a0a0436f92130dca20443e688071c0a000c6198bf311da2a5437c9127037a483c1d083cf17a6136c2728baf122246b49968387005a303452883512361023601e806724261b944088b5b011a2d348938b86811b03a4033803d11ee03647a6825b04961744046846920c6008c8bf916d05e60f32074c067007a2d6c06c92130dca) (ReplayFast.packedGroup 6 0x4c2a18088803700c4001800b005a02340348017000a018c36d95a30a860f34122801b0185018e005802d0062000c0468069115e4dcc00284c7002e456c049904f2382150c403856d270a4dba018c00b005a4dcc3638017000a1b9440487a70062387494a854326dd00c6005802d0006023400b800500c6150c044803080c7000c005802d011a005c002806301a2020a031c00b005a00c6422810d0c6e22b2016c005005a005c0058031018e01a400992032d1202747a6823504b6150c03186e50ba24e8c78c88091f4218a42038e430f4e18fc255896516a20304511857f1685018e87b8b5103620eba018c017001600140018a0b00622ce431e80ae8063002c0018b570d8e0014016801703c2131c5bb86e5100e1ec42a18b492112424c203856d2cd6523c8e095eb08ba080c0bc81cb1e8209f4916402d80c600b42d39594805b00c47a6824b04b60014016806700ee16341de407780ce1b6c01894d3001600b41e296890dfd019e018800b1e9a005c01680670152092c12d8b8f0ba20ef442e84690abe55e48318fa880cf49cc40486b9017d018e0028017006200b42a180890062033c016801700ee002c00280170062150c93988090f4e033c051930b0362140a016c031002e002c002802d00c6096c125854300ce1b6c05a810512b65a2445d863d1359041608281070232482436388bd14ed046637488bd14f1041e1d7930b166a1ba4904946b22e504165a286e908c902d666083bb1759019e93988090f4e019c29b85a712ad019e35c90f70f3e2d443e78532805b00c400b800b000a033cb44854300ce49cc40487a7014600b450980b50c6e255c55040b5a412011c4fd402da4e6201c3d888090f4e43dc0168b5b12ae2a6c0239343151d00b693988090f7618dc2e8807b008e3d54503845509be079c2a9802d0afe0fe2051cb4d16a22d2c5a189250d4603f2018c017001600140018b79141618dc01880b5000a005c103800b00062d5c3638a0b0c6e0414051922f16c504160018a0b0c6e1d0a07ec6c70dca201c3d8880f0fca10c489e86410a3a04e430440b5967202be45e89488063000c005895316ae1b1c5058b790c6e1ae400286e510121e9c0188b4919c24444ac890f70dd226c2018c0170a860012013d0f717ee482200bc00b000a005c36d91e5271259bc06388f70c6e009c29e8f1f208e45641f18031117a5452013c0050016000cb0f966f002e4e2406388f70c6e1ae40139515096e02bc34a81552d1102be35c86e50556202c31f80552d222b0a013c00b000a000cb0f80172712033c05a854a802f009c00580032c3e004c005966f002e23da013c00b2cde4cf40139515012b18f487b402780164cf4001961f2712001401388f7098e03ccb1e86152376472c198863f094e02f43f68147079e4f8a013c00b2cde005e08b933c8017001400580170db6479404a8027116e0c82013c027000a02bc5088095232a18f400580170a862d3c2a08b5d040e05945c280fd2d2238bc31f84af252a19fc3d540fd804e00140578b690dd2150c5a78095232a284431e854116ba465426e9298812b00140058017015e15042a180890295005e01380052ac2002c0a58027000a02bc0098a1122b62d745c286e70c6e005c2a1919521fe2d3c41087ad2529005e01380af0296002c009809514222e1431b915b0dce0594022948921fe2d3c00b84af1f49005e5088b850c6e059419a8017080e477c5b4846326c102be01393888017009c0029561000a002c8f286db0296009c05786172b46541c9c480bd0a8613341058e2f00360362057c00b015e03461e683dd11ad02be01380050296002c9c4808312b228448ca807f170a059419a84b7015e434467840af9aee33ba041c6db079a52241ee8245018641bc18a80828017009c00293890a82002c034814a802f17ec12380168017001401393890a82009c002814b27122d744ac8a11001602bc06884af098e465431e8543169e102494a928b19b903465ae8a1101a2150c8ca8b4f0c7a137407e915a81a32d748ad922b12b247042a1856d169e034437a863f0d1a3b349d480ed0b65034626e882b105a1e9c3da8505212652d2057ca11170a18dc5ae915b24561b9c2a190ff169e28ec539400b800a171c0a58005004e4e24005820b040602bc34740938416080c04980afa7524eac39889f88127082c2ab82030d1a445c7f48d0713f1002e508833502ca2e1431b800b095e0582005ca11170a18dc0b283350416456c3738959001603448ca807f19e1002e4ac9489001643fc5a7848b080e20843d68e45281e2a22041c01b2a8a4ae41c3400b8126002c01d8f6a809f24a403f89b2805b24c4497857f1271009e0a5802d015e00b43708005004e479429e8f1f208e399406383e30a822bec31f8b8514222d3c01895150c6e12dc2048a7311fe041cb19908f0f561e84389847b05b21a02018c59320d6020c9cb8f5b041206dc1a28486804f052c0188027005900c6002802d0a8200140a5802d026a2e145c0933d142214542da853d21fe2d3c32086cb0c6e207c410826d179a400c38987ad097e12cc539889d114223fc0e6867d020e0c6c027402d8296001401880c700d200b2063c6db23ca51fa016c14b006200b400280130a9602745a780c713c62a2453e8aa309ba18f407ec6e72531031e87f8b4f0026)) (q (ReplayFast.packedGroup 6 0x55cc0018a0b11f22dec5b68b7d16ae490c2bc930d0c7e391c31e84af04ae2ce2002c001078e0012004cb7d16ae51245a440058002003c024800b00060cd40048027000a040408e80191db605dc7eb4005801e009c001804900160f0447c8005002e510c0018a0b066a446401d8fd702e2091c7828385014e257201dc8f913a2273c4e6814f24fd005e0018049078223e4002800f004e510cab9800b1db600a4b12803b008629d405d8b7b032a110c17580170b8e122c50d9208800b35c4024800500970bac46740278006003c50583350092002c1b68f81020200646a78ff919163a8c16982a5027500664dc89d10c9e273a004c0010016150c000800b024249d41e0800f066a012400180090d5a144c021951f13463f5c0bc817101110026000800b0092000c1e088f90032286c013800880330004007833524ea0d1c09080d30d62003c0b595df0092000c0b88061070e3f5c1e789c713a2273c00c8826802f32c44a9400b801e000c4408b7a8013005c61a4005983a30b461a8bf5186201ac09b40018106012c2a080030096020c00590f50002173c00280092132554c2a194dd29190026005804b010602bc00080050126018c05184dd001247948dc83792b4a026c05e86e90416014c835808b0b92121c245856d08aa101c72b4009801602bc000809300c6028c26e915b0dce014c0018083001643d42e780050bea101c648825f18121b3436f9499001201dc5d6813f01360e242bf90af079e05d2029d2c92329000602580830a820004025800510ae0004025800b015e018c05180950da210c400190f5000a0f0c0298081232a10247288e8505f9020621886d1014647042b6810b026259aa029c0830096082c101800b012a10c4040919508120bf4257893d00a5020602580830406002c263893d0416014e0b793e1070a3fe44ff40018016020c03180a3012a02bc218800321ea001404980531812101c000915b0db6019c07f919480c7012c2a180828003190426e84310da2391472882fd0f561e942c284bf0f2a1f9470287b1089e310487e80010a39014e60480810bf617d49c5825f044d012e00283cb000a001c2a28053000a012c64890990b9e093412f80988097014c0028c090016012c00280632b461b6c02993890516020420a841d00e5018e02980051812018a057d37316b9018e002805300c6002c9c493ef22fe3d3412f8023027e0f0c046c08d0111012e02580051812014a025c005000e012a054c56d041d028e9b78b4e813745745b4404b8a8a014c002804b0b9e440404d85f4813b1ae4093409b8b9e026620a93bc810317d42e98080812b22bc5c0404b800a001c002800b00a6020c0258544812721145c2408d9c4a05bc1458a8680e7418c03940678826002420d80728097018c03393ef0046418c8bf813f2b76183436d83c305c6012c044c17b284200a47ba838480973894025408380164e22034c6b10ba601a2040c5f50bf61aac12f81fa80ef3024011825f1ed501ce011813f25d64e2c1c440698dc2418ca7e802280cf097c20e85fa80c71ac48808e0280a7002c00190f4805b1b9c98692430cee391a005c005000e0014b2380050016014c016800316ae018c033885716f9019e59c961f209e20243d392951291018e016800300162d5c00280530d8e587c0f080e323762ddc31f866108622df4827880f0fca18241378a5e80a70014b23802d00062d5c5b680531672018c001800b16fa1b6c0168b570d8e1b9440887cd241e15b403740638d8e1b94b43881080a700b4001800b16ae2db4002832d00a62df436d95a3146d014e92185790c7e441c723402d800a591c0a5401f8ba2440c27c400b800a591c001801f005a002c0298b7d00062d5c5a484dd00c62ce4204908880c702645d888eb2531002e00585430059014e00f800316f21bc43739169029649cc59c88090c6a1e7a016c02d0a8900c63748e60802f30c400b8c1c805b000c00f84cf16f22d5c5b68053005a2df44ad8b5716ee10c46f6894d1f7e3d740188df2803f018c0058005003e038c0338069000600145ab8a8116fa1b3436f828125d60f0c53d88fb028618fc70483850d220f3c37b882b105a1e9c40586e5152e25b45ea937f02121412034c59700062df45bc8b7716ae000c5bd8b4909ba03f2033c00b0a86007a031c3cb0009007e00283cb00062de400f8544805b1b342bc8e7d0295007e0018b6d16ae002c25d802d16fa1b6c00f828125d60bbc0318b7a803f000c0168b7d000a007c0054063812e2d8a00fc6db06762894039801f147900b60018b5716da001400586f1005a1b7c140810325d61044040402d8de215e4005800509760f0c19d8a25013600b455e92f10172549c0a186ab00463d546f990b927d900c62b78b62805b289419d8e030006026c978843f004604fc06681990a1a3dc49f0856d278a16c425683cf005a30c44138c32805b00b461a8c1f090239f2016c2af183a2fd46f78c2c8017002cb238004803703e435b4017a3062ec45fa88eb185a12e42bc92508017000cb0f8b7a800b001400b8541002e002c0028003005a02349b986c70062006c70e80630026150c30b8fd126de22bc2b684310895018e01680030016023400d8f4d000a00c4031915b0c2e568cb1280d880c7043404a8e1c803700140188003001600b404680170036) (q (ReplayFast.packedGroup 6 0x3f42e885f51e9a010c20391410caa531c00080610a86390c8ab92e52cce0244255922b086255bc79741038b921c0c6e240ff8416018207ec54100c103e624a94268163342407c846329ca56c4abb862d0162064432c8751290a379207dc7850d1d03e623183c3078a0ee43ce856909da03e4584855681f30ee42b484ed0d5a0edc0fe40f78a7e018207ac34d1c2a1fea077c0011581038e0ab806081b31b342bc84dd0dce1af48c38251031a20845e687ff0382032c3db848f060638ec28d406180c2011a00cc4df0031035e00095d881a725d463c40d18d7618ec44440cf8862259a066d3a91d9a1ff2062c633012a0f1c06240c780222aea061c58d114a0c5c38440b5a6ee16a202cc46307a602d431f8b050c5a15b415e80591d86524a05fc00122ae003c0d140b58d9e0f4c37b882b0f02524c29c87f681673f2c3d78b468163064c5c940af8d9e0f4c95540a78ba2118c2798d0902b5028e2b9912b11662f32050c0011575026e35f959080c3003c03040998002455a04ac00125ed024e2bc882523ad0246000896b16b9023624f934c80a302c4028408b8aa216a2044c2352275020e12e8f4c80f700048cc407780020e42039d053077d01a6034806700f21a3c34391cb094e188c2fa85f720e20fd4021833d0c4e0ba403d93d100ee36742c7876322ca020c03981bb0a223e82041d3f3009644e203dc55f13ee172203bc2e90b921594729824b171d01ce1e694f9077d01a6033849b0ba23c647a6806920e201dc26694dd29de13b485e8e9f032201cc29e807b2792012a040c22501ed01ee313849480ef3c647a6804307ea126c83880690ba201e4a6e882309a213b485e80db00e601dc110913301de03d403d963502f6485a03dd09d262d01de0008f1907ea126c2e88f4d20e253742768069217a01cc71e90ab00ce1b8c7a680770496093c1c8407780ce174478c8f4d093641c4a6e84ed00d242f403986dd07ea38f426880e101b6208c00291330a7e03bc07a8193051e3f5c63e88cd1196231446488c307a618043f640738d6e38cc07d913280d3126c03c85d100d201cc26880db1e323d34021849b20e201e41fa85d100d2019c03993c5213a0014a6e8ed91b3a14ac9b590e30a5244e403b96430c3a001414780a080ef17443cd9635293a4e6a039d4ef1e8901a624d8f1920e2163c95940678ece19542528f190d0e1a2483885a31db1018e000804907210186000873280bf323ca574053824a046c023404f878a0f2c9cd404b80021b8a01dc03b1d41011e000925c807f0004b33403b8c4e304a01ac035001e088c18283c1276e0b3a01ac0a707823f72014c6331079009e0139336803f137496440039e32104caa185d12aa231e4231801f0a1a0b0c0019064804f003c92e401b814e02941f340199012201c3dd8e051395005e231954f078a024415140159cde38ca005c8d3063a23f2004d375135500160538f128007128433940018002531c00080031129000600580050002453c0028001068e002c97080091f12557c1428613078201241b580290371002e00280010016005448b8f4c802b0004002800b00320054007803f002d00660008005001600541e080490dc217ec02f8f6b0e0e04ba00bc24f00d2425200ac347001e0dac127826100d23532005c0050002003c00180090792246c48b8f892abe08a41e08f81078e282c024955b275a48c4645400980160002002c001000a00241e383c1032d00260008049000a00041a3801700123f0c00a85cf068e093c1e08294802b000400286df0012005400b83470c263a0c1b485fa802f00041a38005002a061c00482850b9e1b7c7e180f11dce005c1e481830255005e1e4959c802b0004024801500020d1c004836b04c2093c1e080050b9e1b7c00b936d1956238200bc015000a1b7c0048001068e0dac2e783c1049e00a40dc801b002d0056004800500020d1c2e786df0d6e0dac130824f1c06152a004c0010092000400183c7078223e40258b7a800b00041e4800900020da40048001000a00540078019004e04749f44027996e4d942fc4019801e49d465b8546802b0004002800917860444b394009800a000400480150782012400c80270a86588a019c49d08823f840cd4027868e0dac12783c1078e003c2638aad004e019cb3986ad088e0f62013c4c7291e59ac0e5875b088e01ecb5280350d1900660048015000a00042a183c12c4600140008347002a003c024836b049e09841e383c1293259cc03986ad0d56011c03083d8802b152c0048001068e00141b58261049e0f0402483c7001e00549e585f3082e0064912802703ae0e149d6889922c1009e1a3800f244a0dac8db9571078200cc45f81510afa1b9c4b8863d004e42f42e1873512f100ce91291b72ae2009c85e85c313521cd44ac4027a9de39045784019a36e55c411a8335003254247eb40198166035c4b88a1102ca26cc494804f18960b7200bce590be900260008005009215342a2834706d6098412783c1001e380c9e5808d027e3852002c001078e00640008049000a0404001800916f500160018001001e282c00c80050092002c1a383c106d623e4ab99443002e00cc5bd82eb16ae2d24372880924121e9c31e8e451672101c26389c500f659aca478257039600d200cc00500020124005800f078249d41e38543002f) (ReplayFast.packedGroup 6 0xecc03340979142000404b886f10ca0e640078854812f2284000839510dd013e04b804900f60a4c06d8061023602f404c853f0122013c06580d6809f0004024801100c202f404c853f01221b1c37288090faa013c1e5814305c210c409987c302720472065c6c70dca20443e6880f0e260004008819f00c2055c3198e7d097615ec341867b0b7e0be40e380c91e161dba05ec5e1009213fc7bb840d126604cc04895b5023a22d485787ab0f5a1f644088e710dca00fc34b8c7721ae035a04bc097017a02644998091000202f409386c3012e026406580d702363ddc827813310121e9c4de811d055e001c058950c819718cc88d86e4817b00041e48010812f000400883c900020044030853f024e055c06d80910af2490c827863f10221f3404b920f0266048c05e811d27ea034a05ed04f10221f342bc920f100e1ec4921882706061b0cb08814b268639f42168456812f413c40887cd100e1ec440487bb248615e441383030d86136c27680bd0462146408e84971d92025c0658f9a8237000408d41538162267a08dc0110792046c31d90f70269046e15880ed009201840aa80d702a6050c36b86650bae046c7c88f3d023a1154374814b012214fc15d80988237000400880610bc204cc7bb84b90132046c29f8091012e04747c993db28ce0f1449141538d8a000400886e510124bfc0a9415580920b4466f8c77007e055409c811d0dd257ea0aac049110a04ca0a9c049057d03b602480da81cf02540968a968127095403b407d8022025203cc0790ae901c69818913180501b621f84410042057a026c00f026d00b62bc86e7005a083c016846d0972024c32486470b6a145433a86f101ce16a47f7855100fa07bc0f881e9009a555c2d88c6103b6077c1e98c5100da313a026c4a5095231c46358071009a0fc4447407d8a2a1bc42da80e70b521544016846d0cea3fbc34984b90126192432386cd0af2067c2de8c550f921f2c3e3932b03aa1d143c787b51c0a129425481571e8e397c6058c7118d60f5c02683f108b21e64388873b0e4e01f474b851a81cf00b423684b90b6a15e433a8c72805b055407380ed005a1bc428a85b51702175c0a9846303520ce431f86ad0d6a13b494284af0125054e2bc81530f9239ea0a9c02d0dce1eec0a99419181d03b60aa802d0af205641e980010976024c2dc863f0f921eeca0c80ed15b9056625d82fe82ab00b433a85b51baa0bfc1e98001159900b62bc802c82a71aec77140cb819601b203ec07d03e206aa0a8c0490025039e25d80e6829f070477840c78002031a0a5c6c722f5052600089c2828f00044b540ad815a25520a2c0010345050e00093f0827f000452e413b8002156a09cc0b1204904de000899c826b0004972413380025152098c00122a504be0009246825b0004876412b800243aa039c6c500e504a6a709488824f000449a402595ae0092013c001004d049600092788243199ca9d411d80023cba08cc6ad0e99043e31a8a4681ff115481f40f999720a7c6d240eb81f23d3206ecf83131e11e206dc00127d5030e35f8637104102f61188371104d01062c6889301ba38bc2c680bd1f8e51e40208846817b407408c80dd1c5e01842a080eb017a1ab436d945d1f82043a05ed01d01ba38bc030854101d603fc2c68709018602f406d800107ce464c482410f82f6036c29740ff8b1a126c250878a81d7037471781190942163406e8e2f292203fc80b8847021e04740758049025904762b590bc81d70124087811901fe037471788472346163480b94910a863ee45c5947901c20b0431380ea821f04641e080dd1c5e40748ea8eb30cda0914aba810e823316346609691114a1c2c356945d1f7a18aa088c1290a861c3a07fc0ff0d5a06cca2e40ff8b1a1c2407f81d90316000477440ff8b1a1c241e280ff0002006a07fc58d0ace229406e8e2f09423f1c2318fb881d70bc41e640dd80023f1c06e80ff0b1a1c2c38486ad28ba073c80e852e81bb03fc0e980dd203a16340758fe9062e129c1f390e5041a01240bc810f851e01da075c8a50d5a51747de88a50d5618aa06ec58d01ba043c07583c31fb503ae06e858d0e121c2c356830b0ac6129c075410f9bf605ca075d01d0b1a03ac7f491d328b9043627289008217133c624410786820b12082d3af0bed040e2a1806081f746cc34340f5ac8e010a046d64700ed01ce36586d1180501a60009636806b00d4b1e80f500d2037401a85d1098e4f54a638e53001e17d494086870402104c08780fb079a074c0e7807280d3174401a84c7298e4704034808d001e0cb42fa92810d0e0cc42098eaf021e1d5c00981db01f60f34039c62700e5023603485d1006a131c9ea909f00d200d426385d127aa023419980f5aaa600d2046c035098e121c23191c12cd602340319300811b01a419780350826106c2e884c7298e0e3c081801301ea1232034d63d006b277c01a404b8c7a200a021c3c700ed00d601a85d11e9a409c07e80430c5e3e9c8a083b700d21adca12804a80d3229c1fb4043806a1a24a63868f099a1d442e894ef0bea01a4a6e939d011a4a9201ac0350ba23d342fa806929ba42a4a11942710963b1c85e800107dd00d62e894c70c5e3dcc32b86851e9a0b7c0219165006a4d82021cf4d0ba218bc16f93bb014a0ccca468f730ba23d343178fdf001e)))) (q (q (ReplayFast.packedGroup 6 0x8e1e58015009e012404a8049013201240988f190c32101c856803e80370054027813a802b008c1e58041009204c407e80150036051200ac0bf00861ba490480010036031431b8043009200bc020801f0dca20243d390af080e54cc00a805f004e2762021c0490d8e051a017c3c50045006e011801f0002541c020838f0caa55b47798705190a166405983c50035008e02480010132011c00880950a82174404880fb2111007e36d801f00460f2c0088049011a0252011c01f01ba01040118049005e1b6c36b86d9008600d429b89ee80871b5c024803f0046007c024802f026e1b645368a63231a051a00fc0dd008201240118a910dd200bc53e86d9151204dc0218a97006a007c06b4043804601240178a7d0db22a2436b8b81231a04da017c02301820374811802300821b6c36b86d90d56012401780430caa131c3148eb908ba01b40088061040e01dc839916480db0124536404381ae03144f7402f81ba008c02086c1009200d406b80770262591c374927f13b1009e1ca85c51a0a092406b402380921b6c06e80410046009c01786c1072a00d409880d713ce1ba493f402f804e008c024964700f5009e01186db004e0374011813700821b6c36b86d90d8204ac0248011078a00fc0488395118213744f38aa50c7600ba013c3cb002204aa011c06d1e9a037403680350046018c12a82a100821b649bf86d7170204dc02490ff0d563c647d0840719ee0f1401381090a0e1ea402a811c804f259c4b9895f019e5a6a011c02701ba01b4a6380410d5601240118f4d1e320414047862b1dfe1bf433680432a45023e1718ed28087080c105808e8047037403694c700861bf4335866d004604b42e4402380da03740208023020e3bfa011c0dd008619b403694c72c8e1aac3138f4d2932041467b906b059a039409e80228087037403680411ee6010c083c5ad1e31010e36c804300da3dcc22a86ab0c56037436b8b81026e0104088830f020e1c2a088c06d1ee61174a6380dd022204b6101964c822301b47b9845501ba010436b8b81026e1724083c56d21261ecc3dd871916d101b606e806d0caa46ec06e80410db21b5c03686ab0caa18a44a686db28463804099937f170204dc646841f0862369c6328e451bc217fc3d291cf020e4634566406d82661b5c5c081370db61b642188111191a107c4758e451bbe31a43d58fe100da1f646f58da90c3e17fc083411182661b5c5c08431026e037402086d9008a0444035812d080e10c463791e8825b01246ef840d01cd044636c81370dae2e0409980dd008a10c402483cb04720424697811128ae377c206812c820f2b840838bf4828b012406b413b80920252099c6d90092024207dc4070be9037636c85448183012453940818caa00e416380ea8077012404093668013012407d813b01f61ae42e894ef007618fc78c84071e9a08d4000803500920544373800b123a25e44d080dd13321fb406080090ae6054a07dc00b135102f604c800f0016266a033c1c105ee053c3aa8132807703ec3444039828a086c20186550a7600d478c8417288200e401d853b0436019c7de830f217a02f478741458ba217d410d84030caa14ec2e894c702821b64ac2800119a2510418783e708360b348714141806a151209bc04901310366721928706b1025e04b80d8813f025c04f4133812e1cb207cc0970e5d031e04b8e88814f025c74d4051806a04a42a6404386b60242019c10909c60d8a005c2930002010c186800b0d6a1abc39c80330f35002e14980430002002c146830d051200ce18a94b08017031c000804300a20f04053839904420daca8880430442002c06383c700a200041499627026e00cc053839902ca567a005c0c7078e05dc149800100860c3406380512c4e0f0409b8033014e0e5caa088d3001636146d882a519da3b846544065a9622e02028c29300c5010e01980a700ca0a6c14b836f008604cc02880f91c46370a028c03300ca0a5c053836f008604cc1498001028201447884141826e01947eb829b014e0dcc69e81dd000205c40a641378066010c149833482670a4c6a78ca51b220c2419b40438526010a032c29300ee0124053839900020f041f495111b4900ce01980a707322dec01380c700ca150c29f8049014e0e645b983c115f60004a888b89052604dc37c882b078e4bfc50840658066029c1cc8b7b018e2d3c2068049014e0e645c486e7078e4c1c50840518092589a019c0a7073204cc53983c71e9a029c1cc8a11114601240a28293000200cc03290d902aa38540a083c107d201420aac04917121b9c01a8b730ba64fbca4c85f5169e2cfc0a884070d7a12d4822895880cb093c13085cf06ca13d2019c29300ca0a4c09b80a70732000486c8b81052600cc30d4145814e0e6401340a7814e031e1498076814f056437380a7052603bc36183c90002031c01a8083027e046e93f89e6814f0a4c07781590de21b9c000804f0d7201840aa8abf014201dc55c8013010617444f3904f10122044ae381492c7e051400c91270236029c09b4159852603bc03b8049024d05560aa8293000201dc0778049024e020c3618ab913ce12ec31b831d10b1055614980a1009e03ba0a5c6e7003d04ce14981248237000455b839916d103ae32a80ea81cb0ee41d980e481a71bf431440cb893e135205ec53b0436) (q (ReplayFast.packedGroup 6 0xba053c55109f900ee2b2803a814b15a401d408588c600ea03ac193007501be279803a808f18e4023404b8d7e012a035c0750195019e35e8a3a80531aec01440638016029a029d4d70389013e37595fc802700140094039aa66101c7684037801e019a015c00b009d0086042806a803718ec05f4005800a000401040059d5e000409e83c3284a00141f086850e1602ac21086af014a02dc06583bf019a006c06e80390d5a00dc02482cd00560ada01bc00507c202ac00d94250d0a108438586ad01ba168c75085ad2aea144a002c01b006e02ec33192fd07be1b6438585ab0162001201bd4251d42038474f402180c604f40a38021006e1aac57e40378272006ca118037276a0b3c0028ffe806f19543148467284604e4b0c8cdf01d6006c11180372ada1d9c08c80dd0b46459477b813e806f508c16486550c5204e480b87011b3a5202010c1470caa00dc44b884d0d56508c314805300424f5ca1f846b0d1a1d9c05c8eca80a7006c1678e4f24b61d9a01bc14700c6195466f801b0092205c22e806f0d1a27c4198832922ca00dc35580dd28460b3c1e6801d029232247fa8053037607fc2a6406f828e205c22a8243118200ec0a180eb002a337c09981310036012425784cb0b5a0f340a486d92b0a00dc03780ad0ada1acc2ef814b0a26048c08a83d482970d7c060915f01890526121801b243e007c01b925b00dd051e55a80628287012406a413f8a9a240c289408386860d04041413d80c604cc70094b7087a0a4209dc59d007504ce66f8c768037040c00f8afc8007000c00d405f8006017a038c00300e103be00180ee8263000c5c0412d80063752095c003191904a600188ee824f000c11c41258006544208ec0032a15046e0018bee822f000c44e41118006228a083c003162904160018afa81f7000c5b940f980062e12078c003167d039e001896881cb000c49b40d5800629ca067c003158103160018a288183000c52140bf80062842059c00314a502860018c24812b000c5c4408f800630a2044c00313f9020e0018aae8103000c588407d800627ca03dc00312b101ae001897680cf000c4d94059800628c2027c00313510136001827701ad010e276803a80830324033403fab6600ea001c001000500be2b1803a804742f401d401b87960d6c0308001002a0f1401188ef026a2bec56083430d9e006c017939b007d00be2a180990b9a2cbc2a0809080370d6c030801500d6006c06b402386b601842a18099024a0f1400a8541003e024406a8065007d006e000835b026a150c2a080990122052c206806923be2b0401d805915f50066866803a802f12d441440158142003c0734011809a0242004c0410075000e027801100060184b238035002a04a401c8013024e00241ca80428013004400180350012013cb238015007229ac03081291e9a3c64203807b15ce4cec4078795024e050c04786e7241237f429f8ba8802b006c09380bd0dce00440048003009e591c00d8013002a3c6420380351e9a01ec99d88071c0a20243d382350ba229ac35c80190a0600ec26d8f851f423bfc047893b28c2276200ac01b024e0044001801b00260e54004904f10121dcc3d380bd004602247a64003801200442e880170006040c00a80d7024e023c05f86c3081212dc31a90891aa24a4c15580910856050c31f918a8007005c0818011002a049c008804f00121b0c37288090f4e000c06b807d01ae1b0c37288090f4e000c37383950235000ea638003005e00ea03ec11713b100be78c8407215e02fa00bc011009e002403e802f0d920e5453584bb0dca2024407880710161e9c3898e050102087400a8e7d0ada020c2b985790076005c7c2840709b613cc2818a7e8107531c542808313ca3c640018407215e00ea041c6b90c6e19ec31f8b0500aa00ea040c011001200bc364839514d601f425d804f1e9a095429b84cf18ea4822017c04f002200bc00a80811e9a09541a590f715aa22f45674081805e004400a807d0ba2002406d8127017e12ec82780191c8e201c01d85791c0a3e142798090805f004410e804f00223d3412a807d0012133c1a590f701b6023c25d8c7509b212ec35c879f148e083c98f900f0f920be406481c30ca2517c435802e80fb002406b407b8ba2523432987152781013e03d800980220024007813f0092002c09386c30dca202c373801101061ae4af4897880871ae449f8ab91562010c4f3401180fa013c081807d009e02040208011017a103400581272336413c40487d5011e0f141579375001e49dc10a83cb2a19023e034800f0291020603e803b0102006c05e89bd0f5a20448278126810301f4081804e80fb025400780a080db09ccb1a40659232419c4ad405f8c7e1904032403b80760472023c40f2c9225f2021c6e7096a06c4822403b801e002c4cf402f8f8a03e2013c371256d0026041800f0011008e49f810914a9006e0118027002b0054024801b01b6026401f8e71036220243d380810092035c857833f1c8a04c403495b5028d006e00f801b0cca3dcc3b590770b9e012403b90c52a86324412d83fb1c62186411184d2804f0124000807c80470f140248015009e025400f800100460f2ca6385d11e9a33dc2348467004e55e412582b501e200ec01796a1084900be02494c7284e19b444f804721624982013c04900f5) (ReplayFast.packedGroup 6 0xf2c05f401d800e016c08286bf0dd6207c3ec82d1003a0054a0d861902610076067800700b6020c082806105a2186409886d302ae1bac35f819f003a15040338010803b045c00386eb10321dfc3cf87f101f612ec33d86831f9a20a4321804103863a441d6401b8d9e1bac40c94390efe18fc4029492803302142eb8f3d0c5e18fc15e803c8027006c01a8015001e035400c8105000a0254373801321fe001c3cf881910561dfc000812500ee033c77d86cf057a50e431f801d20521db200ec035002a0904ad580be803703bc003800f21fe02f400280950032041407d80e3003a0044373879f10560f4c057804f181601bc0be856d0075006600280950dce02f400980070786006493680108027003c05e8013017e02340564013801e03541688005012a1b9c05e840721fe001c009811d0dde1de400d810500320944008401b803656f2009c013017900764838096802710340098014803708d412085fb0029001e003800b003603d400a8639006d006e00580bf0c7a00da003c02f01aa009400d8027075200840008125000e007400a80db01320f2c206807b281e015c7d687a5019e02447029013007d00be1e3801a804b008404a4007804e0ea40128021003a005431d8007018a02ccb528c1708aa021426f8015081a0ea431d86ed273604c42e686cb224240bc0bf834301aa0f240724007803a0054012802713d2001c1e3813101aa0d0c04c85cd081a1bb41628090804f0094010801d002a009c00d89e90786001c09891bb0102041c2e68073086218fc2068e450fbe180a00dc01d00360052013c021003a005431d804b018a02cc04480c1081a006402c84dd1c8a15e43d280011c0a1ec403e80270df1009600e802f0e7d008601280a8803b017400080330032013400e80330032011c00283e9024a018c041804d006a4e6c2e896a51a3604c42fb85f5017a08d49c0806d0c02101c01084551fd620ac3dd912b025d018e00780d4803b174400e405d800e00ca026c04d00b70f2406a404d87960d6c009804c808f009407c4033804a050407c4031810a3dcc2e8862f062217e406184891fba0f1413f402f804a0f1c06b40258c6e009405f401d80de0072012c025078e0352012c35b0c66023400a40238236003200fc109001b012406a801f0152017401886eb0d7e043c02380490062007c375805d0d7e20643bf90df0f42009407b80a90002024400692cf041e010c2b6857b0aee045c067802f004611540be8f61282e124c16a83d100c500960248069009243fc00f80a900620ea437580250ba23d3404c8093081203fc67b4025803e16d4002812d099e107c0958de2803f001402480d7009203b400f802500ee00c400a80090dd60ea402480bf00ca04c40a1834301fa09040868090804b012400f9169002a03b4004800100621bac02380d50686016c0038131004a389c048401f81da17440048061000200c41d485411e32150c024801f1d1e390c06c80a680630124018800901b602a4019803100120414023804900960f1404e88210f5a1e8c3a5805d0032001405f809100f601fc23b84550172010c05081ad014902e604c811d1f69028641087cd014100c6018807b078a0412018c04b020a00640198047017202740a180a9017602fc41087bf01e2004406580311d9200540d081f8817712e4078409d8092027205cc04901aa012406d80330d7e011c41087ad00ba040c05c80cc8067041402480d50dd2002402480db078a01ec02580bf009601741e280bb002a01fc37480090d42001407c80330972010c6d6810a8177017403f86e900120f1402580051aee03e425c810a81430284a7340a9800a0512050c8210f4604040218513080e04b48218475034e115407380a9005d0176024806880970f0c0824047800a012405d4019878a03f400c403386b602fc08e80bd0482103c1b187dd0eee1eb402340198002033c08a835b01ee047408a834100320014000835b01ee018403b80bf026a1b9c019806900961dd41b18235048200548d48c910bf617dc18386b30d5601741c640338032001408a835b026a1b3c373807b01b602fc03b80f701320d0435f80dd014218ec00a8f4d046a00ca050c4df0dce028470840dd822a000403780dc80eb01d405240dd82220214052807501e60054120801b0231006600c80dd022900e635f88030eea0d8c11a8038818702142414019800202fc00c811506b604d408a807b019e027e31b86bf06b61b9c40f871310323814061874b12c21dd433a80f706820e4c08b811d06c608d412080150246324418d82d9026206bc897809f01d5048e64881310c8219f200cc0bf022a006403d411b8dd2042609d803e803303dc09b863701fa006437480b928d500661ad80db01ee04dc084806f02760064017817d08aa046c01f8068823701fc3a4847682331afc401877506c60d04067411587820352075c0d7013a09b2074c78901ad038626d82fb008503761ad80d6819b205405e40cb903e3d343d0823508ee116c7c140bb81ae18d40344037806e01a2015c0db0ade0242007c00f0055028637488210f7e0282053c0a70d6d028e32081308143172c34b80a2805302840608a6b048200a205cc4df026d02c604a92df019d02b6206801480bf0af402f94b2811f046c074808e803b02147fd80a5005e0074a3740ab8086))) (q (ReplayFast.packedGroup 5 0xf14001801d07960d6c002800701ee000404880bf01b6049400d401f80aa1ed4b08401d86b6007200dc0150c761b3400386bb0df24aac41580430531006648380ce802f005c02d8007002e0f140028001024a03dc0388129002a0d6c0418003026a024408280db0df220ac6808069086204c401086bb0c764aac00c4017800e00140078015003e04141e180bf0c7603540118043026a1b9c07b809100c21aec2a180db0af2009490385cd0262006c00b8068804b005435d8005001e04d4373801f020a0f0c05f863b0002035440186a50d4e02c2011c00701ee00140078091026a15fc272801f020a0f0c05f800100e2005403d80cf0682090431d86e70d76207c40180d1179a242c70887410eea115431f85cb06c618c40d282da803f001c07b8005001e024409a80010752049400f8d8f00f5007e000800507520494003800f026a018400a854300171b9c00380f70122036c37c882b0f02340406a8069282e05f4005401d800a04d2005c007008602140524005802a007c00e800701ee0b44024800500c203e4048863301aa150c005401d803e04140a1801d0262005405f86eb06bd0076011801f000e03dc7558005002a007431980f8803b0054024801f00c2009406a82d1000a002e35d811701f2041407d86eb013612ec00587c90fe216e4341900f1f9a15ec2bb80c9003900962a18006803f01841e1801e8047012400380f70121007e024800d000e001400a86bb01ee1cfc00f86c10dae04c42a180230dd2024440c8029086213943d892d280471aac04280d30025007e002873f002a001c00f85430a161ac400680050046009422a84890c52120c043866b09ad009600380430d76012426d80f700562222011c049001a0f1400380f7000a010c374809109e21ac435d80532a96199422a813101c200a200fc005009200341e28007002a150c805801f25e2144cab39053080e1adc64d85d7026203a4374808500e9007e2888113023e326caa5835500f1007617c80c68037048407b8043010a02d4009c0850155002605b8e66800f004c07c80010036001c03180bd00f60d6c08e801d0012025437380bf019e094404f8010801302fc35f8001019e0d0400495e90eea0d8c12080390029002600686e900460024042801101f657247da8131258e1eac11a82410f2a0054a998407097637da00ec01d0dd6012a00ec0630002033c1ad801b023a02f435f80070dde20843c387ad003e0074282401f812a0f0c082805f2925007605e84dd09be007c008401b80020f14003801300b6041400e81250d7e03e406780950d9e006c0519438803b016c00995d700b60d6c04c801d0043) (q (ReplayFast.packedGroup 3 0x1c07b8011078a041400080190009004e07c846d001a025406a86bf000e004c08180fa80271b9c31e80cb0005002e001800701ee0142002c00700c2150c06d4003802a001404a800301e2006c31c800701ee004435d800981be03ea001c017000a005435d800701ee000c0048011012a02fc31d801e8013000400283c3001e035400380f70036000c047808b002e04941f48dd7003a0114718948c8007001c002800b0786010c00d800301ee021400980a5256a002403585568017018c1ad801b000a00540008135020a0494005401d803600141ad800701ee049c09a809101b6041401680f88037040c003400380b6) (ReplayFast.packedGroup 2 0x203d40014001801e001c00080bf000a03e431b80d50d7e040c374800701ee004407d84bb2b5100060018007000203c420b8030800b000400580f08003035435f80bf000e03dc008800308da18f40068095000200d40044001817e004c03d846d001a025431e80d50d7e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37110 : (runProg 6 (evenMask 217) (s37110,get4 s37110 0) p37110).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 51] [57] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h46 h52 h64 h94 h96 h100 h108 h116 h117 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s37110 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3839,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z788,(R (R Z5236 u32 32) u96 96),Z788,Z788⟩,⟨(R u65 Z1703 65),Z5815,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2632⟩,⟨⟨Z268,(R (R Z4427 u32 32) u96 96),Z268,Z268⟩,⟨Z952,Z5379,Z952,Z952⟩,⟨Z1963,Z6733,Z1963,Z1963⟩,(R (R Z2903 u52 52) u64 64)⟩,⟨⟨Z440,(R (R Z4837 u32 32) u96 96),Z440,Z440⟩,⟨(R u7 Z1148 7),Z5534,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2145,Z7038,Z2145,Z2145⟩,Z3256⟩,⟨⟨Z615,Z5070,Z615,Z615⟩,⟨Z1386,(R (R (R Z5645 u32 32) u96 96) u124 124),Z1386,Z1386⟩,⟨Z2415,Z7505,Z2415,Z2415⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3877,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z840 65),Z5267,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1760 u100 100),(R Z5845 u124 124),(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2665⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4463 u32 32) u96 96) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u28 Z981 28),Z5416,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u71 Z2013 71),Z6803,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z2944 57)⟩,⟨⟨Z482,Z4913,Z482,Z482⟩,⟨(R Z1203 u32 32),Z5574,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2215,Z7092,Z2215,Z2215⟩,Z3373⟩,⟨⟨Z653,(R (R Z5120 u32 32) u96 96),Z653,Z653⟩,⟨(R u28 Z1410 28),Z5729,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2441,(R (R Z7586 u52 52) u116 116),Z2441,Z2441⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3998 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z882,Z5295,Z882,Z882⟩,⟨(R Z1816 u100 100),Z6043,(R Z1816 u100 100),(R Z1816 u100 100)⟩,Z2830⟩,⟨⟨(R u7 Z335 7),(R Z4749 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1049 u53 53),(R (R (R Z5441 u32 32) u96 96) u124 124),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2058,(R (R Z6876 u52 52) u116 116),Z2058,Z2058⟩,Z3018⟩,⟨⟨Z523,Z4965,Z523,Z523⟩,⟨(R u57 Z1239 57),(R (R Z5607 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2275 108),(R (R Z7263 u52 52) u116 116),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3446⟩,⟨⟨(R u7 Z713 7),Z5166,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5754,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R u108 Z2485 108),Z7702,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3741⟩⟩,⟨⟨⟨Z188,(R Z4248 u124 124),Z188,Z188⟩,⟨Z910,(R Z5338 u124 124),Z910,Z910⟩,⟨(R u117 Z1903 117),Z6581,(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2859⟩,⟨⟨(R u71 Z370 71),(R Z4797 u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u94 Z1104 94),(R Z5497 u124 124),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u57 Z2091 57),Z6938,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u28 Z554 28),Z5018,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u28 Z1302 28),(R (R Z5625 u32 32) u96 96),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2339,(R (R Z7395 u52 52) u116 116),Z2339,Z2339⟩,Z3505⟩,⟨⟨(R u71 Z751 71),Z5205,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1595,(R Z5788 u124 124),Z1595,Z1595⟩,⟨Z2560,Z7802,Z2560,Z2560⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3859,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z799,(R (R Z5240 u32 32) u96 96),Z799,Z799⟩,⟨(R u36 Z1723 36),(R Z5821 u124 124),(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R Z2638 u52 52)⟩,⟨⟨Z288,(R (R Z4434 u32 32) u96 96),Z288,Z288⟩,⟨Z964,(R Z5388 u124 124),Z964,Z964⟩,⟨(R (R Z1975 u110 110) u118 118),Z6755,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,⟨⟨Z459,Z4856,Z459,Z459⟩,⟨(R u71 Z1163 71),Z5541,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2162 u44 44) u46 46),(R (R Z7051 u52 52) u116 116),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z632,(R Z5086 u124 124),Z632,Z632⟩,⟨(R Z1390 u92 92),(R (R (R Z5652 u32 32) u96 96) u124 124),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2428,Z7515,Z2428,Z2428⟩,Z3606⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z849 65),(R Z5275 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1764 u100 100),(R Z5852 u124 124),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,⟨⟨(R u71 Z322 71),Z4532,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z997,Z5421,Z997,Z997⟩,⟨(R u71 Z2021 71),Z6830,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z2948 57)⟩,⟨⟨Z487,(R Z4919 u124 124),Z487,Z487⟩,⟨Z1215,Z5580,Z1215,Z1215⟩,⟨(R u108 Z2220 108),(R (R Z7143 u52 52) u116 116),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3384⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5125 u32 32) u96 96) u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1447,Z5733,Z1447,Z1447⟩,⟨Z2448,(R (R Z7610 u52 52) u116 116),Z2448,Z2448⟩,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4048,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z892,(R Z5301 u124 124),Z892,Z892⟩,⟨(R u36 Z1825 36),Z6083,(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2834⟩,⟨⟨(R u7 Z342 7),Z4763,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u117 Z1062 117),Z5459,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2071,Z6894,Z2071,Z2071⟩,(R u57 Z3022 57)⟩,⟨⟨Z535,(R (R Z4980 u32 32) u96 96),Z535,Z535⟩,⟨(R u121 Z1268 121),(R (R Z5611 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R u108 Z2291 108) u124 124),(R (R Z7290 u52 52) u116 116),(R (R u108 Z2291 108) u124 124),(R (R u108 Z2291 108) u124 124)⟩,Z3455⟩,⟨⟨(R u7 Z722 7),Z5175,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5761,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R (R Z2504 u110 110) u128 128),Z7713,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3759⟩⟩,⟨⟨⟨(R Z192 u100 100),Z4284,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z914,(R (R Z5344 u32 32) u96 96),Z914,Z914⟩,⟨(R u117 Z1914 117),(R (R Z6623 u52 52) u116 116),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2864 117)⟩,⟨⟨(R u1 Z392 1),Z4810,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u94 Z1113 94),Z5507,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u57 Z2102 57),(R (R Z6957 u52 52) u116 116),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z573,(R Z5040 u124 124),Z573,Z573⟩,⟨(R u94 Z1331 94),(R (R (R Z5630 u32 32) u96 96) u124 124),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7453,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3524⟩,⟨⟨Z762,Z5211,Z762,Z762⟩,⟨(R Z1601 u96 96),Z5795,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R Z2581 u52 52),Z7816,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3863,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z807 u96 96),(R (R (R Z5245 u32 32) u96 96) u124 124),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1743,(R Z5830 u124 124),Z1743,Z1743⟩,Z2657⟩,⟨⟨Z293,(R (R Z4444 u32 32) u96 96),Z293,Z293⟩,⟨Z969,(R Z5395 u124 124),Z969,Z969⟩,⟨(R u7 Z1992 7),Z6764,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2933 57)⟩,⟨⟨Z469,Z4891,Z469,Z469⟩,⟨(R u71 Z1171 71),(R Z5549 u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 Z2177 108),Z7061,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3325⟩,⟨⟨Z641,(R Z5100 u124 124),Z641,Z641⟩,⟨(R u28 Z1396 28),(R Z5715 u124 124),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2432,(R (R Z7537 u52 52) u116 116),Z2432,Z2432⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3885,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z856 65),(R Z5283 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1773 36),(R Z5860 u124 124),(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R (R u117 Z2771 117) u125 125)⟩,⟨⟨(R u71 Z327 71),Z4648,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1017 u92 92),(R (R Z5432 u32 32) u96 96),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u36 Z2035 36),(R (R Z6837 u52 52) u116 116),(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R u121 Z2961 121)⟩,⟨⟨Z491,Z4929,Z491,Z491⟩,⟨Z1227,(R (R Z5598 u32 32) u96 96),Z1227,Z1227⟩,⟨(R u108 Z2224 108),(R (R Z7170 u52 52) u116 116),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3390⟩,⟨⟨Z679,Z5145,Z679,Z679⟩,⟨(R Z1472 u30 30),(R Z5741 u124 124),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2452,Z7634,Z2452,Z2452⟩,Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4137 u32 32) u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z901,Z5311,Z901,Z901⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),Z6273,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,(R Z2851 u53 53)⟩,⟨⟨(R u71 Z362 71),Z4770,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1076,Z5468,Z1076,Z1076⟩,⟨(R Z2078 u100 100),Z6919,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u57 Z3032 57)⟩,⟨⟨Z543,(R (R Z4984 u32 32) u96 96),Z543,Z543⟩,⟨(R u121 Z1276 121),(R (R Z5616 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2295,Z7300,Z2295,Z2295⟩,Z3470⟩,⟨⟨(R u71 Z736 71),Z5182,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1564,Z5773,Z1564,Z1564⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7771,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3764⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4320 u32 32) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z926,(R (R Z5349 u32 32) u96 96),Z926,Z926⟩,⟨Z1934,Z6653,Z1934,Z1934⟩,Z2869⟩,⟨⟨(R u65 Z421 65),(R (R Z4828 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1125 u118 118),(R (R Z5512 u32 32) u96 96),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2119 121),(R (R Z6990 u52 52) u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3211⟩,⟨⟨(R u108 Z581 108),Z5050,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u28 Z1347 28),(R (R Z5635 u32 32) u96 96),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2403,Z7467,Z2403,Z2403⟩,Z3563⟩,⟨⟨Z773,Z5219,Z773,Z773⟩,⟨(R u1 Z1672 1),Z5802,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2586 u52 52),(R (R Z7830 u52 52) u116 116),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3873,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z811,Z5260,Z811,Z811⟩,⟨Z1756,(R Z5837 u124 124),Z1756,Z1756⟩,(R Z2661 u116 116)⟩,⟨⟨Z297,(R (R Z4452 u32 32) u96 96),Z297,Z297⟩,⟨Z973,Z5407,Z973,Z973⟩,⟨(R u7 Z1997 7),Z6793,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2940 57)⟩,⟨⟨Z477,(R Z4901 u124 124),Z477,Z477⟩,⟨Z1182,(R Z5564 u124 124),Z1182,Z1182⟩,⟨(R Z2210 u44 44),Z7074,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3351⟩,⟨⟨Z649,(R (R Z5116 u32 32) u96 96),Z649,Z649⟩,⟨(R u28 Z1403 28),Z5720,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2437,Z7558,Z2437,Z2437⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3986,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z873,(R Z5290 u124 124),Z873,Z873⟩,⟨Z1808,Z5867,Z1808,Z1808⟩,(R u62 Z2789 62)⟩,⟨⟨(R u71 Z331 71),Z4708,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1021 u92 92) u116 116),(R (R Z5436 u32 32) u96 96),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z2044,(R (R Z6854 u52 52) u116 116),Z2044,Z2044⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z514,Z4936,Z514,Z514⟩,⟨(R Z1232 u96 96),(R (R Z5602 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2232,(R (R Z7213 u52 52) u116 116),Z2232,Z2232⟩,Z3424⟩,⟨⟨(R u94 Z695 94),Z5159,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u94 Z1481 94),(R Z5750 u124 124),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z7658 u52 52) u116 116),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3733⟩⟩,⟨⟨⟨Z162,(R (R Z4202 u32 32) u96 96),Z162,Z162⟩,⟨Z905,(R Z5325 u124 124),Z905,Z905⟩,⟨(R Z1897 u53 53),(R (R Z6395 u52 52) u116 116),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u117 Z2855 117)⟩,⟨⟨(R u71 Z366 71),Z4778,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1088,(R Z5479 u124 124),Z1088,Z1088⟩,⟨(R Z2082 u100 100),Z6927,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R u121 Z3056 121)⟩,⟨⟨Z547,(R (R (R Z4989 u32 32) u96 96) u124 124),Z547,Z547⟩,⟨Z1282,(R (R Z5620 u32 32) u96 96),Z1282,Z1282⟩,⟨(R Z2320 u46 46),(R (R Z7351 u52 52) u116 116),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3498⟩,⟨⟨(R u71 Z745 71),(R (R Z5195 u32 32) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1578 u32 32),Z5780,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u121 Z2547 121),(R (R Z7780 u52 52) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4396,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z945,Z5365,Z945,Z945⟩,⟨(R Z1949 u46 46),Z6715,(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z2888⟩,⟨⟨(R u65 Z428 65),(R (R Z4832 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1139 7),(R (R Z5516 u32 32) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2126 121),(R (R Z7014 u52 52) u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u108 Z590 108),(R (R Z5060 u32 32) u96 96),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1379,(R (R Z5640 u32 32) u96 96),Z1379,Z1379⟩,⟨Z2407,(R (R Z7486 u52 52) u116 116),Z2407,Z2407⟩,Z3570⟩,⟨⟨(R Z781 u32 32),Z5229,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R u65 Z1695 65),Z5808,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2611 u118 118) u122 122),Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3840,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z791,(R (R Z5237 u32 32) u96 96),Z791,Z791⟩,⟨(R u65 Z1704 65),(R Z5816 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2634 u52 52)⟩,⟨⟨Z269,(R (R Z4428 u32 32) u96 96),Z269,Z269⟩,⟨Z954,(R Z5380 u124 124),Z954,Z954⟩,⟨(R (R Z1971 u110 110) u118 118),Z6743,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R (R Z2904 u52 52) u64 64)⟩,⟨⟨Z452,Z4849,Z452,Z452⟩,⟨(R u7 Z1149 7),Z5536,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2157 u44 44) u46 46),Z7044,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3257⟩,⟨⟨Z620,(R Z5071 u124 124),Z620,Z620⟩,⟨Z1387,(R (R Z5646 u32 32) u96 96),Z1387,Z1387⟩,⟨Z2417,(R (R Z7510 u52 52) u116 116),Z2417,Z2417⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3878,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z843 65),Z5269,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1761 u100 100),Z5846,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u117 Z2757 117)⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4464 u32 32) u96 96) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z982,(R Z5417 u124 124),Z982,Z982⟩,⟨(R u71 Z2016 71),(R (R Z6804 u52 52) u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z2945 57)⟩,⟨⟨Z484,Z4914,Z484,Z484⟩,⟨Z1205,(R Z5575 u124 124),Z1205,Z1205⟩,⟨(R u108 Z2216 108),(R (R Z7093 u52 52) u116 116),(R u108 Z2216 108),(R u108 Z2216 108)⟩,Z3375⟩,⟨⟨Z654,(R (R Z5121 u32 32) u96 96),Z654,Z654⟩,⟨(R u28 Z1414 28),(R Z5730 u124 124),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2443,Z7597,Z2443,Z2443⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4000 u32 32) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z884,(R Z5296 u124 124),Z884,Z884⟩,⟨Z1817,Z6047,Z1817,Z1817⟩,Z2831⟩,⟨⟨(R u7 Z336 7),Z4753,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u117 Z1053 117),(R (R Z5442 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2059,(R (R Z6881 u52 52) u116 116),Z2059,Z2059⟩,(R u57 Z3019 57)⟩,⟨⟨Z525,(R (R Z4966 u32 32) u96 96),Z525,Z525⟩,⟨(R u57 Z1242 57),(R (R Z5608 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2281 108),(R (R Z7270 u52 52) u116 116),(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3451⟩,⟨⟨(R u7 Z714 7),Z5169,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5756,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R u108 Z2487 108),(R (R Z7703 u52 52) u116 116),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3754⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4262 u32 32) u96 96),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z911,(R (R Z5341 u32 32) u96 96),Z911,Z911⟩,⟨(R u117 Z1905 117),(R (R Z6595 u52 52) u116 116),(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z2860⟩,⟨⟨Z386,(R (R Z4800 u32 32) u96 96),Z386,Z386⟩,⟨(R u94 Z1107 94),Z5498,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u57 Z2093 57),Z6939,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R Z3069 u124 124)⟩,⟨⟨(R u28 Z558 28),(R Z5019 u124 124),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1313 u30 30),(R (R Z5626 u32 32) u96 96),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z7409 u52 52) u116 116),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3519⟩,⟨⟨Z754,(R Z5206 u124 124),Z754,Z754⟩,⟨Z1597,Z5790,Z1597,Z1597⟩,⟨Z2567,(R (R Z7810 u52 52) u116 116),Z2567,Z2567⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z802,(R (R Z5241 u32 32) u96 96),Z802,Z802⟩,⟨(R u36 Z1724 36),Z5822,(R u36 Z1724 36),(R u36 Z1724 36)⟩,Z2651⟩,⟨⟨Z289,(R (R Z4436 u32 32) u96 96),Z289,Z289⟩,⟨Z966,Z5391,Z966,Z966⟩,⟨(R (R Z1976 u110 110) u118 118),Z6759,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R (R Z2927 u116 116) u118 118)⟩,⟨⟨Z462,(R Z4857 u124 124),Z462,Z462⟩,⟨(R u71 Z1165 71),Z5543,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 Z2164 108),Z7055,(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z635,Z5088,Z635,Z635⟩,⟨(R Z1391 u92 92),Z5709,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2429,(R (R Z7520 u52 52) u116 116),Z2429,Z2429⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3882,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z851 65),Z5279,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,Z5854,Z1765,Z1765⟩,(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,⟨⟨(R u71 Z324 71),(R Z4584 u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z999,Z5423,Z999,Z999⟩,⟨(R u71 Z2022 71),Z6831,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2955 121)⟩,⟨⟨Z488,Z4922,Z488,Z488⟩,⟨Z1220,(R Z5584 u124 124),Z1220,Z1220⟩,⟨(R u108 Z2221 108),(R (R Z7150 u52 52) u116 116),(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3385⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5126 u32 32) u96 96),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1461,(R Z5736 u124 124),Z1461,Z1461⟩,⟨Z2449,Z7615,Z2449,Z2449⟩,Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4072 u32 32) u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z894,Z5302,Z894,Z894⟩,⟨(R u36 Z1831 36),(R (R Z6093 u52 52) u116 116),(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2842⟩,⟨⟨(R u7 Z343 7),(R Z4766 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u117 Z1064 117),Z5461,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2072,(R (R Z6899 u52 52) u116 116),Z2072,Z2072⟩,(R u57 Z3029 57)⟩,⟨⟨Z538,(R (R Z4981 u32 32) u96 96),Z538,Z538⟩,⟨(R u121 Z1270 121),(R (R Z5612 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R u108 (R Z2292 u100 100) 108) u124 124),Z7294,(R (R u108 (R Z2292 u100 100) 108) u124 124),(R (R u108 (R Z2292 u100 100) 108) u124 124)⟩,Z3456⟩,⟨⟨(R u7 Z723 7),(R Z5176 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z5766 u124 124),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2507,Z7726,Z2507,Z2507⟩,Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4317 u32 32) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z915,(R (R Z5345 u32 32) u96 96),Z915,Z915⟩,⟨Z1919,Z6633,Z1919,Z1919⟩,(R u117 Z2865 117)⟩,⟨⟨(R u1 Z398 1),Z4812,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1114,(R Z5508 u124 124),Z1114,Z1114⟩,⟨(R u121 Z2112 121),(R (R Z6980 u52 52) u116 116),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z574,Z5044,Z574,Z574⟩,⟨(R (R Z1338 u92 92) u122 122),(R (R Z5631 u32 32) u96 96),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R Z2347 u125 125),Z7456,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3531⟩,⟨⟨Z765,Z5212,Z765,Z765⟩,⟨(R Z1602 u96 96),Z5796,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R Z2582 u52 52),(R (R Z7817 u52 52) u116 116),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3864,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z808 u96 96),(R (R Z5246 u32 32) u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1744,Z5831,Z1744,Z1744⟩,Z2658⟩,⟨⟨Z294,(R (R Z4446 u32 32) u96 96),Z294,Z294⟩,⟨Z970,(R Z5401 u124 124),Z970,Z970⟩,⟨(R u7 Z1993 7),Z6784,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2936 57)⟩,⟨⟨Z470,(R Z4892 u124 124),Z470,Z470⟩,⟨(R u71 Z1172 71),Z5550,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z7066 u52 52) u116 116),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3335⟩,⟨⟨Z644,(R (R Z5102 u32 32) u96 96),Z644,Z644⟩,⟨(R u28 Z1397 28),Z5716,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2433,(R (R Z7544 u52 52) u116 116),Z2433,Z2433⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3976,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z859,Z5284,Z859,Z859⟩,⟨Z1802,Z5861,Z1802,Z1802⟩,(R u62 Z2783 62)⟩,⟨⟨(R u71 Z328 71),Z4672,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1018 u92 92) u116 116),(R (R Z5433 u32 32) u96 96),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u36 Z2036 36),Z6848,(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R u121 Z2962 121)⟩,⟨⟨Z492,Z4931,Z492,Z492⟩,⟨(R Z1229 u96 96),(R (R Z5599 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u108 Z2225 108),Z7193,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3413⟩,⟨⟨(R u94 Z684 94),(R Z5146 u124 124),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u94 Z1475 94),Z5742,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2453,Z7640,Z2453,Z2453⟩,Z3718⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4138 u32 32) u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z902,(R Z5312 u124 124),Z902,Z902⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),Z6315,(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,(R u117 Z2852 117)⟩,⟨⟨(R u71 Z363 71),(R (R Z4771 u32 32) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1077,(R Z5471 u124 124),Z1077,Z1077⟩,⟨(R Z2079 u100 100),Z6923,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R u57 Z3033 57)⟩,⟨⟨Z544,(R (R Z4985 u32 32) u96 96),Z544,Z544⟩,⟨(R u121 Z1277 121),(R (R Z5617 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2316 u46 46),(R (R Z7318 u52 52) u116 116),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3471⟩,⟨⟨(R u71 Z739 71),(R Z5185 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1566,Z5776,Z1566,Z1566⟩,⟨(R u121 Z2541 121),(R (R Z7774 u52 52) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3775⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4370 u32 32) u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z938,(R (R (R Z5350 u32 32) u96 96) u124 124),Z938,Z938⟩,⟨Z1937,Z6677,Z1937,Z1937⟩,Z2876⟩,⟨⟨(R u65 Z422 65),(R (R Z4829 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1132 7),(R (R Z5513 u32 32) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2121 121),Z7001,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3231⟩,⟨⟨Z583,(R Z5054 u124 124),Z583,Z583⟩,⟨(R u28 Z1349 28),(R (R (R Z5636 u32 32) u96 96) u124 124),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2404,(R (R Z7472 u52 52) u116 116),Z2404,Z2404⟩,Z3564⟩,⟨⟨Z776,(R Z5220 u124 124),Z776,Z776⟩,⟨(R u65 Z1689 65),Z5804,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2596,(R (R Z7846 u52 52) u116 116),Z2596,Z2596⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3874,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z814 1),Z5262,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1757,Z5840,Z1757,Z1757⟩,(R Z2662 u116 116)⟩,⟨⟨Z298,(R (R Z4458 u32 32) u96 96),Z298,Z298⟩,⟨(R u28 Z975 28),Z5409,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u71 Z2007 71),Z6795,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z2941 57)⟩,⟨⟨Z479,(R Z4903 u124 124),Z479,Z479⟩,⟨Z1186,Z5565,Z1186,Z1186⟩,⟨(R Z2212 u44 44),Z7075,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3353⟩,⟨⟨Z650,(R (R Z5117 u32 32) u96 96),Z650,Z650⟩,⟨(R u28 Z1404 28),Z5722,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2438,(R (R Z7559 u52 52) u116 116),Z2438,Z2438⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3992,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z875,Z5291,Z875,Z875⟩,⟨(R Z1813 u100 100),(R Z5868 u124 124),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u62 Z2790 62)⟩,⟨⟨(R u71 Z332 71),Z4733,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1022 u92 92) u116 116),(R (R Z5437 u32 32) u96 96),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u36 Z2047 36),(R (R Z6861 u52 52) u116 116),(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z515,(R (R Z4939 u32 32) u96 96),Z515,Z515⟩,⟨(R Z1233 u96 96),(R (R Z5603 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2241,(R (R Z7225 u52 52) u116 116),Z2241,Z2241⟩,Z3425⟩,⟨⟨(R Z700 u110 110),Z5160,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1485,Z5751,Z1485,Z1485⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z7665 u52 52) u116 116),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3735⟩⟩,⟨⟨⟨Z179,(R (R Z4204 u32 32) u96 96),Z179,Z179⟩,⟨Z906,(R (R Z5327 u32 32) u96 96),Z906,Z906⟩,⟨Z1899,Z6405,Z1899,Z1899⟩,Z2856⟩,⟨⟨(R u71 Z367 71),Z4781,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1101 u30 30),Z5480,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2083,(R (R Z6930 u52 52) u116 116),Z2083,Z2083⟩,(R u121 Z3057 121)⟩,⟨⟨(R u28 Z549 28),(R (R Z4990 u32 32) u96 96),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1288,(R (R Z5622 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2321,Z7362,Z2321,Z2321⟩,Z3500⟩,⟨⟨(R u71 Z746 71),Z5197,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1591,(R Z5781 u124 124),Z1591,Z1591⟩,⟨(R u121 Z2548 121),(R (R Z7789 u52 52) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3782⟩⟩,⟨⟨⟨Z247,(R Z4416 u124 124),Z247,Z247⟩,⟨Z947,Z5370,Z947,Z947⟩,⟨(R Z1950 u46 46),Z6716,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R (R Z2899 u52 52) u64 64)⟩,⟨⟨(R u65 Z430 65),(R (R Z4833 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1141 7),(R (R (R Z5519 u32 32) u96 96) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2128 121),(R (R Z7020 u52 52) u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z593 u92 92),Z5062,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1381,(R (R (R Z5641 u32 32) u96 96) u124 124),Z1381,Z1381⟩,⟨Z2408,(R (R Z7488 u52 52) u116 116),Z2408,Z2408⟩,Z3581⟩,⟨⟨(R Z783 u32 32),Z5232,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u65 Z1698 65),(R Z5809 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3854,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z795,(R (R Z5238 u32 32) u96 96),Z795,Z795⟩,⟨Z1706,Z5817,Z1706,Z1706⟩,(R Z2635 u52 52)⟩,⟨⟨Z270,(R (R Z4430 u32 32) u96 96),Z270,Z270⟩,⟨Z958,Z5381,Z958,Z958⟩,⟨(R Z1973 u118 118),(R (R Z6746 u52 52) u116 116),(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z2914⟩,⟨⟨Z453,Z4852,Z453,Z453⟩,⟨(R u71 Z1158 71),Z5539,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2159 u44 44) u46 46),Z7046,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z626,(R (R Z5075 u32 32) u96 96),Z626,Z626⟩,⟨(R Z1388 u92 92),(R (R (R Z5650 u32 32) u96 96) u124 124),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2420,Z7513,Z2420,Z2420⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3879,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z845 65),Z5271,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1762 u100 100),(R Z5850 u124 124),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u117 Z2758 117)⟩,⟨⟨(R u71 Z320 71),(R (R Z4466 u32 32) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u28 Z984 28),(R (R Z5418 u32 32) u96 96),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u71 Z2018 71),(R (R Z6816 u52 52) u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z2946 57)⟩,⟨⟨Z485,Z4915,Z485,Z485⟩,⟨Z1209,Z5576,Z1209,Z1209⟩,⟨(R u108 Z2217 108),(R (R Z7126 u52 52) u116 116),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3378⟩,⟨⟨Z657,(R (R Z5122 u32 32) u96 96),Z657,Z657⟩,⟨(R (R u28 Z1415 28) u32 32),Z5731,(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨Z2444,(R (R Z7603 u52 52) u116 116),Z2444,Z2444⟩,Z3707⟩⟩,⟨⟨⟨Z87,Z4020,Z87,Z87⟩,⟨Z887,Z5297,Z887,Z887⟩,⟨(R u36 Z1819 36),Z6067,(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z2832⟩,⟨⟨(R u7 Z337 7),Z4754,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u117 Z1056 117),Z5454,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2064,Z6888,Z2064,Z2064⟩,(R u57 Z3020 57)⟩,⟨⟨Z529,(R Z4977 u124 124),Z529,Z529⟩,⟨(R u57 Z1248 57),(R (R Z5609 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u124 124),(R (R Z7276 u52 52) u116 116),(R (R u108 (R Z2289 u100 100) 108) u124 124),(R (R u108 (R Z2289 u100 100) 108) u124 124)⟩,Z3452⟩,⟨⟨(R u7 Z716 7),(R Z5170 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5759 u124 124),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2489,Z7705,Z2489,Z2489⟩,Z3756⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4263 u32 32) u96 96),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z912,(R (R Z5342 u32 32) u96 96),Z912,Z912⟩,⟨(R u117 Z1909 117),Z6603,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2862 117)⟩,⟨⟨Z387,Z4807,Z387,Z387⟩,⟨Z1108,(R Z5501 u124 124),Z1108,Z1108⟩,⟨(R u57 Z2095 57),(R (R Z6944 u52 52) u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R (R Z3092 u44 44) u52 52) u64 64)⟩,⟨⟨(R u28 Z560 28),Z5021,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u94 Z1319 94),(R (R Z5627 u32 32) u96 96),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7436,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3521⟩,⟨⟨Z758,Z5207,Z758,Z758⟩,⟨Z1598,Z5793,Z1598,Z1598⟩,⟨Z2570,Z7811,Z2570,Z2570⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z805 u96 96),(R (R Z5242 u32 32) u96 96),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u36 Z1726 36),Z5825,(R u36 Z1726 36),(R u36 Z1726 36)⟩,Z2652⟩,⟨⟨Z291,(R (R Z4440 u32 32) u96 96),Z291,Z291⟩,⟨Z967,Z5392,Z967,Z967⟩,⟨(R u7 Z1986 7),Z6761,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨Z464,(R Z4866 u124 124),Z464,Z464⟩,⟨(R u71 Z1167 71),Z5545,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2166 108),Z7059,(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R Z3263 u125 125)⟩,⟨⟨Z637,(R (R Z5089 u32 32) u96 96),Z637,Z637⟩,⟨(R Z1392 u92 92),Z5711,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2430,Z7531,Z2430,Z2430⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3883,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z853 65),Z5280,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1767 36),(R Z5855 u124 124),(R u36 Z1767 36),(R u36 Z1767 36)⟩,(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,⟨⟨(R u71 Z325 71),Z4624,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1002,Z5425,Z1002,Z1002⟩,⟨(R u71 Z2023 71),Z6832,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2956 121)⟩,⟨⟨Z489,(R (R Z4924 u32 32) u96 96),Z489,Z489⟩,⟨Z1221,Z5585,Z1221,Z1221⟩,⟨(R u108 Z2222 108),Z7155,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3386⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5138,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1469 u30 30),Z5738,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2450,(R (R Z7616 u52 52) u116 116),Z2450,Z2450⟩,Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4088,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z897,(R Z5305 u124 124),Z897,Z897⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R Z6163 u52 52) u116 116),(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,Z2843⟩,⟨⟨(R u7 Z344 7),Z4767,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u117 Z1067 117),(R Z5462 u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2076,Z6901,Z2076,Z2076⟩,(R u57 Z3030 57)⟩,⟨⟨Z540,(R (R Z4982 u32 32) u96 96),Z540,Z540⟩,⟨(R u121 Z1271 121),(R (R Z5614 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u124 124),Z7298,(R (R u108 (R Z2293 u100 100) 108) u124 124),(R (R u108 (R Z2293 u100 100) 108) u124 124)⟩,Z3458⟩,⟨⟨(R u7 Z725 7),Z5180,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R u94 Z1547 94) u96 96),Z5767,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨(R u57 Z2509 57),(R (R Z7730 u52 52) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4318 u32 32) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z916,(R (R Z5346 u32 32) u96 96),Z916,Z916⟩,⟨Z1924,Z6635,Z1924,Z1924⟩,(R u117 Z2866 117)⟩,⟨⟨(R u65 Z415 65),(R (R Z4813 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u94 Z1116 94),(R (R Z5510 u32 32) u96 96),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u121 Z2115 121),Z6983,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u62 Z3181 62)⟩,⟨⟨(R u108 Z576 108),(R Z5045 u124 124),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1341,(R (R Z5632 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2401,(R (R Z7459 u52 52) u116 116),Z2401,Z2401⟩,Z3545⟩,⟨⟨Z769,Z5214,Z769,Z769⟩,⟨(R Z1603 u96 96),Z5799,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R Z2584 u52 52),(R (R Z7825 u52 52) u116 116),(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3866,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z809 u96 96),Z5258,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1746,(R Z5835 u124 124),Z1746,Z1746⟩,Z2659⟩,⟨⟨Z295,(R (R Z4448 u32 32) u96 96),Z295,Z295⟩,⟨Z971,Z5405,Z971,Z971⟩,⟨(R u7 Z1995 7),Z6790,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2938 57)⟩,⟨⟨Z473,(R Z4896 u124 124),Z473,Z473⟩,⟨(R u71 Z1174 71),(R Z5557 u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2189,Z7069,Z2189,Z2189⟩,Z3337⟩,⟨⟨Z646,(R Z5113 u124 124),Z646,Z646⟩,⟨(R u28 Z1398 28),Z5717,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2434,Z7549,Z2434,Z2434⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3980,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z864,Z5286,Z864,Z864⟩,⟨Z1803,(R Z5862 u124 124),Z1803,Z1803⟩,(R u62 Z2786 62)⟩,⟨⟨(R u71 Z329 71),Z4684,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1019 u116 116),(R (R Z5434 u32 32) u96 96),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R u36 Z2041 36),Z6849,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u121 Z2963 121)⟩,⟨⟨Z493,Z4934,Z493,Z493⟩,⟨(R Z1230 u96 96),(R (R Z5600 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2228,Z7199,Z2228,Z2228⟩,Z3415⟩,⟨⟨(R u94 Z686 94),Z5151,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u94 Z1476 94),Z5744,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2454,(R (R Z7641 u52 52) u116 116),Z2454,Z2454⟩,Z3719⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4139 u32 32) u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z903,(R (R Z5314 u32 32) u96 96),Z903,Z903⟩,⟨Z1871,Z6329,Z1871,Z1871⟩,(R u117 Z2853 117)⟩,⟨⟨(R u71 Z364 71),Z4776,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1079,Z5472,Z1079,Z1079⟩,⟨Z2080,Z6924,Z2080,Z2080⟩,(R u57 Z3034 57)⟩,⟨⟨Z545,(R (R Z4986 u32 32) u96 96),Z545,Z545⟩,⟨(R u121 Z1279 121),(R (R Z5618 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2318 u46 46),Z7321,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3472⟩,⟨⟨(R u71 Z740 71),(R Z5190 u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1568,(R Z5777 u124 124),Z1568,Z1568⟩,⟨(R u121 Z2542 121),Z7777,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4372 u32 32) u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z940,(R (R Z5351 u32 32) u96 96),Z940,Z940⟩,⟨(R Z1945 u46 46),(R (R Z6683 u52 52) u116 116),(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z2878⟩,⟨⟨(R u65 Z424 65),(R (R Z4830 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1135 7),(R (R Z5514 u32 32) u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2123 121),Z7004,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u108 Z585 108),Z5055,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1358,(R (R Z5637 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2405,(R (R Z7477 u52 52) u116 116),Z2405,Z2405⟩,Z3566⟩,⟨⟨(R Z779 u32 32),(R (R Z5222 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u65 Z1692 65),(R Z5805 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R Z7852 u52 52) u116 116),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z817 1),Z5265,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1758,(R Z5841 u124 124),Z1758,Z1758⟩,(R Z2663 u116 116)⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4461 u32 32) u96 96) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z976,(R Z5410 u124 124),Z976,Z976⟩,⟨(R u71 Z2010 71),Z6798,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z2942 57)⟩,⟨⟨Z480,(R (R Z4908 u32 32) u96 96),Z480,Z480⟩,⟨Z1195,(R Z5570 u124 124),Z1195,Z1195⟩,⟨(R Z2213 u44 44),(R (R Z7080 u52 52) u116 116),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3357⟩,⟨⟨Z651,(R (R Z5118 u32 32) u96 96),Z651,Z651⟩,⟨(R u28 Z1408 28),(R Z5723 u124 124),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2439,Z7560,Z2439,Z2439⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3996,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z877,Z5292,Z877,Z877⟩,⟨(R Z1814 u100 100),(R Z5872 u124 124),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u62 Z2792 62)⟩,⟨⟨(R u71 Z333 71),Z4734,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1023,(R (R Z5438 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u36 Z2048 36),Z6866,(R u36 Z2048 36),(R u36 Z2048 36)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z520,(R Z4950 u124 124),Z520,Z520⟩,⟨(R Z1234 u96 96),(R (R Z5605 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u108 Z2269 108),(R (R Z7246 u52 52) u116 116),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3427⟩,⟨⟨Z705,Z5162,Z705,Z705⟩,⟨Z1487,(R Z5752 u124 124),Z1487,Z1487⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z7685 u52 52) u116 116),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3737⟩⟩,⟨⟨⟨Z181,Z4232,Z181,Z181⟩,⟨Z908,Z5332,Z908,Z908⟩,⟨(R u117 Z1900 117),(R (R Z6525 u52 52) u116 116),(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z2857⟩,⟨⟨(R u71 Z368 71),Z4783,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1102 u30 30),(R Z5486 u124 124),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u57 Z2086 57),Z6933,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3058 121)⟩,⟨⟨Z551,Z5006,Z551,Z551⟩,⟨(R u28 Z1290 28),(R (R (R Z5623 u32 32) u96 96) u124 124),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2332,(R (R Z7375 u52 52) u116 116),Z2332,Z2332⟩,Z3501⟩,⟨⟨(R u71 Z748 71),Z5199,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1592,Z5782,Z1592,Z1592⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7794 u52 52) u116 116),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3783⟩⟩,⟨⟨⟨Z262,Z4420,Z262,Z262⟩,⟨Z948,(R Z5371 u124 124),Z948,Z948⟩,⟨Z1951,Z6731,Z1951,Z1951⟩,(R (R Z2900 u52 52) u64 64)⟩,⟨⟨(R u65 Z431 65),(R (R Z4835 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1143 7),(R (R Z5520 u32 32) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2131,(R (R Z7029 u52 52) u116 116),Z2131,Z2131⟩,Z3254⟩,⟨⟨Z599,Z5067,Z599,Z599⟩,⟨Z1384,(R (R Z5642 u32 32) u96 96),Z1384,Z1384⟩,⟨Z2409,Z7494,Z2409,Z2409⟩,Z3583⟩,⟨⟨(R Z784 u32 32),(R Z5233 u124 124),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u65 Z1700 65),Z5810,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2613,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3858,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z797,(R (R Z5239 u32 32) u96 96),Z797,Z797⟩,⟨Z1712,Z5820,Z1712,Z1712⟩,(R Z2637 u52 52)⟩,⟨⟨Z286,(R (R Z4432 u32 32) u96 96),Z286,Z286⟩,⟨Z961,Z5382,Z961,Z961⟩,⟨(R (R Z1974 u110 110) u118 118),Z6749,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R (R (R Z2925 u116 116) u118 118) u128 128)⟩,⟨⟨Z456,Z4853,Z456,Z456⟩,⟨(R u71 Z1161 71),(R Z5540 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2161 u46 46),Z7048,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z629,Z5080,Z629,Z629⟩,⟨(R Z1389 u92 92),(R (R Z5651 u32 32) u96 96),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2423,Z7514,Z2423,Z2423⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3880,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z847 65),Z5274,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1763,Z5851,Z1763,Z1763⟩,(R u117 Z2761 117)⟩,⟨⟨(R u71 Z321 71),(R (R Z4468 u32 32) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u28 Z987 28),Z5420,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u71 Z2019 71),(R (R Z6827 u52 52) u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z2947 57)⟩,⟨⟨Z486,Z4918,Z486,Z486⟩,⟨Z1212,(R Z5579 u124 124),Z1212,Z1212⟩,⟨(R u108 Z2219 108),Z7140,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3382⟩,⟨⟨Z663,(R (R Z5124 u32 32) u96 96),Z663,Z663⟩,⟨(R (R u28 Z1419 28) u32 32),Z5732,(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨Z2446,Z7605,Z2446,Z2446⟩,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4024,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z891,Z5300,Z891,Z891⟩,⟨(R u36 Z1822 36),Z6073,(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2833⟩,⟨⟨(R u7 Z339 7),(R (R Z4755 u32 32) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u117 Z1058 117),Z5458,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2070,Z6892,Z2070,Z2070⟩,(R u57 Z3021 57)⟩,⟨⟨Z531,Z4978,Z531,Z531⟩,⟨(R u121 Z1265 121),(R (R Z5610 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 (R Z2290 u100 100) 108),(R (R Z7285 u52 52) u116 116),(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,Z3454⟩,⟨⟨(R u7 Z719 7),Z5172,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5760,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R u108 Z2498 108),Z7707,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3758⟩⟩,⟨⟨⟨(R Z191 u100 100),(R (R Z4264 u32 32) u96 96),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z913,(R (R Z5343 u32 32) u96 96),Z913,Z913⟩,⟨(R u117 Z1911 117),Z6611,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u117 Z2863 117)⟩,⟨⟨(R u1 Z389 1),Z4808,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u94 Z1110 94),Z5502,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u57 Z2100 57),Z6952,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u28 Z563 28),(R Z5027 u124 124),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u94 Z1320 94),(R (R Z5629 u32 32) u96 96),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z7442 u52 52) u116 116),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3522⟩,⟨⟨Z759,(R (R Z5209 u32 32) u96 96),Z759,Z759⟩,⟨(R Z1600 u96 96),(R Z5794 u124 124),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2579,(R (R Z7815 u52 52) u116 116),Z2579,Z2579⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3862,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z806,(R (R Z5244 u32 32) u96 96),Z806,Z806⟩,⟨Z1729,(R Z5826 u124 124),Z1729,Z1729⟩,Z2655⟩,⟨⟨Z292,(R (R Z4442 u32 32) u96 96),Z292,Z292⟩,⟨Z968,Z5394,Z968,Z968⟩,⟨(R u7 Z1987 7),(R (R Z6762 u52 52) u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,⟨⟨Z467,Z4886,Z467,Z467⟩,⟨(R u71 Z1169 71),Z5546,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2171,Z7060,Z2171,Z2171⟩,Z3319⟩,⟨⟨Z638,Z5097,Z638,Z638⟩,⟨Z1393,Z5712,Z1393,Z1393⟩,⟨Z2431,Z7534,Z2431,Z2431⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3884,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z854 65),Z5282,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1771 36),Z5856,(R u36 Z1771 36),(R u36 Z1771 36)⟩,(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,⟨⟨(R u71 Z326 71),(R Z4644 u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1008,(R Z5429 u124 124),Z1008,Z1008⟩,⟨Z2030,Z6834,Z2030,Z2030⟩,(R u121 Z2957 121)⟩,⟨⟨Z490,Z4928,Z490,Z490⟩,⟨Z1224,(R Z5586 u124 124),Z1224,Z1224⟩,⟨(R u108 Z2223 108),(R (R Z7156 u52 52) u116 116),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3388⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5142,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1470 u30 30),Z5740,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2451,(R (R Z7630 u52 52) u116 116),Z2451,Z2451⟩,Z3715⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4124,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z899,(R Z5310 u124 124),Z899,Z899⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),Z6213,(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩,(R Z2848 u53 53)⟩,⟨⟨(R u71 Z361 71),Z4769,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1070,Z5463,Z1070,Z1070⟩,⟨(R Z2077 u100 100),(R (R Z6915 u52 52) u116 116),(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u57 Z3031 57)⟩,⟨⟨Z541,(R (R Z4983 u32 32) u96 96),Z541,Z541⟩,⟨(R u121 Z1274 121),(R (R (R Z5615 u32 32) u96 96) u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R u108 (R Z2294 u100 100) 108) u124 124),Z7299,(R (R u108 (R Z2294 u100 100) 108) u124 124),(R (R u108 (R Z2294 u100 100) 108) u124 124)⟩,Z3469⟩,⟨⟨(R u71 Z733 71),(R Z5181 u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1553,(R Z5772 u124 124),Z1553,Z1553⟩,⟨(R u121 Z2535 121),Z7769,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4319 u32 32) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z917,(R (R Z5347 u32 32) u96 96),Z917,Z917⟩,⟨Z1928,(R (R Z6647 u52 52) u116 116),Z1928,Z1928⟩,Z2868⟩,⟨⟨(R u65 Z418 65),(R (R Z4827 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u94 Z1119 94),(R (R Z5511 u32 32) u96 96),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u121 Z2117 121),Z6987,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,⟨⟨(R u108 Z579 108),(R Z5049 u124 124),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u28 Z1346 28),(R (R Z5633 u32 32) u96 96),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2402,(R (R Z7466 u52 52) u116 116),Z2402,Z2402⟩,Z3548⟩,⟨⟨Z771,Z5215,Z771,Z771⟩,⟨(R Z1604 u96 96),(R Z5800 u124 124),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2585,Z7826,Z2585,Z2585⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3868,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z810 u96 96),Z5259,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1755,Z5836,Z1755,Z1755⟩,(R Z2660 u116 116)⟩,⟨⟨Z296,(R (R Z4450 u32 32) u96 96),Z296,Z296⟩,⟨(R u28 Z972 28),(R Z5406 u124 124),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u7 Z1996 7),(R (R Z6791 u52 52) u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2939 57)⟩,⟨⟨Z476,Z4897,Z476,Z476⟩,⟨(R u71 Z1175 71),Z5560,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2207,Z7073,Z2207,Z2207⟩,Z3341⟩,⟨⟨Z647,Z5114,Z647,Z647⟩,⟨(R u28 Z1402 28),Z5718,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2435,(R (R Z7550 u52 52) u116 116),Z2435,Z2435⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3984,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z866,Z5289,Z866,Z866⟩,⟨Z1805,(R Z5866 u124 124),Z1805,Z1805⟩,(R u62 Z2787 62)⟩,⟨⟨(R u71 Z330 71),(R Z4688 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1020 u92 92) u116 116),(R (R Z5435 u32 32) u96 96),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u36 Z2042 36),Z6851,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z503,(R Z4935 u124 124),Z503,Z503⟩,⟨Z1231,(R (R Z5601 u32 32) u96 96),Z1231,Z1231⟩,⟨Z2230,(R (R Z7200 u52 52) u116 116),Z2230,Z2230⟩,Z3422⟩,⟨⟨(R u94 Z692 94),(R Z5155 u124 124),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u94 Z1478 94),(R Z5745 u124 124),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2463,Z7652,Z2463,Z2463⟩,Z3722⟩⟩,⟨⟨⟨Z141,(R (R Z4140 u32 32) u96 96),Z141,Z141⟩,⟨Z904,Z5318,Z904,Z904⟩,⟨(R Z1894 u53 53),(R (R Z6341 u52 52) u116 116),(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u117 Z2854 117)⟩,⟨⟨(R u71 Z365 71),Z4777,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1082,Z5476,Z1082,Z1082⟩,⟨(R Z2081 u100 100),Z6925,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u121 Z3055 121)⟩,⟨⟨Z546,(R (R Z4988 u32 32) u96 96),Z546,Z546⟩,⟨(R u121 Z1280 121),(R (R Z5619 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2319 u46 46),Z7350,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3491⟩,⟨⟨(R u71 Z742 71),(R Z5192 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1569,Z5778,Z1569,Z1569⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7779,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4392,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z944,Z5364,Z944,Z944⟩,⟨(R Z1948 u46 46),Z6713,(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z2881⟩,⟨⟨(R u65 Z427 65),(R (R Z4831 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1137 7),(R (R Z5515 u32 32) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2125 121),(R (R Z7007 u52 52) u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u108 Z587 108),(R Z5056 u124 124),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1378,(R (R Z5638 u32 32) u96 96),Z1378,Z1378⟩,⟨Z2406,(R (R Z7481 u52 52) u116 116),Z2406,Z2406⟩,Z3569⟩,⟨⟨Z780,Z5227,Z780,Z780⟩,⟨(R u65 Z1694 65),Z5806,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3876,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z823 1),(R Z5266 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1759 u100 100),Z5842,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R Z2664 u116 116)⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4462 u32 32) u96 96) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u28 Z978 28),(R Z5415 u124 124),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u71 Z2012 71),Z6799,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z2943 57)⟩,⟨⟨Z481,Z4912,Z481,Z481⟩,⟨Z1198,Z5571,Z1198,Z1198⟩,⟨(R Z2214 u44 44),Z7088,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3372⟩,⟨⟨Z652,(R (R Z5119 u32 32) u96 96),Z652,Z652⟩,⟨(R u28 Z1409 28),Z5726,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2440,(R (R Z7564 u52 52) u116 116),Z2440,Z2440⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3997 u32 32) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z879,Z5293,Z879,Z879⟩,⟨(R Z1815 u100 100),Z6041,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2825⟩,⟨⟨Z334,(R (R Z4738 u32 32) u96 96),Z334,Z334⟩,⟨(R Z1046 u53 53),(R (R Z5440 u32 32) u96 96),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u36 Z2049 36),(R (R Z6867 u52 52) u116 116),(R u36 Z2049 36),(R u36 Z2049 36)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z522,(R (R Z4953 u32 32) u96 96),Z522,Z522⟩,⟨Z1235,(R (R (R Z5606 u32 32) u96 96) u124 124),Z1235,Z1235⟩,⟨(R u108 Z2272 108),Z7257,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3428⟩,⟨⟨(R u7 Z710 7),(R Z5163 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1499 u125 125),Z5753,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7700,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3739⟩⟩,⟨⟨⟨Z184,Z4244,Z184,Z184⟩,⟨Z909,Z5334,Z909,Z909⟩,⟨Z1902,(R (R Z6527 u52 52) u116 116),Z1902,Z1902⟩,Z2858⟩,⟨⟨(R u71 Z369 71),(R (R Z4786 u32 32) u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1103,Z5494,Z1103,Z1103⟩,⟨(R u57 Z2089 57),Z6937,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u28 Z552 28),(R Z5010 u124 124),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 Z1291 28),(R (R Z5624 u32 32) u96 96),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2336,(R (R Z7381 u52 52) u116 116),Z2336,Z2336⟩,Z3503⟩,⟨⟨(R u71 Z749 71),Z5200,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1594,(R Z5786 u124 124),Z1594,Z1594⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7801 u52 52) u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3784⟩⟩,⟨⟨⟨Z267,(R (R Z4425 u32 32) u96 96),Z267,Z267⟩,⟨Z950,Z5373,Z950,Z950⟩,⟨Z1957,Z6732,Z1957,Z1957⟩,(R Z2902 u64 64)⟩,⟨⟨Z436,(R (R (R Z4836 u32 32) u96 96) u124 124),Z436,Z436⟩,⟨(R u7 Z1146 7),Z5532,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2136,(R (R Z7034 u52 52) u116 116),Z2136,Z2136⟩,Z3255⟩,⟨⟨Z609,Z5068,Z609,Z609⟩,⟨Z1385,(R (R Z5644 u32 32) u96 96),Z1385,Z1385⟩,⟨Z2413,(R (R Z7499 u52 52) u116 116),Z2413,Z2413⟩,Z3589⟩,⟨⟨Z785,Z5234,Z785,Z785⟩,⟨(R u65 Z1701 65),(R Z5814 u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2626,Z3837⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37110 ok37110)
