import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s39631 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359091) (lf 7674584207470803320854) (lf 90117)) (node (lf 6644129827) (lf 83569595187224) (lf 6644129827) (lf 6644129827)) (node (lf 44535388921925) (lf 12214288438) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203773485231) (lf 7453178234893030866952) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 92919001391241) (lf 9328951324) (lf 7969786158045244817434) (lf 92919001391241)) (node (lf 128654538793098) (lf 139646432804892) (lf 128654538793098) (lf 128654538793098)) (node (lf 745555) (lf 1117015860944044090) (lf 745555) (lf 745555)) (node (lf 1040507) (lf 5682263784414951669772) (lf 1040507) (lf 1040507))) (node (node (lf 11879456905) (lf 1138746) (lf 7674728330355460833316) (lf 11879456905)) (node (lf 34638307680295) (lf 1376300) (lf 34638307680295) (lf 34638307680295)) (node (lf 1117015867454554264) (lf 1117004865827799116) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3522845) (lf 8560081960708442816524) (lf 3522845) (lf 3522845))) (node (node (lf 5972959257) (lf 16107233392) (lf 7969903263730184568880) (lf 5972959257)) (node (lf 97926090784102505085681668) (lf 1144014369366392876) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731139264549) (lf 139653681234026) (lf 57731139264549) (lf 57731139264549)) (node (lf 3244363) (lf 7305658332095684329492) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597573) (lf 3441021) (lf 7969786155846221561878) (lf 1597573)) (node (lf 92370051022980) (lf 9150539907251877609496) (lf 92370051022980) (lf 92370051022980)) (node (lf 5436465227) (lf 8265096208204882935862) (lf 5436465227) (lf 5436465227)) (node (lf 13577312605488510795824) (lf 7453223270889304653832) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 24740957921293) (lf 11275427940) (lf 8191291202118238208026) (lf 24740957921293)) (node (lf 7449485359) (lf 136347495383068) (lf 7449485359) (lf 7449485359)) (node (lf 119311307530389) (lf 1117004865827602504) (lf 119311307530389) (lf 119311307530389)) (node (lf 140204243271902) (lf 5903633720499123699724) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 14161191059) (lf 9328951368) (lf 7453250308979743342630) (lf 14161191059)) (node (lf 450585) (lf 1376314) (lf 450585) (lf 450585)) (node (lf 1826911) (lf 14227898452) (lf 1826911) (lf 1826911)) (node (lf 3244331) (lf 6051207677487115059220) (lf 3244331) (lf 3244331))) (node (node (lf 972865490711117960) (lf 10200776728) (lf 8560226103384309628990) (lf 972865490711117960)) (node (lf 113263053914246) (lf 128649974579244) (lf 113263053914246) (lf 113263053914246)) (node (lf 1621361843598295112) (lf 909820591472197674) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3473749) (lf 7453340371076686266388) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1409392645) (lf 83572212203544) (lf 8191327228716233981974) (lf 1409392645)) (node (lf 783718705347707014) (lf 128653061865496) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 16040714443) (lf 1144014369366769718) (lf 16040714443) (lf 16040714443)) (node (lf 1007667) (lf 7231916385199915925512) (lf 1007667) (lf 1007667))) (node (node (lf 385041) (lf 123154631229484) (lf 7453340377673756033056) (lf 385041)) (node (lf 16040583343) (lf 14227767324) (lf 16040583343) (lf 16040583343)) (node (lf 12618104419557378146326) (lf 1144034160575987784) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 3211529) (lf 7453178237092054122508) (lf 3211529) (lf 3211529))) (node (node (lf 83572884127876) (lf 1080976068271767559) (lf 8191246172719034187814) (lf 83572884127876)) (node (lf 11732696719070832541726) (lf 1080976072030158924) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 140202699612367) (lf 14630551642) (lf 140202699612367) (lf 140202699612367)) (node (lf 3522869) (lf 6493947549655459119124) (lf 3522869) (lf 3522869))) (node (node (lf 18143888187405) (lf 1144006674530418712) (lf 8191291226307494019142) (lf 18143888187405)) (node (lf 44535120437257) (lf 1053958868151468076) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411962059) (lf 5903624711100845686792) (lf 131407411962059) (lf 131407411962059)) (node (lf 3277151) (lf 7969903248337021779988) (lf 3277151) (lf 3277151)))) (node (node (node (lf 188423) (lf 1116976279800709144) (lf 7305649328194964455450) (lf 188423)) (node (lf 8560081976655523119240) (lf 1376284) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 101553901350691461298454544) (lf 954875276826345530) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1040503) (lf 7674737322161552801800) (lf 1040503) (lf 1040503))) (node (node (lf 927837190414745734) (lf 100064618643510) (lf 8191102056431446442020) (lf 927837190414745734)) (node (lf 450611) (lf 139646433263644) (lf 450611) (lf 450611)) (node (lf 48933972287513) (lf 1117021358502264904) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195157) (lf 7305649320498383061004) (lf 3195157) (lf 3195157))) (node (node (lf 1253401) (lf 1144034161180262490) (lf 7674737340853250474026) (lf 1253401)) (node (lf 5033730115) (lf 16107503728) (lf 5033730115) (lf 5033730115)) (node (lf 123710025179297) (lf 139653010145376) (lf 123710025179297) (lf 123710025179297)) (node (lf 3277119) (lf 7305631310497920057364) (lf 3277119) (lf 3277119))) (node (node (lf 18143888220177) (lf 7527091320773662916632) (lf 18143888220177) (lf 18143888220177)) (node (lf 99740291179273090748661770) (lf 136347495727148) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315693645) (lf 6051207670890045292552) (lf 7315693645) (lf 7315693645)) (node (lf 3309929) (lf 7453178242589612261398) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 155655) (lf 3252619) (lf 7453232285785140805654) (lf 155655)) (node (lf 15235063971) (lf 1143997876692123672) (lf 15235063971) (lf 15235063971)) (node (lf 12249124497688531386436) (lf 918834384642572342) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9372026984762365821102) (lf 8559982879317617229832) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 756688309476966532) (lf 136348770959388) (lf 8191210137324945391642) (lf 756688309476966532)) (node (lf 59926672416811) (lf 954863182198259740) (lf 59926672416811) (lf 59926672416811)) (node (lf 14698569923) (lf 131948912345146) (lf 14698569923) (lf 14698569923)) (node (lf 1007725) (lf 6272559594774731063308) (lf 1007725) (lf 1007725))) (node (node (lf 14027202705) (lf 136348770959418) (lf 7674737337554715590692) (lf 14027202705)) (node (lf 105015642841255) (lf 139649252048940) (lf 105015642841255) (lf 105015642841255)) (node (lf 12765696389844703002698) (lf 139651667968076) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3277089) (lf 7969876222341210996748) (lf 3277089) (lf 3277089))) (node (node (lf 119307280507029) (lf 17046790270) (lf 8191291214212866113584) (lf 119307280507029)) (node (lf 116561924366530) (lf 123151745237036) (lf 116561924366530) (lf 116561924366530)) (node (lf 13134568226422340206660) (lf 9150666053121420951658) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3391821) (lf 8781397857995132813332) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1204363) (lf 3359103) (lf 8191210135125922136086) (lf 1204363)) (node (lf 11074289796) (lf 119856968712216) (lf 11074289796) (lf 11074289796)) (node (lf 5302214727) (lf 9150539923744552026166) (lf 5302214727) (lf 5302214727)) (node (lf 132507191877809) (lf 8560027915313891016712) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 42334217805837) (lf 131952670539783) (lf 8781650062872800903194) (lf 42334217805837)) (node (lf 4228243495) (lf 123151745351708) (lf 4228243495) (lf 4228243495)) (node (lf 118761551708308) (lf 116554944118856) (lf 118761551708308) (lf 118761551708308)) (node (lf 1148553160883421374) (lf 7231799293808627335180) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 12013756563) (lf 131950724382792) (lf 7453277330577507614758) (lf 12013756563)) (node (lf 34638576050203) (lf 112161460944968) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034719) (lf 1144030862041186388) (lf 53332690034719) (lf 53332690034719)) (node (lf 3522861) (lf 7010438369321756573716) (lf 3522861) (lf 3522861))) (node (node (lf 50031738740763) (lf 92369177640984) (lf 7969885260326791331908) (lf 50031738740763)) (node (lf 44535120453701) (lf 954875276826345516) (lf 44535120453701) (lf 44535120453701)) (node (lf 16644964585) (lf 1044953869060997208) (lf 16644964585) (lf 16644964585)) (node (lf 3408215) (lf 8781505944386189901844) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4630814725) (lf 83571943997464) (lf 6272613645666841002010) (lf 4630814725)) (node (lf 97318121824421) (lf 9150638986443679940632) (lf 97318121824421) (lf 97318121824421)) (node (lf 8781650092566125297862) (lf 139650191573046) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13651140118577370775602) (lf 8191147077034557440008) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 647199) (lf 1138732) (lf 8560172043696106668064) (lf 647199)) (node (lf 1369155862660497452) (lf 14630469660) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 8120901717) (lf 1117015860944044104) (lf 8120901717) (lf 8120901717)) (node (lf 3326217) (lf 8559982881516640485388) (lf 3326217) (lf 3326217))) (node (node (lf 116558232961156) (lf 116557293060180) (lf 8191291208715307974694) (lf 116558232961156)) (node (lf 12819292335) (lf 14228455508) (lf 12819292335) (lf 12819292335)) (node (lf 139653010940110) (lf 136354072559706) (lf 139653010940110) (lf 139653010940110)) (node (lf 3227961) (lf 7453178241490100633620) (lf 3227961) (lf 3227961))) (node (node (lf 2214846491) (lf 918817891967926296) (lf 8560289158177139441734) (lf 2214846491)) (node (lf 57730333810761) (lf 1008926169741606956) (lf 57730333810761) (lf 57730333810761)) (node (lf 130857656139978) (lf 6493920521460625080328) (lf 130857656139978) (lf 130857656139978)) (node (lf 3440993) (lf 8191327227616722354196) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1237127) (lf 2953019399) (lf 6272640667264605274138) (lf 1237127)) (node (lf 1400875) (lf 139649252048924) (lf 1400875) (lf 1400875)) (node (lf 132506252353741) (lf 1008922871206674490) (lf 132506252353741) (lf 132506252353741)) (node (lf 16712130743) (lf 7674755336560062316552) (lf 16712130743) (lf 16712130743))) (node (node (lf 3288473613) (lf 12214951990) (lf 7453250307880231714852) (lf 3288473613)) (node (lf 12282388627) (lf 17046683676) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769369) (lf 1144050653250650184) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227927) (lf 8560027917512914272268) (lf 3227927) (lf 3227927))) (node (node (lf 18143619768329) (lf 15033524320) (lf 8191264189316566958122) (lf 18143619768329)) (node (lf 14161584323) (lf 1117024660258488432) (lf 14161584323) (lf 14161584323)) (node (lf 123709958062240) (lf 9372063005305799114848) (lf 123709958062240) (lf 123709958062240)) (node (lf 3178821) (lf 8191075026037589147668) (lf 3178821) (lf 3178821))) (node (node (lf 87046200935750735069642768) (lf 100065759117336) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 120410416455883) (lf 16643981356) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826572574827) (lf 7305586267904576503816) (lf 69826572574827) (lf 69826572574827)) (node (lf 3441003) (lf 6051252714582900473878) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 286739) (lf 3449251) (lf 8560036930209727168534) (lf 286739)) (node (lf 12013887651) (lf 112160387203096) (lf 12013887651) (lf 12013887651)) (node (lf 114912724082829) (lf 100062269603894) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856946257) (lf 7453205256490795139080) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 221195) (lf 100066833522742) (lf 8191237158922709663770) (lf 221195)) (node (lf 26941055082509) (lf 1053942375476805660) (lf 26941055082509) (lf 26941055082509)) (node (lf 46734814781461) (lf 1144042956669141050) (lf 46734814781461) (lf 46734814781461)) (node (lf 14093884496544902529118) (lf 7305577262904345001996) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1812111379) (lf 116557292929096) (lf 7674755351953225105444) (lf 1812111379)) (node (lf 135802505322663) (lf 1008906383364194358) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610245066907) (lf 119860995244116) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162407) (lf 7674755338759085572108) (lf 3162407) (lf 3162407))) (node (node (lf 88520954912905) (lf 92369177509912) (lf 8781695110963702595632) (lf 88520954912905)) (node (lf 116561924366468) (lf 136347495383084) (lf 116561924366468) (lf 116561924366468)) (node (lf 13134568226422339960868) (lf 909801899774525448) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3178833) (lf 7453250299084138692628) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597587) (lf 3506559) (lf 7674728322658879438870) (lf 1597587)) (node (lf 1324083581831888902) (lf 8634085116382599184408) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 7449731143) (lf 1008906378800791606) (lf 7449731143) (lf 7449731143)) (node (lf 1085498367650955440) (lf 7305658325498614562824) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 81000834017453136398098442) (lf 136350717116427) (lf 7305649331493499338784) (lf 81000834017453136398098442)) (node (lf 11879702695) (lf 131948912115740) (lf 11879702695) (lf 11879702695)) (node (lf 6376071239) (lf 1117009263874179144) (lf 6376071239) (lf 6376071239)) (node (lf 3227907) (lf 8781325796003048243212) (lf 3227907) (lf 3227907))) (node (node (lf 1946329107) (lf 954875280517398604) (lf 8191210143922015158310) (lf 1946329107)) (node (lf 11585104751532957843482) (lf 11275108424) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 69825498701903) (lf 139652204838996) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260721) (lf 7674521155976508391444) (lf 3260721) (lf 3260721))) (node (node (lf 85232590957989897410068490) (lf 918826693161484312) (lf 7969903274725300846660) (lf 85232590957989897410068490)) (node (lf 48933703852103) (lf 13690830892) (lf 48933703852103) (lf 48933703852103)) (node (lf 136355549880488) (lf 6051162634893771505672) (lf 136355549880488) (lf 136355549880488)) (node (lf 3277145) (lf 7969876226739257507860) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13221568645) (lf 954846693215076376) (lf 7453205266386399789082) (lf 13221568645)) (node (lf 128104984289447) (lf 11274649628) (lf 128104984289447) (lf 128104984289447)) (node (lf 62128917192783) (lf 119852807815226) (lf 62128917192783) (lf 62128917192783)) (node (lf 1859795) (lf 7674701293364533772296) (lf 1859795) (lf 1859795))) (node (node (lf 1187975) (lf 139647305891884) (lf 7674755349754201849888) (lf 1187975)) (node (lf 11879702697) (lf 123152013983772) (lf 11879702697) (lf 11879702697)) (node (lf 6510288921) (lf 131948912345160) (lf 6510288921) (lf 6510288921)) (node (lf 3260685) (lf 6272613637970259607564) (lf 3260685) (lf 3260685))) (node (node (lf 3691192343) (lf 1144030862913814612) (lf 8781695105466144456742) (lf 3691192343)) (node (lf 139650796011694) (lf 123156577419360) (lf 139650796011694) (lf 139650796011694)) (node (lf 53332690018337) (lf 9372063002007264231514) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391803) (lf 8559982885914686996500) (lf 3391803) (lf 3391803))) (node (node (lf 2080595991) (lf 83569594957848) (lf 8191327260602071187536) (lf 2080595991)) (node (lf 99135754527527676485877828) (lf 123152013983788) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1071985919098699946) (lf 7453151213295266594824) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3375461) (lf 5903651740395191353366) (lf 3375461) (lf 3375461)))) (node (node (node (lf 9739988966106397196292) (lf 100064886702108) (lf 8191102050933888303130) (lf 9739988966106397196292)) (node (lf 58827831877675) (lf 112155286667292) (lf 58827831877675) (lf 58827831877675)) (node (lf 1080987069898670284) (lf 1117009263874179130) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 8121032793) (lf 7969930263337716285448) (lf 8121032793) (lf 8121032793))) (node (node (lf 3288604689) (lf 1116992772475125814) (lf 7231916400593078714404) (lf 3288604689)) (node (lf 169328146415636) (lf 100066832859180) (lf 169328146415636) (lf 169328146415636)) (node (lf 123709622493337) (lf 9150539935839179931724) (lf 123709622493337) (lf 123709622493337)) (node (lf 3195163) (lf 7969741114352389636108) (lf 3195163) (lf 3195163))) (node (node (lf 48929945346057) (lf 1106020) (lf 7453340386469849055280) (lf 48929945346057)) (node (lf 15235342531) (lf 918834384642424876) (lf 15235342531) (lf 15235342531)) (node (lf 1859683) (lf 17046683748) (lf 1859683) (lf 1859683)) (node (lf 3260743) (lf 6493992585651732906004) (lf 3260743) (lf 3260743))) (node (node (lf 10805780625) (lf 981868287690752024) (lf 10805780625) (lf 10805780625)) (node (lf 129207314784459) (lf 1144042956669141036) (lf 129207314784459) (lf 129207314784459)) (node (lf 13503584177088541343790) (lf 8191029983444245594120) (lf 13503584177088541343790) (lf 13503584177088541343790)) (node (lf 3285391) (lf 7453205264187376533526) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 7453250300183650320406) (lf 1106053)) (node (lf 6778298403) (lf 8265096191712208519192) (lf 6778298403) (lf 6778298403)) (node (lf 114362968260748) (lf 1144014369366540342) (lf 114362968260748) (lf 114362968260748)) (node (lf 62129722695761) (lf 6272631650169745866760) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1269899) (lf 116559507972180) (lf 8191246166121964421146) (lf 1269899)) (node (lf 1433647) (lf 4832313372) (lf 1433647) (lf 1433647)) (node (lf 12544182333624451366932) (lf 1008918473160097864) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 140204310388959) (lf 8191020978444014092300) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 5570256915) (lf 123154362794056) (lf 8560262117887677497380) (lf 5570256915)) (node (lf 1107989974220161190) (lf 1080963977402253366) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 122060489244826) (lf 123159530176596) (lf 122060489244826) (lf 122060489244826)) (node (lf 3309863) (lf 8191327223218675843084) (lf 3309863) (lf 3309863))) (node (node (lf 720660063086346376) (lf 83567715778584) (lf 7453376422963449479230) (lf 720660063086346376)) (node (lf 5302198343) (lf 119852807815212) (lf 5302198343) (lf 5302198343)) (node (lf 66527500738633) (lf 972858891627593748) (lf 66527500738633) (lf 66527500738633)) (node (lf 3342673) (lf 7969786154746709934100) (lf 3342673) (lf 3342673)))) (node (node (node (lf 872488965) (lf 83572212072472) (lf 8191246163922941165590) (lf 872488965)) (node (lf 96218610196643) (lf 10201366552) (lf 96218610196643) (lf 96218610196643)) (node (lf 14966989007) (lf 9150593966940080570422) (lf 14966989007) (lf 14966989007)) (node (lf 974947) (lf 6494019600652427411464) (lf 974947) (lf 974947))) (node (node (lf 112159850864778) (lf 9328721964) (lf 8191102054232423186464) (lf 112159850864778)) (node (lf 12819226795) (lf 112156897542172) (lf 12819226795) (lf 12819226795)) (node (lf 6375923735) (lf 14630469704) (lf 6375923735) (lf 6375923735)) (node (lf 3350935) (lf 6493947545257412608012) (lf 3350935) (lf 3350935))) (node (node (lf 5704491029) (lf 112159514984524) (lf 7674728331454972461094) (lf 5704491029)) (node (lf 69823216705591) (lf 139649252048968) (lf 69823216705591) (lf 69823216705591)) (node (lf 105785658228184424664121374) (lf 1008926170010091610) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3391797) (lf 8781325800401094754324) (lf 3391797) (lf 3391797))) (node (node (lf 119857170497674) (lf 11275534360) (lf 8560262135479863541828) (lf 119857170497674)) (node (lf 48933166964745) (lf 1144026463994478636) (lf 48933166964745) (lf 48933166964745)) (node (lf 58830516477995) (lf 7453115184498247565320) (lf 58830516477995) (lf 58830516477995)) (node (lf 3440987) (lf 7969885233938512265236) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11074183301) (lf 10201653272) (lf 8560009910810986151962) (lf 11074183301)) (node (lf 128104447385737) (lf 112161460944924) (lf 128104447385737) (lf 128104447385737)) (node (lf 62128917192777) (lf 128649974579258) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023543) (lf 7674728314962298044424) (lf 2023543) (lf 2023543))) (node (node (lf 1695883) (lf 954863185889493046) (lf 8191327234213792120864) (lf 1695883)) (node (lf 16174686377) (lf 819228) (lf 16174686377) (lf 16174686377)) (node (lf 53332287332425) (lf 16107044936) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244303) (lf 7453205258689818394636) (lf 3244303) (lf 3244303))) (node (node (lf 83573018345606) (lf 1080983766665396314) (lf 7453340383171314171946) (lf 83573018345606)) (node (lf 1450145) (lf 131952670539876) (lf 1450145) (lf 1450145)) (node (lf 1585320401457315872) (lf 1117015860944076896) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3522875) (lf 6272613642368306118676) (lf 3522875) (lf 3522875))) (node (node (lf 6375596055) (lf 1116976278525018136) (lf 8560289168072744091736) (lf 6375596055)) (node (lf 50033081294923) (lf 1144037459110920236) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315742765) (lf 8559955857719852957704) (lf 7315742765) (lf 7315742765)) (node (lf 3506533) (lf 6493947550754970746902) (lf 3506533) (lf 3506533)))) (node (node (node (lf 9740205143287027277830) (lf 116557292929052) (lf 7969759136447480545306) (lf 9740205143287027277830)) (node (lf 90068884532267570048622602) (lf 360476) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1080987069898653840) (lf 1117012562409111610) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 16712122600) (lf 8560262102494514708488) (lf 16712122600) (lf 16712122600))) (node (node (lf 10805715085) (lf 119856096297018) (lf 7969786163542802956324) (lf 10805715085)) (node (lf 4228309031) (lf 116559507521580) (lf 4228309031) (lf 4228309031)) (node (lf 123159866671256) (lf 9371954907919625748556) (lf 123159866671256) (lf 123159866671256)) (node (lf 3375389) (lf 8560054939110678544396) (lf 3375389) (lf 3375389))) (node (node (lf 1677893641) (lf 131950724382820) (lf 7969876242132420296752) (lf 1677893641)) (node (lf 46734412161093) (lf 100062269456428) (lf 46734412161093) (lf 46734412161093)) (node (lf 15772442819) (lf 1144046255204073572) (lf 15772442819) (lf 15772442819)) (node (lf 3457353) (lf 7453223277486374420500) (lf 3457353) (lf 3457353))) (node (node (lf 1335331) (lf 1116976278525132824) (lf 1335331) (lf 1335331)) (node (lf 8634058124478226456714) (lf 100060390441014) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 132507192090799) (lf 6272586614173472079880) (lf 132507192090799) (lf 132507192090799)) (node (lf 3408241) (lf 6272631657866327261206) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 155653) (lf 3391859) (lf 8191093041535610290198) (lf 155653)) (node (lf 11208532131) (lf 10201137176) (lf 11208532131) (lf 11208532131)) (node (lf 44535388921869) (lf 1053942375476838454) (lf 44535388921869) (lf 44535388921869)) (node (lf 1144046262788374734) (lf 7674539163777948139528) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 6198790635083801870468) (lf 128652189450268) (lf 7305766421785276301338) (lf 6198790635083801870468)) (node (lf 128654337392778) (lf 100059450884124) (lf 128654337392778) (lf 128654337392778)) (node (lf 14698586323) (lf 1144037459110920250) (lf 14698586323) (lf 14698586323)) (node (lf 1007723) (lf 5903624713299868942348) (lf 1007723) (lf 1007723))) (node (node (lf 14026940553) (lf 128652189450298) (lf 7969876235535350530084) (lf 14026940553)) (node (lf 34638307581975) (lf 128654135607340) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 1144026463994675276) (lf 1794139) (lf 1794139)) (node (lf 3178785) (lf 7453340366678639755276) (lf 3178785) (lf 3178785))) (node (node (lf 5972893705) (lf 16644104312) (lf 8191264192615101841456) (lf 5972893705)) (node (lf 97926681079912863791333380) (lf 4832313388) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 59930162520101) (lf 136355548954736) (lf 59930162520101) (lf 59930162520101)) (node (lf 3260747) (lf 7453232284685629177876) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1204359) (lf 3473789) (lf 8191147084731138834454) (lf 1204359)) (node (lf 11275640994) (lf 9371900836136794882072) (lf 11275640994) (lf 11275640994)) (node (lf 5436465223) (lf 954863183272247350) (lf 5436465223) (lf 5436465223)) (node (lf 13577312604388730732592) (lf 7674584199774221926408) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 42334217707533) (lf 1376391) (lf 8560226083593100328986) (lf 42334217707533)) (node (lf 3154468903) (lf 112155286896668) (lf 3154468903) (lf 3154468903)) (node (lf 117112149942421) (lf 1144026463994478664) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204243271870) (lf 6051207673089068548108) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10403111059) (lf 1105992) (lf 8191120071929467584550) (lf 10403111059)) (node (lf 991287) (lf 128654135607354) (lf 991287) (lf 991287)) (node (lf 6510338139) (lf 1053958868151599188) (lf 6510338139) (lf 6510338139)) (node (lf 3260715) (lf 6124994653782087483412) (lf 3260715) (lf 3260715))) (node (node (lf 1269787) (lf 1080947480969052184) (lf 8191327250706466537534) (lf 1269787)) (node (lf 13356253318) (lf 131948912115756) (lf 13356253318) (lf 13356253318)) (node (lf 1621361844068098120) (lf 891820486613844036) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3490133) (lf 7969849205141493235732) (lf 3490133) (lf 3490133)))) (node (node (node (lf 2483134469) (lf 819738704125280280) (lf 8781650060673777647638) (lf 2483134469)) (node (lf 819747502366670982) (lf 131951596797976) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 14966972615) (lf 128655075131446) (lf 14966972615) (lf 14966972615)) (node (lf 811091) (lf 7305703361494888349704) (lf 811091) (lf 811091))) (node (node (lf 647185) (lf 9328951340) (lf 8191210140623480274976) (lf 647185)) (node (lf 1450033) (lf 1080980466318344220) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 123152013983816) (lf 1777753) (lf 1777753)) (node (lf 3227913) (lf 7674539165976971395084) (lf 3227913) (lf 3227913))) (node (node (lf 954846693886673028) (lf 1080976070084001868) (lf 7674755353052736733222) (lf 954846693886673028)) (node (lf 11732696719070832476190) (lf 1117004869049188428) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 123160269373646) (lf 1080983764853358682) (lf 123160269373646) (lf 123160269373646)) (node (lf 3359031) (lf 7010456383720266088468) (lf 3359031) (lf 3359031))) (node (node (lf 1279039888305635348) (lf 819738698689380376) (lf 8560226107782356140102) (lf 1279039888305635348)) (node (lf 57730333745221) (lf 1080980466318344236) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407411962027) (lf 6051198663690790535176) (lf 131407411962027) (lf 131407411962027)) (node (lf 3318163) (lf 8560199058696801173524) (lf 3318163) (lf 3318163)))) (node (node (node (lf 319495) (lf 1143997877296545816) (lf 7453223280784909303834) (lf 319495)) (node (lf 1044928033423917192) (lf 128654135607324) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 123709085573325) (lf 112156897542202) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523800631) (lf 7969885227341442498568) (lf 8523800631) (lf 8523800631))) (node (node (lf 1187857) (lf 100064887078966) (lf 8560036937906308562980) (lf 1187857)) (node (lf 483379) (lf 15704342556) (lf 483379) (lf 483379)) (node (lf 66526426865689) (lf 1144042956669141064) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227925) (lf 7453223273088327909388) (lf 3227925) (lf 3227925))) (node (node (lf 18143619768341) (lf 1144034161448697946) (lf 8781541985277836836906) (lf 18143619768341)) (node (lf 5033746499) (lf 16644374648) (lf 5033746499) (lf 5033746499)) (node (lf 123710025113761) (lf 9150639026026098540640) (lf 123710025113761) (lf 123710025113761)) (node (lf 3309887) (lf 7453205263087864905748) (lf 3309887) (lf 3309887))) (node (node (lf 53328528777241) (lf 7822239225953552613400) (lf 53328528777241) (lf 53328528777241)) (node (lf 99740291233317385855918090) (lf 139646433263660) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7315693613) (lf 6272568599774962565128) (lf 7315693613) (lf 7315693613)) (node (lf 3342697) (lf 7674539171474529533974) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 155659) (lf 3375481) (lf 7674593214670058078230) (lf 155659)) (node (lf 11476983971) (lf 7822338305145354944536) (lf 11476983971) (lf 11476983971)) (node (lf 12249124496039062568972) (lf 954863182198407222) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1144046262788145326) (lf 6051252706886319079432) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 756688309946753158) (lf 139647037456412) (lf 8560145018799807512602) (lf 756688309946753158)) (node (lf 24741897609229) (lf 981884780365135900) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569875) (lf 139646433263674) (lf 14698569875) (lf 14698569875)) (node (lf 25502367852) (lf 6493920523659648335884) (lf 25502367852) (lf 25502367852))) (node (node (lf 7674638256168252833928) (lf 139647037456442) (lf 7969885242734605287460) (lf 7674638256168252833928)) (node (lf 105015642841239) (lf 100066832891958) (lf 105015642841239) (lf 105015642841239)) (node (lf 12765696389844703002650) (lf 9150666036628746534988) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3293473) (lf 8560172032700990390284) (lf 3293473) (lf 3293473))) (node (node (lf 88520954929289) (lf 1080992562758418538) (lf 8191327243009885143088) (lf 88520954929289)) (node (lf 954875284410613892) (lf 6711361580) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13134568226422340206628) (lf 9372063010803357253738) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3440973) (lf 6494019607249497178132) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1335435) (lf 3383707) (lf 8560145016600784257046) (lf 1335435)) (node (lf 11275640964) (lf 9371927857734559154200) (lf 11275640964) (lf 11275640964)) (node (lf 6375989323) (lf 9371900852629469298742) (lf 6375989323) (lf 6375989323)) (node (lf 132506789224625) (lf 6494001586253917896712) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 80999653353768227677749252) (lf 131952670539787) (lf 6125057710773940551712) (lf 80999653353768227677749252)) (node (lf 7449468967) (lf 6711476252) (lf 7449468967) (lf 7449468967)) (node (lf 117112082825364) (lf 14227767368) (lf 117112082825364) (lf 117112082825364)) (node (lf 3162371) (lf 7453160222693544607756) (lf 3162371) (lf 3162371))) (node (node (lf 14161240211) (lf 136348502523976) (lf 8191147093527231856678) (lf 14161240211)) (node (lf 32439015923739) (lf 116559507521608) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510338127) (lf 128657088397396) (lf 6510338127) (lf 6510338127)) (node (lf 3178801) (lf 7231799298206673846292) (lf 3178801) (lf 3178801))) (node (node (lf 85231410240267290920763402) (lf 819747501359153176) (lf 8191246189211708604484) (lf 85231410240267290920763402)) (node (lf 48933166964805) (lf 981896874993221676) (lf 48933166964805) (lf 48933166964805)) (node (lf 136355549880488) (lf 5460866824533992112136) (lf 136355549880488) (lf 136355549880488)) (node (lf 3424599) (lf 7305793440084505690132) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9463472261) (lf 83572212432920) (lf 7010483408616565243930) (lf 9463472261)) (node (lf 92919941079177) (lf 9150666008041444212760) (lf 92919941079177) (lf 92919941079177)) (node (lf 1712209) (lf 8855491097756464660534) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 7231979435594699227144) (lf 2023651) (lf 2023651))) (node (node (lf 647215) (lf 128652189450284) (lf 7453376406470775062560) (lf 647215)) (node (lf 11216124826914795126800) (lf 1053962166686400540) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5973385241) (lf 1144037459110920264) (lf 5973385241) (lf 5973385241)) (node (lf 3178765) (lf 8781343810401557757964) (lf 3178765) (lf 3178765))) (node (node (lf 116558434312324) (lf 116557561495636) (lf 8560226090190170095654) (lf 116558434312324)) (node (lf 17114325175) (lf 1144030864859971668) (lf 17114325175) (lf 17114325175)) (node (lf 139652943790286) (lf 139652607492186) (lf 139652943790286) (lf 139652943790286)) (node (lf 3277113) (lf 7674539170375017906196) (lf 3277113) (lf 3277113))) (node (node (lf 2214846487) (lf 954846689523761176) (lf 8781695123058330501190) (lf 2214846487)) (node (lf 48933703852041) (lf 14630469676) (lf 48933703852041) (lf 48933703852041)) (node (lf 130857656139946) (lf 7010429355525432049672) (lf 130857656139946) (lf 130857656139946)) (node (lf 3473761) (lf 8560262109091584475156) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1368199) (lf 2953019403) (lf 7305658335394219212826) (lf 1368199)) (node (lf 25841543503907) (lf 100059182366748) (lf 25841543503907) (lf 25841543503907)) (node (lf 123709085556881) (lf 116554944118842) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114783927) (lf 7969903241739952013320) (lf 17114783927) (lf 17114783927))) (node (node (lf 2214731785) (lf 1053942377691824182) (lf 7674611236765148987428) (lf 2214731785)) (node (lf 100067571941522) (lf 1117021358502264860) (lf 100067571941522) (lf 100067571941522)) (node (lf 66526426767385) (lf 954875277900152908) (lf 66526426767385) (lf 66526426767385)) (node (lf 3277079) (lf 7231871351402665394188) (lf 3277079) (lf 3277079))) (node (node (lf 2214797335) (lf 1053965467436007520) (lf 8191291210914331230250) (lf 2214797335)) (node (lf 15235326147) (lf 1144050656069271672) (lf 15235326147) (lf 15235326147)) (node (lf 123709957996704) (lf 15704342628) (lf 123709957996704) (lf 123709957996704)) (node (lf 3227973) (lf 8781370836397368541204) (lf 3227973) (lf 3227973))) (node (node (lf 10625756950164884652048) (lf 8633895965198249279512) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 129206509478091) (lf 17046683692) (lf 129206509478091) (lf 129206509478091)) (node (lf 69826572574799) (lf 7453160220494521352200) (lf 69826572574799) (lf 69826572574799)) (node (lf 3457387) (lf 6272613643467817746454) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 548883) (lf 3473785) (lf 8781397859094644441110) (lf 548883)) (node (lf 15235113123) (lf 8855355973274968883224) (lf 15235113123) (lf 15235113123)) (node (lf 114912724033677) (lf 12214403126) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856913489) (lf 7674566185375712411656) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 352267) (lf 11275427898) (lf 8560172040397571784730) (lf 352267)) (node (lf 59926672416781) (lf 1080963973643681820) (lf 59926672416781) (lf 59926672416781)) (node (lf 48933972254741) (lf 1117024657037197370) (lf 48933972254741) (lf 48933972254741)) (node (lf 14093884496544902529086) (lf 7453151215494289850380) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1812127763) (lf 116557561364552) (lf 7969930278730879074340) (lf 1812127763)) (node (lf 135802505322647) (lf 100066833236022) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245001371) (lf 8634058127770183745620) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211559) (lf 7969903243938975268876) (lf 3211559) (lf 3211559))) (node (node (lf 119307817394325) (lf 83565836730392) (lf 7305793463174249873470) (lf 119307817394325)) (node (lf 1630279) (lf 139646432919596) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 666609718919331852) (lf 1908841) (lf 1908841)) (node (lf 3211601) (lf 7969759133148945661972) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1597603) (lf 9060286475) (lf 8191237156723686408214) (lf 1597603)) (node (lf 1324087979878400006) (lf 8855446045267516456984) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 7449862223) (lf 123157516910646) (lf 7449862223) (lf 7449862223)) (node (lf 132507124760752) (lf 7453232278088559411208) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 112709673787525) (lf 136350717272184) (lf 7453223284083444187168) (lf 112709673787525)) (node (lf 12819243183) (lf 136347495497756) (lf 12819243183) (lf 12819243183)) (node (lf 6376071191) (lf 1144030862041055304) (lf 6376071191) (lf 6376071191)) (node (lf 3252619) (lf 6051225687487578062860) (lf 3252619) (lf 3252619))) (node (node (lf 1946361877) (lf 981896878281670732) (lf 8560145025396877279270) (lf 1946361877)) (node (lf 11585104749883086422042) (lf 1376328) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 69825498701855) (lf 9150639019429028773972) (lf 69825498701855) (lf 69825498701855)) (node (lf 3309873) (lf 7969669061156398088212) (lf 3309873) (lf 3309873))) (node (node (lf 10403070090) (lf 954855490180513816) (lf 7969930296323065118788) (lf 10403070090)) (node (lf 57729796874311) (lf 1053954470104891436) (lf 57729796874311) (lf 57729796874311)) (node (lf 136355549880488) (lf 6272523563778688778248) (lf 136355549880488) (lf 136355549880488)) (node (lf 3293529) (lf 8191237155624174780436) (lf 3293529) (lf 3293529)))) (node (node (node (lf 10000375941) (lf 981868290710913048) (lf 7674566195271317061658) (lf 10000375941)) (node (lf 128104447402121) (lf 100066832859164) (lf 128104447402121) (lf 128104447402121)) (node (lf 53331750395977) (lf 123151745351738) (lf 53331750395977) (lf 53331750395977)) (node (lf 1859763) (lf 8191210127429340741640) (lf 1859763) (lf 1859763))) (node (node (lf 1433745) (lf 100064618414134) (lf 7969903254934091546656) (lf 1433745)) (node (lf 132503030849705) (lf 15033171996) (lf 132503030849705) (lf 132503030849705)) (node (lf 8120901705) (lf 136347495727176) (lf 8120901705) (lf 8120901705)) (node (lf 3293453) (lf 7010483400919983849484) (lf 3293453) (lf 3293453))) (node (node (lf 84022336846697872777953286) (lf 1008926172627337306) (lf 7453277332776530870314) (lf 84022336846697872777953286)) (node (lf 1564849) (lf 15033761888) (lf 1564849) (lf 1564849)) (node (lf 53332689952801) (lf 15033204832) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440955) (lf 8781343814799604269076) (lf 3440955) (lf 3440955))) (node (node (lf 4228112411) (lf 10200907800) (lf 8560262142076933308496) (lf 4228112411)) (node (lf 99135164195684672269221896) (lf 15033172012) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7584194667) (lf 7674512142180183867400) (lf 7584194667) (lf 7584194667)) (node (lf 3391845) (lf 6051225692985136201750) (lf 3391845) (lf 3391845)))) (node (node (node (lf 79791760533807327459983364) (lf 9060286492) (lf 7010528444612839030810) (lf 79791760533807327459983364)) (node (lf 58827831894059) (lf 116553870049308) (lf 58827831894059) (lf 58827831894059)) (node (lf 1008921229322190992) (lf 1144030862041055290) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1693419988264484952) (lf 8191291192222633558024) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 5436088337) (lf 1144014369970962486) (lf 7305703376888051138596) (lf 5436088337)) (node (lf 1499191) (lf 11274764332) (lf 1499191) (lf 1499191)) (node (lf 136903762026649) (lf 9371900864724097204300) (lf 136903762026649) (lf 136903762026649)) (node (lf 3244315) (lf 8191102043237306908684) (lf 3244315) (lf 3244315))) (node (node (lf 5972893719) (lf 819211) (lf 7305793455477668479024) (lf 5972893719)) (node (lf 14161633475) (lf 954863182198259756) (lf 14161633475) (lf 14161633475)) (node (lf 7181475939) (lf 1080992560946430052) (lf 7181475939) (lf 7181475939)) (node (lf 3293511) (lf 7010501419716539875348) (lf 3293511) (lf 3293511))) (node (node (lf 15100813465) (lf 1008889885857628184) (lf 15100813465) (lf 15100813465)) (node (lf 129207314800843) (lf 1117024657037197356) (lf 129207314800843) (lf 129207314800843)) (node (lf 13503584176538449985582) (lf 5903651732698609958920) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3309935) (lf 7674566193072293806102) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1138821) (lf 3375485) (lf 8191120063133374562326) (lf 1138821)) (node (lf 6778363941) (lf 954846690597830680) (lf 6778363941) (lf 6778363941)) (node (lf 112713499443340) (lf 7822338321638029361206) (lf 112713499443340) (lf 112713499443340)) (node (lf 62129454063665) (lf 6493992579054663139336) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1400971) (lf 119858042855514) (lf 7674755346455666966554) (lf 1400971)) (node (lf 3288719403) (lf 116553870163996) (lf 3288719403) (lf 3288719403)) (node (lf 1531270608053633044) (lf 112156897542216) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 140204310388927) (lf 8559955859918876213260) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10134659219) (lf 123151745351691) (lf 8560289139485441769508) (lf 10134659219)) (node (lf 1107989974220161174) (lf 1116992774421282870) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 122060489179290) (lf 8855446078252865290324) (lf 122060489179290) (lf 122060489179290)) (node (lf 3326247) (lf 8560289126291302236172) (lf 3326247) (lf 3326247))) (node (node (lf 972865490711134356) (lf 954846689523630104) (lf 7674737351848366751806) (lf 972865490711134356)) (node (lf 5302181955) (lf 123151745351724) (lf 5302181955) (lf 5302181955)) (node (lf 66528037642313) (lf 909811795379175450) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375445) (lf 8191147083631627206676) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1409359877) (lf 92369178386456) (lf 7674755344256643710998) (lf 1409359877)) (node (lf 100616656707747) (lf 1080947480969642008) (lf 100616656707747) (lf 100616656707747)) (node (lf 16040730831) (lf 12214632502) (lf 16040730831) (lf 16040730831)) (node (lf 974931) (lf 7453250292487068925960) (lf 974931) (lf 974931))) (node (node (lf 112159649513604) (lf 112159514787884) (lf 7453250305681208459296) (lf 112159649513604)) (node (lf 16040452267) (lf 13690830876) (lf 16040452267) (lf 16040452267)) (node (lf 7986536471) (lf 1053962166686400584) (lf 7986536471) (lf 7986536471)) (node (lf 3482023) (lf 7010456379322219577356) (lf 3482023) (lf 3482023))) (node (node (lf 83418980732527781374738436) (lf 13691314252) (lf 8191237165519779430438) (lf 83418980732527781374738436)) (node (lf 69823216705583) (lf 954875282463555660) (lf 69823216705583) (lf 69823216705583)) (node (lf 123710025195727) (lf 123159932829786) (lf 123710025195727) (lf 123710025195727)) (node (lf 3424565) (lf 6051225691885624573972) (lf 3424565) (lf 3424565))) (node (node (lf 18143888236565) (lf 1053934681982844952) (lf 7674755370644922777670) (lf 18143888236565)) (node (lf 57729259986953) (lf 1008922871206674476) (lf 57729259986953) (lf 57729259986953)) (node (lf 109412288176133265261609034) (lf 7674476113383164837896) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3473755) (lf 8191246162823429537812) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13221666949) (lf 10201686040) (lf 6272631660065350516762) (lf 13221666949)) (node (lf 128104984289417) (lf 116559507521564) (lf 128104984289417) (lf 128104984289417)) (node (lf 101553310987325458780586000) (lf 131948912115770) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523817079) (lf 7969876220142187741192) (lf 8523817079) (lf 8523817079))) (node (node (lf 1433735) (lf 981884783385329718) (lf 6272640672762163413028) (lf 1433735)) (node (lf 132503030800529) (lf 128649974808604) (lf 132503030800529) (lf 132503030800529)) (node (lf 66526963769429) (lf 16643981384) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260687) (lf 7674566187574735667212) (lf 3260687) (lf 3260687))) (node (node (lf 819738705199775878) (lf 1117012563415990362) (lf 7453367404769078444074) (lf 819738705199775878)) (node (lf 12752126112) (lf 136350717116516) (lf 12752126112) (lf 12752126112)) (node (lf 12986944728738332016672) (lf 1144037459110953056) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3162431) (lf 6493974571253223391252) (lf 3162431) (lf 3162431))) (node (node (lf 6375858207) (lf 1143997876691894296) (lf 8781695136252470034526) (lf 6375858207)) (node (lf 50032947060803) (lf 819244) (lf 50032947060803) (lf 50032947060803)) (node (lf 7584194661) (lf 8781316786604770230280) (lf 7584194661) (lf 7584194661)) (node (lf 3539301) (lf 7010456384819777716246) (lf 3539301) (lf 3539301)))) (node (node (node (lf 84122371432581) (lf 116557561364508) (lf 8191120065332397817882) (lf 84122371432581)) (node (lf 90068884532267569981440010) (lf 128649974349852) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1728595) (lf 1144034160575987770) (lf 1728595) (lf 1728595)) (node (lf 16712122584) (lf 8560289124092278980616) (lf 16712122584) (lf 16712122584))) (node (node (lf 11879456909) (lf 123154631229498) (lf 8560081973902582349860) (lf 11879456909)) (node (lf 4228309015) (lf 119858042454060) (lf 4228309015) (lf 4228309015)) (node (lf 1117015867454554264) (lf 13691027532) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3391773) (lf 7453277316283856453644) (lf 3391773) (lf 3391773))) (node (node (lf 5972893717) (lf 136348770959460) (lf 7453376415266868084784) (lf 5972893717)) (node (lf 55530505183301) (lf 12214255660) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772442787) (lf 1144050653250650212) (lf 15772442787) (lf 15772442787)) (node (lf 3490121) (lf 7674584206371291693076) (lf 3490121) (lf 3490121))) (node (node (lf 2617548835) (lf 918817891968155672) (lf 2617548835) (lf 2617548835)) (node (lf 8634058123378647646346) (lf 954863182198292534) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 140203907735759) (lf 6493947543058389352456) (lf 140203907735759) (lf 140203907735759)) (node (lf 3441009) (lf 6493992586751244533782) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 286725) (lf 3424627) (lf 8781388851895389683734) (lf 286725)) (node (lf 11476967587) (lf 1080947480969412632) (lf 11476967587) (lf 11476967587)) (node (lf 42336231399437) (lf 1080963973643714614) (lf 42336231399437) (lf 42336231399437)) (node (lf 1144046262788374702) (lf 7969687068957837836296) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 684626317392527492) (lf 131950724382748) (lf 7453340374375221149722) (lf 684626317392527492)) (node (lf 26941055131685) (lf 100060390408220) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916739) (lf 819258) (lf 14295916739) (lf 14295916739)) (node (lf 1007707) (lf 6051198665889813790732) (lf 1007707) (lf 1007707))) (node (node (lf 11879587985) (lf 131950724382778) (lf 8191237164420267802660) (lf 11879587985)) (node (lf 65425170161703) (lf 131952670539820) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232909840411) (lf 131955086458956) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211553) (lf 7453367388276404027404) (lf 3211553) (lf 3211553))) (node (node (lf 88520954929301) (lf 16644137080) (lf 8560199074089963962416) (lf 88520954929301)) (node (lf 117111747289283) (lf 116553870164012) (lf 117111747289283) (lf 117111747289283)) (node (lf 55531981545509) (lf 139654083887216) (lf 55531981545509) (lf 55531981545509)) (node (lf 3342667) (lf 7969741118750436147220) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1335431) (lf 3506557) (lf 7453340372176197894166) (lf 1335431)) (node (lf 92370051022980) (lf 8265123213309972791320) (lf 92370051022980) (lf 92370051022980)) (node (lf 6376005711) (lf 116560447045686) (lf 6376005711) (lf 6376005711)) (node (lf 132507192074449) (lf 7969732104954111623176) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 24740957888517) (lf 1376395) (lf 8191327230915257237530) (lf 24740957888517)) (node (lf 4228243499) (lf 116553870278684) (lf 4228243499) (lf 4228243499)) (node (lf 119311307415701) (lf 981901273039798344) (lf 119311307415701) (lf 119311307415701)) (node (lf 140204243140798) (lf 6272568601973985820684) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 12013723795) (lf 1138760) (lf 7231916401692590342182) (lf 12013723795)) (node (lf 991257) (lf 136350717116474) (lf 991257) (lf 991257)) (node (lf 53332690034767) (lf 1080980466318475348) (lf 53332690034767) (lf 53332690034767)) (node (lf 3309867) (lf 6272568606372032331796) (lf 3309867) (lf 3309867))) (node (node (lf 32437539397651) (lf 1116976278524887064) (lf 8781623061066245931070) (lf 32437539397651)) (node (lf 13826056326) (lf 136347495497772) (lf 13826056326) (lf 13826056326)) (node (lf 13282196226605860028488) (lf 936856482887630916) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3539285) (lf 8191210134026410508308) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4630618117) (lf 819738704393715736) (lf 6051252716781923729434) (lf 4630618117)) (node (lf 819750800968704134) (lf 136349643374616) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 16040714439) (lf 131953610063926) (lf 16040714439) (lf 16040714439)) (node (lf 811059) (lf 7453277314084833198088) (lf 811059) (lf 811059))) (node (node (lf 253963) (lf 1105964) (lf 7305793446681575456800) (lf 253963)) (node (lf 62125695672337) (lf 1117009263874179100) (lf 62125695672337) (lf 62125695672337)) (node (lf 6510288981) (lf 15033172040) (lf 6510288981) (lf 6510288981)) (node (lf 3260681) (lf 7969687071156861091852) (lf 3260681) (lf 3260681))) (node (node (lf 116558434312338) (lf 981901276328181844) (lf 7969903258232626429990) (lf 116558434312338)) (node (lf 11732696719070564040734) (lf 1008922876038611028) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 139653010940122) (lf 1144034160576069722) (lf 139653010940122) (lf 139653010940122)) (node (lf 3178809) (lf 7231817312605183361044) (lf 3178809) (lf 3178809))) (node (node (lf 1279038238836817932) (lf 83566776385560) (lf 8191327255104513048646) (lf 1279038238836817932)) (node (lf 48933166948361) (lf 1117009263874179116) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407411765419) (lf 6124985639985762959368) (lf 131407411765419) (lf 131407411765419)) (node (lf 3375457) (lf 8191291198819703324692) (lf 3375457) (lf 3375457)))) (node (node (node (lf 581639) (lf 1143997877564981272) (lf 7969732114849716273178) (lf 581639)) (node (lf 1044931881915957384) (lf 131952670539804) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 132505178595533) (lf 1144026463994478650) (lf 132505178595533) (lf 132505178595533)) (node (lf 974903) (lf 8191246156226359771144) (lf 974903) (lf 974903))) (node (node (lf 1140957193) (lf 12214255623) (lf 7231889378995314442276) (lf 1140957193)) (node (lf 3959873587) (lf 16107044892) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769417) (lf 1117024657037197384) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162391) (lf 7674584201973245181964) (lf 3162391) (lf 3162391))) (node (node (lf 13745439023113) (lf 123154631262304) (lf 7674755355251759988778) (lf 13745439023113)) (node (lf 13356277955) (lf 17047027838) (lf 13356277955) (lf 13356277955)) (node (lf 123709622460577) (lf 9150666047623862812768) (lf 123709622460577) (lf 123709622460577)) (node (lf 3350935) (lf 7674566191972782178324) (lf 3350935) (lf 3350935))) (node (node (lf 53328528777233) (lf 8264961083723387158552) (lf 53328528777233) (lf 53328528777233)) (node (lf 99740291233317385788735498) (lf 15704342572) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315497005) (lf 6493929528659879837704) (lf 7315497005) (lf 7315497005)) (node (lf 3359083) (lf 7969687076654419230742) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 286731) (lf 3408249) (lf 7969741119849947774998) (lf 286731)) (node (lf 12013854883) (lf 8265060162915189489688) (lf 12013854883) (lf 12013854883)) (node (lf 12249124497688531337228) (lf 981884780365283382) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1144045712696787118) (lf 7231844327605877866504) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1138699) (lf 139647305891868) (lf 7453367395972985421850) (lf 1138699)) (node (lf 59926403964965) (lf 100062269456412) (lf 59926403964965) (lf 59926403964965)) (node (lf 981901281160872082) (lf 16643981370) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2089087) (lf 7010429357724455305228) (lf 2089087) (lf 2089087))) (node (node (lf 1204243) (lf 112159246352456) (lf 8191246171619522560036) (lf 1204243)) (node (lf 100617327796375) (lf 100066833006646) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765696388194831515674) (lf 9372026965513663807564) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3326241) (lf 7453376395475658784780) (lf 3326241) (lf 3326241))) (node (node (lf 119307817394327) (lf 1144042957541720170) (lf 8560289146082511536176) (lf 119307817394327)) (node (lf 112163408068740) (lf 475180) (lf 112163408068740) (lf 112163408068740)) (node (lf 13134550210374361710628) (lf 9372063014101892137072) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3457357) (lf 7010528441314304147476) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597579) (lf 3408255) (lf 7305793441184017317910) (lf 1597579)) (node (lf 1368103) (lf 1008889886126374936) (lf 1368103) (lf 1368103)) (node (lf 7449731147) (lf 981884781036519478) (lf 7449731147) (lf 7449731147)) (node (lf 132507124957392) (lf 7010510420318724866056) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 81000833945388945089052676) (lf 136350717116423) (lf 6272631663363885400096) (lf 81000833945388945089052676)) (node (lf 7449600047) (lf 589852) (lf 7449600047) (lf 7449600047)) (node (lf 118761551593620) (lf 1053958868151468104) (lf 118761551593620) (lf 118761551593620)) (node (lf 3187075) (lf 7674521151578461880332) (lf 3187075) (lf 3187075))) (node (node (lf 7748434236364146507923) (lf 139647037456456) (lf 7453340380972290916390) (lf 7748434236364146507923)) (node (lf 11585104751532957909034) (lf 119858042454088) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 8523620447) (lf 131955623329876) (lf 8523620447) (lf 8523620447)) (node (lf 3211569) (lf 7305586274501646270484) (lf 3211569) (lf 3211569))) (node (node (lf 85232590831888008332066826) (lf 92369177755672) (lf 8560181070686570725444) (lf 85232590831888008332066826)) (node (lf 57729259987013) (lf 1008918473160097836) (lf 57729259987013) (lf 57729259987013)) (node (lf 16108036264) (lf 5682227753418909384712) (lf 16108036264) (lf 16108036264)) (node (lf 3490135) (lf 7453367392674450538516) (lf 3490135) (lf 3490135)))) (node (node (node (lf 10000343173) (lf 918817896196046872) (lf 7231844337501482516506) (lf 10000343173)) (node (lf 128104447402149) (lf 9372026936926361485336) (lf 128104447402149) (lf 128104447402149)) (node (lf 62127843434573) (lf 9372026953419035902006) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023635) (lf 7305766411889671651336) (lf 2023635) (lf 2023635))) (node (node (lf 81605370723245044590002182) (lf 131950724382764) (lf 7674737335355692335136) (lf 81605370723245044590002182)) (node (lf 1369155862660497424) (lf 1080983764853276700) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 6510288969) (lf 819272) (lf 6510288969) (lf 6510288969)) (node (lf 3195149) (lf 6051252709085342334988) (lf 3195149) (lf 3195149))) (node (node (lf 1237015) (lf 14228185172) (lf 8191327237512327004198) (lf 1237015)) (node (lf 17114325167) (lf 119858042536026) (lf 17114325167) (lf 17114325167)) (node (lf 1843297) (lf 9150639022727563657306) (lf 1843297) (lf 1843297)) (node (lf 3309881) (lf 7969687075554907602964) (lf 3309881) (lf 3309881))) (node (node (lf 4228128799) (lf 981868287690637336) (lf 7969930299621600002122) (lf 4228128799)) (node (lf 57729796874249) (lf 1080983764853276716) (lf 57729796874249) (lf 57729796874249)) (node (lf 130857655943338) (lf 7231790284410349322248) (lf 130857655943338) (lf 130857655943338)) (node (lf 3490145) (lf 8560289130689348747284) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1630343) (lf 9328492572) (lf 7453232287984164061210) (lf 1630343)) (node (lf 32438747504683) (lf 3892674588) (lf 32438747504683) (lf 32438747504683)) (node (lf 132505178579089) (lf 14227767354) (lf 132505178579089) (lf 132505178579089)) (node (lf 139654621749430) (lf 8191264170624869285896) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 3288473609) (lf 1080963975187660854) (lf 7969759141945038684196) (lf 3288473609)) (node (lf 417813) (lf 1117024657037197340) (lf 417813) (lf 417813)) (node (lf 103972048137830297449857048) (lf 116561923440716) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3293463) (lf 7453232280287582666764) (lf 3293463) (lf 3293463))) (node (node (lf 48930482233367) (lf 1144037459715145824) (lf 8560226092389193351210) (lf 48930482233367)) (node (lf 13624729795) (lf 100059450884140) (lf 13624729795) (lf 13624729795)) (node (lf 1013431976446263456) (lf 16107044964) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3162439) (lf 6125057704176870785044) (lf 3162439) (lf 3162439))) (node (node (lf 10625756950164884619280) (lf 9371765728147973521432) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 120410282221763) (lf 1080992560946429996) (lf 120410282221763) (lf 120410282221763)) (node (lf 13503584177088541573198) (lf 7674521149379438624776) (lf 13503584177088541573198) (lf 13503584177088541573198)) (node (lf 3162479) (lf 7231844335302459260950) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 548899) (lf 3506553) (lf 6494019608349008805910) (lf 548899)) (node (lf 8338730055520019054755) (lf 9150503878454858579992) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114362968260804) (lf 1080963973643829302) (lf 114362968260804) (lf 114362968260804)) (node (lf 62129856913457) (lf 7969714090555602108424) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 614411) (lf 11275427912) (lf 7453376403172240179226) (lf 614411)) (node (lf 11068532859376786292772) (lf 1116992771199516700) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1531272257522516036) (lf 1144050653250650170) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 14093884496544902398014) (lf 7674512144379207122956) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3422740499) (lf 119856096297032) (lf 8191291207615796346916) (lf 3422740499)) (node (lf 135801968320663) (lf 12215189558) (lf 135801968320663) (lf 135801968320663)) (node (lf 120410684874907) (lf 8855419056655101018196) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227943) (lf 8560199054298754662412) (lf 3227943) (lf 3227943))) (node (node (lf 119307280490633) (lf 819738698689249304) (lf 7453367415764194721854) (lf 119307280490633)) (node (lf 43435608825923) (lf 112155286896684) (lf 43435608825923) (lf 43435608825923)) (node (lf 66528037642341) (lf 738667312957390860) (lf 66528037642341) (lf 66528037642341)) (node (lf 3244369) (lf 8191120062033862934548) (lf 3244369) (lf 3244369)))) (node (node (node (lf 7158066364012550996100) (lf 119856096296967) (lf 7453376400973216923670) (lf 7158066364012550996100)) (node (lf 1324087980348203014) (lf 9150593950447406153752) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 14027448523) (lf 8634085132875273601078) (lf 14027448523) (lf 14027448523)) (node (lf 132506722107568) (lf 7674593206973476683784) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 79174300680324) (lf 100064886702124) (lf 8191093047033168429088) (lf 79174300680324)) (node (lf 16040468655) (lf 139646433034268) (lf 16040468655) (lf 16040468655)) (node (lf 5973270551) (lf 1008926169741606984) (lf 5973270551) (lf 5973270551)) (node (lf 3293443) (lf 6125012663782550487052) (lf 3293443) (lf 3293443))) (node (node (lf 46731190542357) (lf 1008918476045942860) (lf 7305793449980110340134) (lf 46731190542357)) (node (lf 1564735) (lf 128654135607368) (lf 1564735) (lf 1564735)) (node (lf 6376087631) (lf 9150666041026793046100) (lf 6376087631) (lf 6376087631)) (node (lf 3326257) (lf 8191029990041315360788) (lf 3326257) (lf 3326257))) (node (node (lf 119857170497674) (lf 981877087944785944) (lf 8191291225207982391364) (lf 119857170497674)) (node (lf 44535120453641) (lf 1080976068271767596) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925227) (lf 6493884492663606050824) (lf 1925227) (lf 1925227)) (node (lf 3359067) (lf 7453376399873705295892) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11074117765) (lf 981868290979348504) (lf 7969714100451206758426) (lf 11074117765)) (node (lf 97318121808009) (lf 11274764316) (lf 97318121808009) (lf 97318121808009)) (node (lf 62127843418185) (lf 6711476282) (lf 62127843418185) (lf 62127843418185)) (node (lf 1728691) (lf 7305793433487435923464) (lf 1728691) (lf 1728691))) (node (node (lf 1695889) (lf 918834388870463542) (lf 8191264183819008819232) (lf 1695889)) (node (lf 16174686383) (lf 1053965465221333020) (lf 16174686383) (lf 16174686383)) (node (lf 5973286937) (lf 139646433263688) (lf 5973286937) (lf 5973286937)) (node (lf 3162383) (lf 7231844329804901122060) (lf 3162383) (lf 3162383))) (node (node (lf 100615582834835) (lf 119855827943514) (lf 7969786166841337839658) (lf 100615582834835)) (node (lf 1564833) (lf 1376356) (lf 1564833) (lf 1564833)) (node (lf 53332287299617) (lf 1053965465221365856) (lf 53332287299617) (lf 53332287299617)) (node (lf 3473723) (lf 6051252713483388846100) (lf 3473723) (lf 3473723))) (node (node (lf 6375596059) (lf 1053925882802307096) (lf 8560289163674697580624) (lf 6375596059)) (node (lf 99135754527527676485861384) (lf 1080987063388209196) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315742821) (lf 7969660047360073564168) (lf 7315742821) (lf 7315742821)) (node (lf 3424613) (lf 6125012669280108625942) (lf 3424613) (lf 3424613)))) (node (node (node (lf 9740205138888510980100) (lf 9328721948) (lf 7305676349792728727578) (lf 9740205138888510980100)) (node (lf 90067113590792198824411146) (lf 123151745122332) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1080978823360118928) (lf 119853479051322) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 136905775456473) (lf 8560226073697495678984) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5436219409) (lf 1144014370239397942) (lf 7453277329477995986980) (lf 5436219409)) (node (lf 3691405351) (lf 11274879020) (lf 3691405351) (lf 3691405351)) (node (lf 136904298930329) (lf 1008918473428697164) (lf 136904298930329) (lf 136904298930329)) (node (lf 3277083) (lf 7453250294686092181516) (lf 3277083) (lf 3277083))) (node (node (lf 18143619751945) (lf 1138788) (lf 7453367408067613327408) (lf 18143619751945)) (node (lf 15235375299) (lf 981884780365135916) (lf 15235375299) (lf 15235375299)) (node (lf 6778806339) (lf 1117021358502264932) (lf 6778806339) (lf 6778806339)) (node (lf 3342663) (lf 7231862348601457147924) (lf 3342663) (lf 3342663))) (node (node (lf 15100813457) (lf 83569595072536) (lf 15100813457) (lf 15100813457)) (node (lf 8043708269824413548682) (lf 1144046255204073516) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 140203907735787) (lf 6051225685288554807304) (lf 140203907735787) (lf 140203907735787)) (node (lf 3342703) (lf 7969714098252183502870) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 7305703369191469744150) (lf 1204357)) (node (lf 6778298373) (lf 116558433779736) (lf 6778298373) (lf 6778298373)) (node (lf 114362968211596) (lf 918834386253217846) (lf 114362968211596) (lf 114362968211596)) (node (lf 13577312605488510992464) (lf 7231862342004387381256) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1663115) (lf 123156577738848) (lf 7969903251635556663322) (lf 1663115)) (node (lf 3288719399) (lf 123151745237020) (lf 3288719399) (lf 3288719399)) (node (lf 1531272257522401300) (lf 13690830920) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 140204310257855) (lf 8781316788803793485836) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10403094675) (lf 123154631229512) (lf 8781650068370359042084) (lf 10403094675)) (node (lf 1107986125593821334) (lf 11274879034) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 120410617757850) (lf 9150593983432754987092) (lf 120410617757850) (lf 120410617757850)) (node (lf 3162411) (lf 5682272796012252938260) (lf 3162411) (lf 3162411))) (node (node (lf 972861642219094152) (lf 981868287690506264) (lf 7674755366246876266558) (lf 972861642219094152)) (node (lf 12027628456416746422278) (lf 6711476268) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1621361844068098148) (lf 1044925281758674980) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3391829) (lf 7231979442191768993812) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483101701) (lf 92369178419224) (lf 7969903249436533407766) (lf 2483101701)) (node (lf 100617059377319) (lf 1116976278525476888) (lf 100617059377319) (lf 100617059377319)) (node (lf 13893198023) (lf 1053942375477182518) (lf 13893198023) (lf 13893198023)) (node (lf 1007715) (lf 7674611221371986198536) (lf 1007715) (lf 1007715))) (node (node (lf 139275) (lf 116557561364524) (lf 8191120068630932701216) (lf 139275)) (node (lf 12819226791) (lf 981901273039798300) (lf 12819226791) (lf 12819226791)) (node (lf 12618104422856315781190) (lf 1080983764853276744) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 3514795) (lf 7231817308207136849932) (lf 3514795) (lf 3514795))) (node (node (lf 117108257235091) (lf 13691347020) (lf 7453376409769309945894) (lf 117108257235091)) (node (lf 69823216672799) (lf 112161461141580) (lf 69823216672799) (lf 69823216672799)) (node (lf 140202833862875) (lf 8855446081551400173658) (lf 140202833862875) (lf 140202833862875)) (node (lf 3473717) (lf 6125012668180596998164) (lf 3473717) (lf 3473717))) (node (node (lf 18143888236557) (lf 1080956279747117080) (lf 7969903275824812474438) (lf 18143888236557)) (node (lf 48933703852101) (lf 116554944118828) (lf 48933703852101) (lf 48933703852101)) (node (lf 109412288176133265261609002) (lf 5534689829625983565832) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3490139) (lf 8781541973183208931348) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221798021) (lf 1053925885017407512) (lf 6493992588950267789338) (lf 13221798021)) (node (lf 792726454291169416) (lf 123156577386524) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 101553901283135817486237712) (lf 136347495497786) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 991351) (lf 8191237149027105013768) (lf 991351) (lf 991351))) (node (node (lf 1695879) (lf 981884783653765174) (lf 7453232293481722200100) (lf 1695879)) (node (lf 16174686353) (lf 131948912345116) (lf 16174686353) (lf 16174686353)) (node (lf 53332287332377) (lf 17046683720) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293455) (lf 7969714092754625363980) (lf 3293455) (lf 3293455))) (node (node (lf 100065759912070) (lf 1117012563684425818) (lf 7674728333653995716650) (lf 100065759912070)) (node (lf 1597507) (lf 139649252048996) (lf 1597507) (lf 1597507)) (node (lf 1585320401054597152) (lf 131956428636256) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3211583) (lf 7010483405318030360596) (lf 3211583) (lf 3211583))) (node (node (lf 1318945) (lf 819738698957897752) (lf 1318945) (lf 1318945)) (node (lf 58829979623499) (lf 128649974808620) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584194637) (lf 5682272789415183171592) (lf 7584194637) (lf 7584194637)) (node (lf 3178857) (lf 7231817313704694988822) (lf 3178857) (lf 3178857)))) (node (node (node (lf 92918464454789) (lf 119856096296988) (lf 7305703371390492999706) (lf 92918464454789)) (node (lf 95668988559498) (lf 131948911886364) (lf 95668988559498) (lf 95668988559498)) (node (lf 696403) (lf 123152013983802) (lf 696403) (lf 696403)) (node (lf 136905708339416) (lf 8781650052977196253192) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 14026940557) (lf 1105978) (lf 7453340379872779288612) (lf 14026940557)) (node (lf 3691307031) (lf 123156577386540) (lf 3691307031) (lf 3691307031)) (node (lf 136354006204568) (lf 1053954470105088076) (lf 136354006204568) (lf 136354006204568)) (node (lf 3440925) (lf 7674638245168773726220) (lf 3440925) (lf 3440925))) (node (node (lf 2214797321) (lf 15704580202) (lf 7674737344151785357360) (lf 2214797321)) (node (lf 55531042054213) (lf 1053942375476805676) (lf 55531042054213) (lf 55531042054213)) (node (lf 128658095751330) (lf 131957099724906) (lf 128658095751330) (lf 128658095751330)) (node (lf 3162443) (lf 8191093040436098662420) (lf 3162443) (lf 3162443))) (node (node (lf 2885984291) (lf 954846689523990552) (lf 2885984291) (lf 2885984291)) (node (lf 8634058124478159274122) (lf 981884780365168694) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140203907735727) (lf 7010456377123196321800) (lf 140203907735727) (lf 140203907735727)) (node (lf 3457393) (lf 7305649325995941199894) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 548869) (lf 3506547) (lf 7305658333195195957270) (lf 548869)) (node (lf 12013838499) (lf 1116976278525247512) (lf 12013838499) (lf 12013838499)) (node (lf 44535388872717) (lf 1144014369366425654) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080995317913600174) (lf 8191047997842755108872) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 756683911430455428) (lf 136348502523932) (lf 7969849208440028119066) (lf 756683911430455428)) (node (lf 26941055131661) (lf 918834384642424860) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916691) (lf 128649974808634) (lf 14295916691) (lf 14295916691)) (node (lf 1007675) (lf 6124985642184786214924) (lf 1007675) (lf 1007675))) (node (node (lf 14027071633) (lf 136348502523962) (lf 8560172045895129923620) (lf 14027071633)) (node (lf 93696104730988573316399126) (lf 136350717116460) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 50033349713947) (lf 136353133035596) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244321) (lf 7674728317161321299980) (lf 3244321) (lf 3244321))) (node (node (lf 84122774184073) (lf 17046757502) (lf 8781560002974881234992) (lf 84122774184073)) (node (lf 117111747289221) (lf 119852807700524) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731139018789) (lf 139654620758136) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375437) (lf 8560036929110215540756) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1597575) (lf 3539325) (lf 7674701301061115166742) (lf 1597575)) (node (lf 92370051022980) (lf 981868288362102808) (lf 92370051022980) (lf 92370051022980)) (node (lf 7449747535) (lf 8855392018564662329398) (lf 7449747535) (lf 7449747535)) (node (lf 132507192074417) (lf 8191093033839028895752) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 42334217674757) (lf 128654135877738) (lf 8560262112390119358490) (lf 42334217674757)) (node (lf 7449468971) (lf 119852807815196) (lf 7449468971) (lf 7449468971)) (node (lf 118761551708356) (lf 1008922871206674504) (lf 118761551708356) (lf 118761551708356)) (node (lf 140203706269886) (lf 6493929530858903093260) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 14161207443) (lf 128652189450312) (lf 7305703377987562766374) (lf 14161207443)) (node (lf 171531867439128) (lf 139649252048954) (lf 171531867439128) (lf 171531867439128)) (node (lf 69825498701915) (lf 1117009263874310228) (lf 69825498701915) (lf 69825498701915)) (node (lf 3457325) (lf 6493929535256949604372) (lf 3457325) (lf 3457325))) (node (node (lf 50031738724379) (lf 1143997876691763224) (lf 7674737355146901635140) (lf 50031738724379)) (node (lf 113263053914246) (lf 139646433034284) (lf 113263053914246) (lf 113263053914246)) (node (lf 136905372803241) (lf 1044949471014486096) (lf 136905372803241) (lf 136905372803241)) (node (lf 3359063) (lf 8560145015501272629268) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630683653) (lf 83572212318232) (lf 6125039693076896153626) (lf 4630683653)) (node (lf 819750800901554310) (lf 139648178307096) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040845519) (lf 136351656640566) (lf 16040845519) (lf 16040845519)) (node (lf 679987) (lf 7674638242969750470664) (lf 679987) (lf 679987))) (node (node (lf 385055) (lf 360459) (lf 7453367399271520305184) (lf 385055)) (node (lf 1369121227842879504) (lf 1144030862041055260) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 5973385289) (lf 1080987063388209224) (lf 5973385289) (lf 5973385289)) (node (lf 3293449) (lf 8191048000041778364428) (lf 3293449) (lf 3293449))) (node (node (lf 954846693886673028) (lf 1008922874092453972) (lf 8191264187117543702566) (lf 954846693886673028)) (node (lf 96114251522628260181950494) (lf 116559507652692) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1144037465621479630) (lf 131956025983066) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3211577) (lf 7305604288900155785236) (lf 3211577) (lf 3211577))) (node (node (lf 1279039888305586188) (lf 83567715909656) (lf 8560262136579375169606) (lf 1279039888305586188)) (node (lf 57729259970569) (lf 1144030862041055276) (lf 57729259970569) (lf 57729259970569)) (node (lf 129207851638955) (lf 6272559592575707807752) (lf 129207851638955) (lf 129207851638955)) (node (lf 3408225) (lf 8781587009179482718228) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1122439) (lf 11275427868) (lf 8191093043734633545754) (lf 1122439)) (node (lf 1044931881915941000) (lf 136350717116444) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 132506252353743) (lf 981901273039798330) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114800375) (lf 8560181037701221892104) (lf 17114800375) (lf 17114800375))) (node (node (lf 2214731789) (lf 12214919222) (lf 7305676355290286866468) (lf 2214731789)) (node (lf 12282388643) (lf 16643981340) (lf 12282388643) (lf 12282388643)) (node (lf 53332287234073) (lf 1144046255204073544) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211543) (lf 7969732107153134878732) (lf 3211543) (lf 3211543))) (node (node (lf 1677910037) (lf 15033491552) (lf 7969903260431649685546) (lf 1677910037)) (node (lf 13624713411) (lf 1117021361723605098) (lf 13624713411) (lf 13624713411)) (node (lf 123709958062288) (lf 9372026976508780085344) (lf 123709958062288) (lf 123709958062288)) (node (lf 3547567) (lf 7969714097152671875092) (lf 3547567) (lf 3547567))) (node (node (lf 10625473221738958618640) (lf 819738701776470040) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 113813212455107) (lf 16107044908) (lf 113813212455107) (lf 113813212455107)) (node (lf 1957999) (lf 7231799291609604079624) (lf 1957999) (lf 1957999)) (node (lf 3391851) (lf 8191048005539336503318) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 548875) (lf 3424633) (lf 8191102048734865047574) (lf 548875)) (node (lf 15235080355) (lf 918817893578801176) (lf 15235080355) (lf 15235080355)) (node (lf 114912724082885) (lf 1008906378532159542) (lf 114912724082885) (lf 114912724082885)) (node (lf 1974385) (lf 7305631303900850290696) (lf 1974385) (lf 1974385))) (node (node (lf 106507) (lf 11275427884) (lf 7674728324857902694426) (lf 106507)) (node (lf 59926403964941) (lf 12214255644) (lf 59926403964941) (lf 59926403964941)) (node (lf 1744981) (lf 1117021358502264890) (lf 1744981) (lf 1744981)) (node (lf 69826438225983) (lf 7231790286609372577804) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1543675923) (lf 112159514787912) (lf 8560181053094384680996) (lf 1543675923)) (node (lf 105015642742935) (lf 954863187835650102) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245066955) (lf 9372062994310682837068) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227941) (lf 7674737324360576057356) (lf 3227941) (lf 3227941))) (node (node (lf 119307280507017) (lf 1144050653854679160) (lf 8781650074967428808752) (lf 119307280507017)) (node (lf 116561454579844) (lf 131948912001068) (lf 116561454579844) (lf 116561454579844)) (node (lf 13134568224772871192612) (lf 882780302010253320) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3490125) (lf 7305676346494193844244) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1335443) (lf 3441023) (lf 7453367393773962166294) (lf 1335443)) (node (lf 10846928735012479320070) (lf 123155503644696) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 6375989319) (lf 119858981978166) (lf 6375989319) (lf 6375989319)) (node (lf 132507124957360) (lf 7231871349203642138632) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 81000834017446539126980612) (lf 136350717239416) (lf 6493992592248802672672) (lf 81000834017446539126980612)) (node (lf 11879702699) (lf 128649974579228) (lf 11879702699) (lf 11879702699)) (node (lf 5973368855) (lf 1080980466318344264) (lf 5973368855) (lf 5973368855)) (node (lf 3195139) (lf 8191029985643268849676) (lf 3195139) (lf 3195139))) (node (node (lf 1220629) (lf 954875280248963148) (lf 7674701309857208188966) (lf 1220629)) (node (lf 11585104751532957909018) (lf 123156577386568) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510338079) (lf 136353669906516) (lf 6510338079) (lf 6510338079)) (node (lf 3244337) (lf 7453160227091591118868) (lf 3244337) (lf 3244337))) (node (node (lf 85232590957989897477251082) (lf 92369177870360) (lf 7674755369545411149892) (lf 85232590957989897477251082)) (node (lf 40136939708425) (lf 112156897542188) (lf 40136939708425) (lf 40136939708425)) (node (lf 16644907176) (lf 5903588682303826657288) (lf 16644907176) (lf 16644907176)) (node (lf 3227993) (lf 7674728321559367811092) (lf 3227993) (lf 3227993)))) (node (node (node (lf 11074084997) (lf 954846692946640920) (lf 7305631313796454940698) (lf 11074084997)) (node (lf 97318121824393) (lf 9372062965723380514840) (lf 97318121824393) (lf 97318121824393)) (node (lf 62127843434569) (lf 116553870278714) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023603) (lf 7453340364479616499720) (lf 2023603) (lf 2023603))) (node (node (lf 1187979) (lf 136348770959404) (lf 8560181050895361425440) (lf 1187979)) (node (lf 1369155862660481040) (lf 1144034160575987740) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 8120967257) (lf 128649974808648) (lf 8120967257) (lf 8120967257)) (node (lf 3244301) (lf 6125039685380314759180) (lf 3244301) (lf 3244301))) (node (node (lf 2080579607) (lf 1053958870366240852) (lf 8560289140584953397286) (lf 2080579607)) (node (lf 140200551833775) (lf 14631108698) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332690018385) (lf 9372026973210245202010) (lf 53332690018385) (lf 53332690018385)) (node (lf 3359035) (lf 8191048004439824875540) (lf 3359035) (lf 3359035))) (node (node (lf 6375612447) (lf 1008889885857513496) (lf 8781695125257353756746) (lf 6375612447)) (node (lf 57730333745161) (lf 1117012562409111596) (lf 57730333745161) (lf 57730333745161)) (node (lf 129207784521898) (lf 7305577260705321746440) (lf 129207784521898) (lf 129207784521898)) (node (lf 3514795) (lf 8781650059574266019860) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122313) (lf 100064618266652) (lf 7969741122048971030554) (lf 1122313)) (node (lf 32438613270563) (lf 4832198684) (lf 32438613270563) (lf 32438613270563)) (node (lf 132506252353681) (lf 1053958868151468090) (lf 132506252353681) (lf 132506252353681)) (node (lf 2039929) (lf 8781559980984648679432) (lf 2039929) (lf 2039929))) (node (node (lf 5435957257) (lf 1116992772206690358) (lf 8560054952304818077732) (lf 5435957257)) (node (lf 303125) (lf 1144050653250650140) (lf 303125) (lf 303125)) (node (lf 136904298930389) (lf 8855392030659290234956) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162395) (lf 7674593209172499939340) (lf 3162395) (lf 3162395))) (node (node (lf 1677910025) (lf 1144037459983581280) (lf 8191327239711350259754) (lf 1677910025)) (node (lf 14161600707) (lf 100060390408236) (lf 14161600707) (lf 14161600707)) (node (lf 123709555343520) (lf 16643981412) (lf 123709555343520) (lf 123709555343520)) (node (lf 3227975) (lf 6272631656766815633428) (lf 3227975) (lf 3227975))) (node (node (lf 10625756950164750401552) (lf 83567716024344) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 129206375243971) (lf 1117021358502264876) (lf 129206375243971) (lf 129206375243971)) (node (lf 13503521126143666798638) (lf 7969669054559328321544) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3260783) (lf 7305631311597431685142) (lf 3260783) (lf 3260783))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 7010528442413815775254) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 8043735262827291246616) (lf 1351717) (lf 1351717)) (node (lf 936861435992506508) (lf 1116992771199664182) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129856716849) (lf 8191075019440519381000) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1155211) (lf 112161461461068) (lf 7674737332057157451802) (lf 1155211)) (node (lf 11068532857727317475340) (lf 1144014369366392860) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1531272257522515988) (lf 954875276826345544) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 115457101795695841518534718) (lf 7969660049559096819724) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 3422773267) (lf 123151745351687) (lf 8560226089090658467876) (lf 3422773267)) (node (lf 855784546461073558) (lf 1053942379637981238) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122060489244874) (lf 1008922871475208276) (lf 122060489244874) (lf 122060489244874)) (node (lf 3260711) (lf 8191291194421656813580) (lf 3260711) (lf 3260711))) (node (node (lf 119307817394313) (lf 83566776254488) (lf 7674728344649111994430) (lf 119307817394313)) (node (lf 4899528771) (lf 116553870278700) (lf 4899528771) (lf 4899528771)) (node (lf 62129454227529) (lf 1044912087619141644) (lf 62129454227529) (lf 62129454227529)) (node (lf 3293521) (lf 7453277320681902964756) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1089541) (lf 83571943637016) (lf 7674737329858134196246) (lf 1089541)) (node (lf 10846928735012479320070) (lf 9371954879332323426328) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14027448519) (lf 8855446061760190873654) (lf 14027448519) (lf 14027448519)) (node (lf 1007735) (lf 8191102041038283653128) (lf 1007735) (lf 1007735))) (node (node (lf 918813498284261508) (lf 9328607276) (lf 7453232291282698944544) (lf 918813498284261508)) (node (lf 11745452199) (lf 954875276826345500) (lf 11745452199) (lf 11745452199)) (node (lf 5570617367) (lf 119853479051336) (lf 5570617367) (lf 5570617367)) (node (lf 3318163) (lf 6272586616372495335436) (lf 3318163) (lf 3318163))) (node (node (lf 5704458261) (lf 112159246549068) (lf 7453367402570055188518) (lf 5704458261)) (node (lf 34638576148527) (lf 136350717116488) (lf 34638576148527) (lf 34638576148527)) (node (lf 8523604059) (lf 9372062998708729348180) (lf 8523604059) (lf 8523604059)) (node (lf 3375413) (lf 8559964871516177481748) (lf 3375413) (lf 3375413))) (node (node (lf 14631002250) (lf 92369178099736) (lf 8560226106682844512324) (lf 14631002250)) (node (lf 57730333745223) (lf 1117004865827602476) (lf 57730333745223) (lf 57730333745223)) (node (lf 61030076604459) (lf 7231754255613330292744) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391835) (lf 7674737328758622568468) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221601413) (lf 1008889888743620632) (lf 8191075029336124031002) (lf 13221601413)) (node (lf 128104984289445) (lf 11274879004) (lf 128104984289445) (lf 128104984289445)) (node (lf 62128917192781) (lf 589882) (lf 62128917192781) (lf 62128917192781)) (node (lf 135255098540210) (lf 7453367386077380771848) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1433739) (lf 954863185621057590) (lf 8191291205416773091360) (lf 1433739)) (node (lf 11879653521) (lf 1117015860944044060) (lf 11879653521) (lf 11879653521)) (node (lf 8120901657) (lf 15704342600) (lf 8120901657) (lf 8120901657)) (node (lf 3211535) (lf 7305631306099873546252) (lf 3211535) (lf 3211535))) (node (node (lf 819738705199775878) (lf 1053962168901124186) (lf 8560081977201117233194) (lf 819738705199775878)) (node (lf 12819243169) (lf 128654135607396) (lf 12819243169) (lf 12819243169)) (node (lf 1585320401457315920) (lf 1080987063388242016) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3506491) (lf 6125039689778361270292) (lf 3506491) (lf 3506491))) (node (node (lf 4228112407) (lf 1080947480969183256) (lf 8781695128555888640080) (lf 4228112407)) (node (lf 1663051) (lf 1117015860944044076) (lf 1663051) (lf 1663051)) (node (lf 7315742797) (lf 8191020976244990836744) (lf 7315742797) (lf 7315742797)) (node (lf 3457381) (lf 6272586621870053474326) (lf 3457381) (lf 3457381)))) (node (node (node (lf 9740205143286557491204) (lf 112159514787868) (lf 7453250302382673575962) (lf 9740205143286557491204)) (node (lf 90068884478223274941366282) (lf 6711246876) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1080987069898670224) (lf 1053962166686400570) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 136905708339416) (lf 8191327221019652587528) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 9731940489) (lf 9328721978) (lf 7674638258362913259556) (lf 9731940489)) (node (lf 3691405335) (lf 112161460944940) (lf 3691405335) (lf 3691405335)) (node (lf 136354476007636) (lf 9150593979034708475980) (lf 136354476007636) (lf 136354476007636)) (node (lf 3293467) (lf 7969759128750899150860) (lf 3293467) (lf 3293467))) (node (node (lf 2214797333) (lf 128652189450340) (lf 7674728336952530599984) (lf 2214797333)) (node (lf 1613893) (lf 1008906378532012076) (lf 1613893) (lf 1613893)) (node (lf 6778806307) (lf 1117024657037197412) (lf 6778806307) (lf 6778806307)) (node (lf 3408201) (lf 7305649324896429572116) (lf 3408201) (lf 3408201))) (node (node (lf 123156108083344) (lf 10201022488) (lf 123156108083344) (lf 123156108083344)) (node (lf 8634004080183119200394) (lf 1144050653250650156) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507192090831) (lf 6125012661583527231496) (lf 132507192090831) (lf 132507192090831)) (node (lf 3375473) (lf 8191075027137100775446) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 7453277321781414592534) (lf 1335429)) (node (lf 10773348923200854310916) (lf 8855392002071987912728) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1695823) (lf 112162400469046) (lf 1695823) (lf 1695823)) (node (lf 13577312605488510992432) (lf 7305649318299359805448) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1155085) (lf 11275395172) (lf 8781559990880253329434) (lf 1155085)) (node (lf 4228259887) (lf 6711361564) (lf 4228259887) (lf 4228259887)) (node (lf 119311307530437) (lf 1080976068271767624) (lf 119311307530437) (lf 119311307530437)) (node (lf 140203773386943) (lf 5682272791614206427148) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12013707411) (lf 9060515912) (lf 7010528451209908797478) (lf 12013707411)) (node (lf 1107989974220062870) (lf 11275108410) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 999919527894007962) (lf 9371954912317672259668) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195179) (lf 5903633724897170210836) (lf 3195179) (lf 3195179))) (node (node (lf 972865490711134344) (lf 83569594826776) (lf 7969903271426765963326) (lf 972865490711134344)) (node (lf 113263053914246) (lf 589868) (lf 113263053914246) (lf 113263053914246)) (node (lf 1621357445551784008) (lf 909818392448942118) (lf 1621357445551784008) (lf 1621357445551784008)) (node (lf 3424597) (lf 7305766418486741418004) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4630585349) (lf 83571943768088) (lf 8191291199919214952470) (lf 4630585349)) (node (lf 6715398561535624495238) (lf 1143997876692353048) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14966972619) (lf 1080963973644058678) (lf 14966972619) (lf 14966972619)) (node (lf 1007699) (lf 8191120055436793167880) (lf 1007699) (lf 1007699))) (node (node (lf 253969) (lf 119856096297004) (lf 7453277327278972731424) (lf 253969)) (node (lf 16040452263) (lf 116554944118812) (lf 16040452263) (lf 16040452263)) (node (lf 12618104422856315781142) (lf 1117012562409111624) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 3178761) (lf 7305604284502109274124) (lf 3178761) (lf 3178761))) (node (node (lf 117108257235077) (lf 1053954472319729740) (lf 7674737338654227218470) (lf 117108257235077)) (node (lf 11732412989545260630046) (lf 13691584588) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 140202833862863) (lf 9150593986731289870426) (lf 140202833862863) (lf 140202833862863)) (node (lf 3506485) (lf 6272586620770541846548) (lf 3506485) (lf 3506485))) (node (node (lf 15944730714125) (lf 1116985076766146584) (lf 7969930297422576746566) (lf 15944730714125)) (node (lf 57729796874309) (lf 14227767340) (lf 57729796874309) (lf 57729796874309)) (node (lf 109412288167125515646877738) (lf 5682263782215928414216) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3539291) (lf 7674755343157132083220) (lf 3539291) (lf 3539291)))) (node (node (node (lf 73735) (lf 1116976279532273688) (lf 7010501423015074758682) (lf 73735)) (node (lf 1044931881915957412) (lf 11275108380) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 101553901350691461298487312) (lf 139646433034298) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8121147447) (lf 8560172030501967134728) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695919) (lf 1008906381418037302) (lf 7674593222366639472676) (lf 1695919)) (node (lf 1080961229026295952) (lf 136347495727132) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 66526426865737) (lf 1080992560946430024) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326223) (lf 7231862344203410636812) (lf 3326223) (lf 3326223))) (node (node (lf 100065692762246) (lf 1144034160575987719) (lf 7453376411968333201450) (lf 100065692762246)) (node (lf 4765294659) (lf 15704850538) (lf 4765294659) (lf 4765294659)) (node (lf 123710025179345) (lf 136354475212896) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244351) (lf 7231844334202947633172) (lf 3244351) (lf 3244351))) (node (node (lf 53328528793629) (lf 819738699897421848) (lf 53328528793629) (lf 53328528793629)) (node (lf 99739700883462732043010058) (lf 131948912345132) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584194605) (lf 5903633718300100444168) (lf 7584194605) (lf 7584194605)) (node (lf 3228009) (lf 7305604289999667413014) (lf 3228009) (lf 3228009)))) (node (node (node (lf 92919001325701) (lf 123154631229468) (lf 7453277323980437848090) (lf 92919001325701)) (node (lf 1053937981793255562) (lf 136347495268380) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 6107603027) (lf 15033172026) (lf 6107603027) (lf 6107603027)) (node (lf 16712007896) (lf 5534689831825006821388) (lf 16712007896) (lf 16712007896))) (node (node (lf 10805715081) (lf 475147) (lf 7305793448880598712356) (lf 10805715081)) (node (lf 7986405399) (lf 11275108396) (lf 7986405399) (lf 7986405399)) (node (lf 136354476007576) (lf 1080976068271964236) (lf 136354476007576) (lf 136354476007576)) (node (lf 3490077) (lf 7969786150348663422988) (lf 3490077) (lf 3490077))) (node (node (lf 48930482233353) (lf 15704612970) (lf 7674755358550294872112) (lf 48930482233353)) (node (lf 55531042086981) (lf 1080963973643681836) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731139264581) (lf 136355146301546) (lf 57731139264581) (lf 57731139264581)) (node (lf 3195211) (lf 8781388850795878055956) (lf 3195211) (lf 3195211))) (node (node (lf 2886000675) (lf 1008889885857742872) (lf 2886000675) (lf 2886000675)) (node (lf 1679437) (lf 100062269489206) (lf 1679437) (lf 1679437)) (node (lf 140203773485263) (lf 7305604282303086018568) (lf 140203773485263) (lf 140203773485263)) (node (lf 3482023) (lf 7453223278585886048278) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p39631 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4de602f9377876a0e7236cc6d901994dd63c8845ca54b4a9406646d98db24c4403a46df8dbe03329b9c5b707c94dc698887948d67017c359536f8daa0332987c0cd0daa205c987536da54208c29b5c16f25654d769ae80cc9007207c4018648a67702ac99d8718a6d3017c01e8070a6cf0ca419f5365a6221cba9b1c16901d60a7495953618aa61182959c05f25d21f0c38c822f0022001495952e980be1b1c37692e8a5bb4b7411a535f8d1e0d129aec6db0ec31fc43b0535b8c560b7a95cd2b903d94d6608981d101260ca418181ab269a4b7c37952c3802e033496186aea6af1f0c392415980d205623b5c8090ed51dd63b287748daf1b5c0665355856a18b29a9d31303cd4d461018220a69f4c44367534d8226054a13ac32904e94d2e24085230a154a4e0359292a693024c13a4751903e1d429a3d2df0e0d4d163f88722a687019c0268101010d4d0613b933f81564cf6392933b8f861b4a99cc09701f64bf299bc1f30add4cd6345880d103e207235ec6bd0f454a4e1589292a66711e42ac5331905a1ede40f87b6901f2044407532f8dba0332996c7ad0f9e20c23cec81f0f394cae38e9241058d4ca611e83188d2b19842968694a64f0c944f55325809603dc03392eca64703e494b4829905620a494053218316022298fc43b01c14c760268088a63703dc96c5319819a4b0c38f5317902e1c72926c04f24994c564048714a6271c1c988c8090d854c2e031930aa61f1cac166474f90561d3a986c71f25ca0b2a985c03b00e14c2640c86cca60f4a6c16551f58c921a2c8fa8800a60b4c0434a5303a5024c0634591f510514aae32492ab0fa14bfe07e92fd80aa02d297dc09300c607fc97782770e264be640c871ea5bb4b7438a52f780c64bba97ac1c9037a033405686d5102e1b2a96cc097009602d235cca7904362b6235bc775019a1ae436f46ad8e221c6435686b70d7e1dcc96c476f8db20332359c0cd0daa1b6435686b30d7e1dbc96cd2d900e94bce404876ea5e31c643e18772a5df07fc11852ed82c2021291dc04d24754bae03080ed02de033436a86d90d5a1acc35f86e925d301c40018152a42b013c90a52e781560b1c36692e590321cb2971c09d25c310d407052dba5b6033296fc8090dd14b7640486d8a5b71b6c91c81528e671adc39952d9800e0e7294bc097252d4b5e3a286e5902e1b9296ac061007a03ac0b4929980e2033494c86bea5a71fc437a52d1a4860b1a957d2af0e214b3e0e88152a59b019c04252cb902e1c42964c06701054b1e40c86f0a58b205c3b652c390321b5a960c70303d14a9695286dca57f018c11781e70e22205c38152bd83ce4aee06692b9a5321c0a0dbc099036d4ade08d8156a56b1bac3f88716a567054c03892b18dca4abe40b86bea55b1c14370c8190dc14aae41588008457026c11552a980964a9e0c58084a45b027491652a5845e4a8e35b87188fcf207c3f352a18e32033435b86dc84570ae414042238446007c11541b9813206e294fc1ff045d06e609181b8a53b0b1c94dc0cd0e564a6640b86d4a52f014c05a529581a60d42949c203047d022603380888ffb187c35dc6bb0ff94a46290856aa51f196c34991e9a3d219ca946c051240d4a2e2258414a51302640dc525989ca11642cd9258a45f48bc3a7420d841a083c32b46bd8d7a2052943c081033d4a160f18558a507069c0e152818cb649d239cc81f0e7149fe334867aa4fb081c01a527b8ab211f43e4879f092d49e633186948e8720ac3a152778f3a207c3e352758d021a52917c82b0e6d1cee345922f0e7520164028648a4e711b431952718dfa1e7e408879ea4df199c351526d8f361ed641587b4a4d71e6c3d3c82b0f4d49a69318656a4cf204439d526585ba0b540705263805e00c42be52618cca13440a884bea4bf0ae413e4769856e09fa1c0c381002e1da440b86aaa4bb0fc420a525b8d021a4430e882910561fda92cc67324af155c23cc80f10221f22238c47101aa11e292ac4c724a711f424a5179803a00c41c54f099e120a448bc5251840a09f2927c06702020954041524d80ce0964044524b813a10f41b683fca493046c0a05247a48e39c41d98e62a48f48f473a83b71cc1491616592438e22490640b872a8eb7205c3ad523f81aa07da91ec3c90762399a91dc06701fe064404252398fe21baa91bc0d901ba00d291ac5db24671644918c68b0faa48be4088820840f081c1048656873f01b421e839ea45b10fc1fe43a780da0e9a90fc067020e487a915c62d0c6a0ad4914c44701c1489e21c8542a44b3f2479a84b51f75117e210845ea44703fc0c581f6a44303fc033921f832e021290ec6670cf5486e2b19219887211da90bc06702020954043521580ce096404352138eda205c3c85211856a182a8fec09d06ce47f2907c437241b01b4905c3650741482621b8476a40f019c0818086a40b158c901c4390a8d480603391faa3ff019c0818084a3fb103c21a83f4a3f710dc1cf51f98d0a0f742eb91f78a121a2c3da91f59056206a8f9c2bb050147c6105827ca3df20343e9c81f0fa547b634285e5052a1a2c39387ff104547ae34283dd0a1947a640591e7905620a28f2c4f50cf506d609581b49a37133c2648d1aa3c712142438034a3c3082c15b8246a3bf1a1429184810a11477626784d3181d33de22a845919ed) (ReplayFast.packedGroup 6 0x33607c8069255102161cd8085045e4f9414f80cd0d6a41b4760907720a2023c14381ff04ee1b7497646b583a61ad403186c31c763bd485d80ed007206f40be86cda6a601c2361c091053e0ca497246b581220a7c8908e33216e3bb419480ed037a00e414386b4819b1bd483b8ef51c764adc7c88179037e448471d80ed00c6074c048803b053e4c2c35f86c10d86205c40c88090daa1b3439780cd015a0b341ff841f0c1e11349ed91648deb0a7c04986f520da380476081ff01da0a1c95f46f581264adc14f81d306521bd4972c1ff25ca09ea9f3cdd1037e36e237ac0931dda3e0c1438111037e09e437a81aaa56f01a40c292b6845f08bc9f2d07f22524f869a391528e2b024408881bb035508be042839b0e2a38ec117835aa71b15541e5938ca7bb15e401a422fa24203b4031829f012e03e40ab8161030a3e4417c930b0d7e205c388822f03f64bf487447278ffe1c9a38ac71506b54f5e2728326a5ff073407681ff00c6024c14f809702ea4c2c35f86c3102e202436a871d0e0e1cbc066827703da0b34142845120c64bfc84d538782ea06ec9b3c6eb03cd1c56049829f010a0e6c9b381ff02ae05840c2871510121c8413d83291c023d249da92af00c64e1a9dac0ed26154d9e07c829f010a0e6c719906d00be03b4194815702c206147c1803b00e21afc40b871d0dd1055e034815701f24d9a9c0c0f901694d9e00e80b5812e02d29a6c0690316055a9a3c2a90e3f02440ff832904f61c7c40c875d03a60be49b34085873602141ad533f821a046c379932ba65606f40dd8e92a6573b640df8f628e4b024c194827b0e4a1f0c36986f3000602aa976c29f25b14b9639088090e2b1c54031829f270d4b6607882c6a57f4cac13b52b985f24f4238cc287050a3b8a379c09303a60ca49ee81aa8de303fc96c46eb81261c2438287f110321c8c37893808dbb4b9438f408580d2062c0ab801d01091ad699f8278810b01a40c580ff01090e6e379839b225a45c48429159204a0a740e881ff0d6a4304078931b1e0606f417e816b257d1ad60ff811303a2024414e80630d6a3c0c14382770e42202438a82fd253d1ad614e806305fa4a7c38b87f10dd6054c0b393231f410e6e1cd907f2252454c80f809103a60ca415481ff06064f821cdc29f26364f5c95c907720323bd404881d302260c0c074839b21d21ad485d81bd02d6074c959934703cd1ad6027806701fe4bb418192b30dd61fc438b93b4873703a4031806703f60a44021822f0e321c443e188170dba1ad4369872b019a005c05782cb06ba0e6c226915f23f6459295cc29f012607fc9a692b91fc14d360ff809300c60a7c18193e5060607fc0498063053e0ca49a6827aa7cb3b041438277269b4d3439053d7853e448483690091dda024c0e9832902260a1c13c87250f861bdc0d581bd037e42dc9e6d23b1f054ed6031829f04694d7612c8220a69b202438a929ea5730ca413d872110121c54031829f279e4a7a959c1d300c60c0c9a652278ac6489a379c6f327ae4212905c03304514656038803f241646528a3d3b50aa64ae21d0c02300620e82379d3cd256644a48908e3320da40249e785348dd3024c04b827b03fa4bf486e45358226074c076805f0652024c14f86f3036214d48a386e902d242dc07c935c8dd3074c02f829f269a1ba4404875f26cd4d760b0817127be451229ac5370a6a4d741a346f380be1bcc40486e9269a05a40b290b727c74c8c7c152b3a79a4f3c95953d98aca11da959c2a927b2380483f8fe101da075c9b192b320a205949918f48a7b30aa404881d327b20ca40ff93e184f61c7c40c875d26cd4f669ec9152a7bf15840fb53d98552074c9ec53dd8dea09ea9a2c5f50d4d1bd69a286f4a7b7041c23a53cda79a4f5c0e993cf27b644a48908e3320120a7c076816f26ce4ba43b1c7c30ec54f6e0e982a927b6391480f8efb02de039495953db8552074c9e893d9a03238ec9b5c0ed26d54f46154806303a64d9c9e8929ea7af44b48b88e4f204a0a74076816f27ab07449e9c2fd25654f4638a88090ebd4f3e17c82fb20114f3683690851c0241fc7f082a9060603b40b781d725651e163b28784a49f013c9274083809a020a377c8170ddd4f2e94f827125a14cee14e80e9253e0a1c99d53c9811e03a4148804301554f1e087816302a54f1604c93aea78700c400e838e810f019c0435217809e485a9e0c447271d4efe0aa812ca6334c6413d51f3813647ca9dec05123fd4eee15d860c8a0f141c8fa53b9852203a494e53b781fe4b329dac0f5084a033236dc6db01994d660319358a7670404012801f27554ec6084843701c147e624091f8a75f04249d6c43901c14eae12d8086a54f01a49534083830e020a9d4c05f25314e9e30b845ca74b4b1435f46b780be025435b9376a6f7017c9bd53a380d60e929d0c4a502854e7e9a381eca73b0d8c9b9539b80be05f40388005045d4b7696e80cca7330a8c94f539782124e523bfc8190efd4e5604d82af01c10fe604e83f8a727017c06686d5102e1afc03a800526d94e4608281f6a483069c41c476da4821db21fec09d07f94e3e03582b101c14e3603c938ba62607b29c4c54d08c14e1e17c929ea70b10e42a5538386064aca9c0c27b002206aa9bfc039015d4df69888720a6f70b34921929ea6ef108402f836326ed)) (q (ReplayFast.packedGroup 6 0x47d29cdc03901d20a1c14d82c70e5e4c44038816f26824022958d2b100e14d8e0fe92be86d30dac1b48656a2e301c49589250872b09e497f90dc84f30bbc9f14085810a0bcc13c839522e241fc8a982a5065207fc9b1827aa7334c04348538d81fe064402692c8a70f06fc9784395872a0d6a9b9c82126971f342ab5199853a03a4021829125cd0e560428279269641dc1ca8ef5062e03a48ac81d301220a7403182f326e638ec01c93870e264a8c96593090d8e4cbc395807500e2107c166937f0306113c056916722ca0ffc8cc810708e54e1e14e82f304694dfe0df8f9126f706149a053798f1e20829b9c0ff03164b4696890e926df013c96652d181d20a740fd829125a208da9a5c279053a0e5404282f303fe4d2c760828726db4d8c13b534b83fe0a749a593638e424c5411b5361a62a497a9a5c27b04ee0ca41438f02872b09e41ca917127c241fa8cac16924a10e5698d8279010a0bcc8ca907722b238ec0e980ed072a42ec40b92a920323e44029934b02c206248b3930322ca4d4e07e80b4a6970bcc40b933ba68240621cad15903a6024417993231f2204441ca81fb21d24bfe02a9380a33315842b29169084a45921cad3231f2200ec076829d00c608dc38992a30d8e4cbc20f80750d5e0d741ca83a722bd465613c829d2636018c04282f301264cec97f8e4f210a43040768817039208bc92f90251f424a8c03486c7265e107c9a08161031201e48ca919f0772466297fc1ff053a0bcc92f87130e2e4a8c97c87090e961b1c13d83291c02414407692ff102e07347a48fe1268205840c4807903da4f5c84e53418236056299dc2f32682393c92f92a30d8e4c8c99d8fa0a6830bcc0ff829d24be1c4c95192f90d8e09ec1948e0126463d2499dc17927694c2e99d827aa5e304443794317862e193c18f475d846a1ba6978839c8a6b19c41934279810a0bcc836912d224244a419482a50a6a3bb414382790e461d849674535a0da44b40e99121054a0ca4894808505e6025c98d8e3301da14d480480690dd242dc19f930b0eba3e0c97c8053023609ec0fc81fd006a482c86e46e9a0da074c19480f9054a1ba499dc7230ec20cfa8a3c0f5228d4c2e0e49386a60b018c9e5530380be4e3295fc29b257d1c961528724a417008490552e7811e4b9a97ec08f26754bee04793b8a5eb018c9b652dd80c64b72977c68126094bb607392f4a5cb013496652d581d64e6a35bc4290d6d4a7e14e937a8d5b0194356528f83964b52379c2a50de509d60498274a4f310949b05247853e0b3291ec09526e520ae04a939c904f019494f48258d024c0a411c593248d207e0e593c6903b01b49d5481980da4ec240bc1cb26c5204621193789013023c9bf480585464bea3ffc681251d1fd634092788fe70f2c91e407580be01d2038c05f00e101de02f807680e7017c039407980be01e22dfc6830b7d16f634185bc8b771a0c2dd45098d0a14220d5c091035502be04780ae84ef024c13b41ad812206b20d8c09103610e76032839c8157023c05543e1812a0f820d7c091035d08ce0318232846f018c11b423180c608c211ac0630469054e030815287bf02541ef43e3812a0f8a056c08f015902c604780b084f7024c13d43e5812a0f92348c6810d210cb6343832c8a1b1a14286450b8d0a142a199c68706650cc63438330865f1a1c19746938d021a4a34bc6810d2d09e60498278810701a404147f1902220123d5c8110f551f5640887d48fdb207c40e4789903e1e2237dc81f0df5005e40480168fbf20243ef47af90121eba3a4c8090e911c3e404870e8dc7202437147cf902e4dba355c8170d551df640b87ec8ecf205c3be47598ece1d623a0c7670e811ca63b387288e031d9c38047cd8f9e1f323dec7cf0f791eb63e787ac8f471f3c3d1478f8f9e1e3a3bdc7cf0ef51bfe3e786fe8fd71ffc3f5478d8ffe1e323bcc7ff0ef11f5e3ff87d68d6320ac35847e590561f923b2c7650fe91f8e3b287e28f331d943cc47c38f861fca3f0c7c30fc11d363e1874c8f831fc43e047b18fe21ec23a5c7f10e951c263f887088d5f2064357468b904e1a2a410c8250d15207640e868a9037206c345480790461a2a400c8210d15192640386488d63200432440178d62005a357c6af002d1aae35580168d9b03ac02f86cca59f0ca40e982a5067d4aa602f81c901da05d401d81bb0d99497e0319398a4a3044c03092ce8e2b072438a521b886e4e8a904c68526951a5634086948ed3026c3b451fb8136497a8f8c09b24a1478603691fa8e3b040c9044711820e486a1fac09d07e902ee04b80ba847f01ac11f43f7813a0fda1fdc09d07f5091e0358246848701ac121424180d60902122c06b048909f604d827c84ff026c13f428181360a0237ac09b23e10a0e04d828282bb01a40ae415f80d2057a045c067011502de04b80b68173025c05c415b80d2056a0dac099036906ce04c81b2874701b41d143a580da0e921cfc36d073d1b5608192148d87014491046b580d647821cdc04b01ee4b32066c2c1263d02161cd8085019a44b2117c0f1053a018c0ba930b0d7e205c38892ee819b0d6c8ac81ff210a02448b8829d256e3e840668f0301d20a1c02081bf2681033684292b71f4245640ff809122e20a7404b80f9019a393c076815702c24c2c35f88170e3a09dc14292fd21f9) (q (ReplayFast.packedGroup 6 0x14228ddc063053a024471d803900e21afc3e7841f25961bbc9ea9019206a08dc00881590062046c1d38f9122be06fc211842f035a45948b48503244d40d617992b71f220bbc81a90e8a35f055c84d5143853a18542f7509b9f5a4e0284ac2c12451423622183a4a06b0bcc9ed4fad80a601547d646f182ae1bc4026804f1f5b3e4417790e88d9f1b8c36746f182ae080483b93b70316406414e822f85fa494437692a30469077e953901882af08040ff8157050e03a404992be82af055c76081df02c208bc9fa817d07363802117c16101f24c8c7a48179226e38020efc20102ae3b04042822f01e20e5483180550de203240e58fe1263638047d680b501fa426c81a81df017649241ff8189213a0f2c03c937108b540d608d8159031242742aa83cb03de4c4c03c4fad83fe03c404992bf05120a7419a8f49276a1afc965931724be09ec17a832f0e9e366c40d4e21830e4b32378c0f1072a418c02a8093263638043788f49252e03f484d8fad260601c403c909d007e0ed4846933d21291bc6078829d00c64ed435f86c50d8e1f3c3848733016a07b416680fd08a2426a117c1571d8241443788e0122864bfc83141578402055c710822f02c205ac0bb8eab26823a4a117c1ff01e24eac0e4829d278e40d46dc822f1d26016492481891e264c0c78891af007e3c148dd93e300f146ee1dc920f1e1946be078829d207b4f8c0385035a78e07fc07893ab03920774027940b265639be0c392489c43055c1008085263638840be81c901e239bc029913d252e035407e91af26063eb40388079007e0ed481a811b207a46c60c48158a07b46c490691bca06b40bc81a933d207946be81d91af239a062492451af81e24fa40388079007e0ee48d7920d23754fa614e93e2a73b0f2c2aa8079228f4c4c0f44fad81e2024c14e8063273939be8a181c901e2024c14e806325523de402a80b501fa3efc9ce8fac9c4338840b0816b02ee37ac9a08dd09c4303c41ca8e2100aa024c0e4829d00c644f46f5940b037602d46e880d501fa39a48a38e6d24920624735855503da4fa43078617280e39baa05c0f1053a079c3839409a62a4bdaa03c69f27d9501617e925090830a2c42054038e2a5006171832ca7ff183c2d64201a0da080489053fd81fa00dc01f914522e94fc69f8842300da45ea9fdc74f10353eb607180d500f23eb41da920d1f694fe6019838ca7ef434c36353f582ae41429f9c3cb00f1491614e8615248a08c29f8c41f084e4fbe07082c1230d4dd63e79374a7db0b0430553e985361c2c869c73305991b4e2e7857b0451055e10081ff05361b4c076815721a63b64143803904ee1c8498893e500e1434e1aa808482af1b4c0ab90d327cb05e47b18161274305bc9a08ff0a1a7055c36980ed040207fc14d914321664f9489e8ff102364fa407e90d12742062486983cb00f21afc965823727d70bcc0af53a181fa434408d805502b60bcc92f92a30d8e01c403c803f0796431c9d090d2a7d3450c859805501694f960ab86d304020a6c7b193b527c71afc9f0d2cb25ed4f6e0ad93b1805e08a20abc6d30402055c991817927614f5e1038228a76303b41ca92ff1ef14e6e98880749fff1114906415782ae4bfc8a181ff053644f47ff81851ef24ed435f92cb046e0bcc9c092e7803a057a0abd2ff02ad3eb607693b500e200fc7d64157a28607fc14d932327363de49da86bf259608dc1798156a28703b414d828525cd1b4e10081ff01261b4c8a193b11db20a1c07492bea76305849d880e301d236e49b78ee305de48ec74953b183fe024c9d893d71b714ec60b080ff26de4ec29ebc287257d450e369816122860e6c70851438da64ee49919142a77303e495ac161226d1c6621192f48da7080436980e301d24ad476c8db90e32013c95393c6a7470d7c1ce471981d207fc14d87191dc609dc3909315046e0bcc9e382ef256e3a4a9cdd13d1ffe0bbc79746d3840207fc14d92b527723b64708828704ee1c849ab93150da608dc17993a3273644f47f893cb8236056a9d1ced926564e8c7b153b9a77236e41438804a77348ec07f93b1009e4b340c593c7050e4ee29e3d13d1d554ee60ff829b04ee4d5c369913d1e5e3aac02081bf01554ec60ff93ab81260e5495f82871dc54e8e02080aaa56b080495a80532646384407b92cd2737061c9cd52b5a56a4c6c708530d85364c3413b539ba27a3fc295ad31b2287374417792ff1c4144f617e925f256a494289bc04b259940263da85089b3f03dc04345258f6a14942844201840242dc07890091c66367c02f80f103920a6c049817d072a437402a937d1f064e6c01f9137016a03f48a1913d00f24e7635f86c50d8e1f3c384873303da1144166539b80be03c414d809300e21afc36286c70f9e1c2439980b503da0b3407e845122854df60e481bb00761b329b1c0fd228b104c05b513d87960ed48a2913d267b12941b2838ea5cf07f401e827726fa01c2804c201216e03c498d8d9f9dda06f4143829b01264b9c00292be9083010c0fe80ab267a09da1cac093050a4d8a100c3951dda03a4143829b04023e0c0df804125cd12be0bc807085ff013c9db42f7864a2102100ceed01d20a1c6cf829b247638cc01c939b02c206140c980712012451435f86c10d8e45c498b93090e660bdc17f8277015e0b2c25782010bba) (ReplayFast.packedGroup 6 0x418c9278195213a497c38b87090e9607b426783268a4b0a8c0ff828b26d907a615181ff26363b040f48fe10316493c831828b226d07a615181ff0606075c0f48f49271a095492f90630e260a2c97c827683d30a8c0ff810f02a6061637692a3046d04660ab82a303fe024c0318085030a456c85f916720fe36447278e1106521bcc39286eb04f6046414781e90e464be496986d7103614940d7507f8546210483f921721f941fe151884103fe4e1c9ac915f22ca061c927907f2165459e04f82a303fe06f49958e1121820134194827b0e424b7c9598ff1267e061c0a0515b854607fc8bd91671c9e0ca49c3915b04f5459e151884122d243f412a804f2642459a8bfc2b50c4e0b7a8b4c2a303fe0ca4379827b021a1c8498a9169269a0bcc92f517b813e0a8c0ff81bf22ea393c9f38279865209ec13c8722a2eb4d1c7d0804d032244f49249024a2d34f3c92f5167a27a40928b2d07f1ec5457e83f8ff0a2b71c8c6e882798ec209e28a9c1ff054644de13b8721262a44b617c925ea24301a40704185830a055a85fc1d3039243020c2c2a303fe06147818f978652074c17c930a830b4c6c95c8e4e82af021483681851c66055c7768f97224242dc0e490bf00721b32890c08506ae3e5a85fc1bd06ae42da7cbc1851c66055c77680e5224241b489682a5065242fc8948f97216d44a61ac8084a17f055c8368eed010a06f41ac90b684f34b3c17992b7279d055e04281851c6641b413c90b7217e44a401e8156a253072436650bf81f606ec94b8f8284f3021499c827921b941fe15283291f2d08be1ab912c830b41b48908185216e4c6c7768085045e039c0de81c90da3010c14580ab0da21c240f3501f85664eba7cbc1c926cd3bee08092cc830b02141ab81849b4317dc070422fa42e4372100c101226d0616890906d010a44b4194931b1dda061486e8255009e4c8418b93cf161506160fe93872799055e99c90dc810b055c83f808502c20614722816f02f208ba0c2c161030a038c10090bf02ee4b947cb420181c60584100418582c2454c9928efb030a42fc0bb816b045f3e5c9a0901e830b44a4151818502c24eda042c15720fe454c8948085045e391489e901f06aa42fc0e48da105da3bea6d0c0eb0392368407e917f26fa4c0c7cb918121eb046c8d84da1812e03ac0e4806901220a8c03190f522f636843e786bf00e201e49fe83b522fd43d604b80eb03920244151806321ea45fc9fe855100e2461c35f915b0f9d43d607581c901220a8c031937d27e23e5c997811b25464fac92f47198236057a2a8c069019908be0ab822f217e44a48a9907f0546021489e901f0aa2038c06180e701e63bec8bf804b259a061c0c78f9723021c648bd82ef21ea1b548c283b725ee1c6c05b877508260e741af91748e333e5c8c0804b012e019c21b80e105820bbc87a86d5230a19c405b84130b9a45d41e1867f19c11546894907f227a407c85f81c901220a8c38c8187031e3e5c8c081bb0aa23bec42090f522ca06148af5165831e460406a8103010245fc52b83bd076245d4906917aa2bf063c8c0806703fe0a8c0438259230a4bd48af917b076e21d46d0515f883e457c81ac02d074d154603382a300c6025c07b903522f6457c3e7870303d242342a89182a2bf107c07082c1230e456e219908d230540d61518063257a368620f843127dd1c66894907f227a407c85f81c903fe0244151839b1df6061496680d5020645fc38a871922f51c561d0815885eb013c043422f81fe055c8a9912920fe44f480f818b040348ec9668f97009e0bbc87a4185809a013c7cb90f5037e21020abc20102ae06140b0822f1c7605bc0bc82f4889b0da41c7422f82c208bc85d817702d60bd699d8f90845f4ee477a80ff02c208bc80c92d101fe0584179934d05270074966422f82ce48ec7c841858402055c83b8085030a42ec0e4822f1c760a4c77a82ed807206f43664293853a03c40e493d520324aa47c8829322ca3eb49a9429382364c0c8d89166845f42ec83b81c901e20a7419a82ed037a079c3839315046a41dc85d80f1053a08bca029019039206f40f387070dc61c1498492c700c6024438187cf0e161ccc16682c70526113417982f50e2911360de8187031e3e448b381110082500c056813b0eaa1134249878d08111c5683b90bb037a07246d0815b021a06ac370d3fb06590bb614e822f280a40640e480f105da1b840c38f9103761bc60f38707262a08d2370c39b1de90bb677a829d045e501480c81c901e20cd417a839b030e3e440dd81e70e0a1c2c96387330e2a0b1c166832d0bbe1d5439382ef052d08be0e480f10dca1c0c0f381bd03bf4c6c77a41858402055c83b829d030a038c07480ed1dea38ec025822f03bd0616042820102ae41dc14e86f11c764f5480c91af1dea00e403886bf0d824b1496586e105da03240ea9169206a06340c291671f2204440df813b0926456c71d829d2376457c1dc91cd846200541ce51bd888e501a8ddc443241940d671d829d27aa40648de8e3b007201c435f92cb053a4f5480c9035046e07e40fd822921d10bb671d803900e21b0437093090d7e1bbc14e93d52032024403183350f9e0bb48dd91bd803a0562176c18d030a459c7c88111037e06b40d5813b015a02ac23f82ed0926179419687550eae1e343de8409084a)))) (q (q (ReplayFast.packedGroup 6 0x6d2377c6130bdd1bae12b935a86e30bec0a9428f820201443754279823a06ca117c3c90ce2168a05ec1b3036e04ac28b4085850a07f49864083810a020c05e822f1c760d640be90ba845f05840808359217605dc9728f908403024403182a903a64a9205ec08302c2021405e8201045e03ac0728279274237aa13cc2791d824c8c0bc8f4884f309e49919347051d08be1b8820101060584042822f0dde298c70846ef8402038c041816125c908be0b086ef249e038c0b092cd009639bc11780e70de10dc61b8872524763802392ce2106e3020c0b0808506e238047a4924f0e490dc605e8083010a0d5c151816106e2493c6cd4e21817a02141ab923b06e1080689482011c42020a719c57b27b938860be93e49bd705e40be8f628e3f15f432b427986ae0a8c38f81791f4108060418161040209e470886ef14c705ac9a08dea90830c0c96746ef9c2205dc6e84279810a040405e808302c24b9413c905102ee3d2213cc161249e040415192b5265608bc4208f7902ee42ca117ce9302ee3b62100c0bd054607fc0418085040209e41178e0106ae0dc2117c22f1e92059c0bd8fe1213a15949114201810a02f415181ff040209e691d82791c010dc615186ee84f30d5c13c8e4e8403021405e81ff00c6020c0b0820106e238046e8817b1cd604149ef8e6d06ae075421281571c9d0dc6042808302c2493c1b887251e910dc60428083017a08be0b0924f06ae0a8c6cd420182c239a47df924f05de444205ec083017a38cc894817d216d077e1b8836f0cad02f6042808302c2040497280bc82af024c1528329263102f60418f83017a05dc85b40bd810a020c0b0924f21ba3e0c83681fd017a3bb49c3822e817b05841004083810602f40ab8e3b01d6039485d909b1de90646957823082af02f404191292176039c0ef40bd810602140c880eb017a0d6482840bd8106064407280eb0182055c04280bd1db21c7c147c3571e0502f604180e3252e020c0c88157010a0a3c159809701de03ac0ff80bd0182038c03183571ec64344088803b1032432c97b87130d5e0d7c863805722890a3e041819101d6055c0ff80c122523e5c86041918106055c042828f1c020644842931b1d82039c53141919c424c6c76080e720a2064492790630516454a710cf49242e1c961779062851f02141a9828e8de30bbc85946eb84b6021a147c08302ae1bc414787251e090a3e147815703fe020c06086eb00a6038c392913d1c424092392c1ff01823e5a378c28f02ae020c060812f22ea1bba147c15703fe020c0608085051e1bc438f8fa1242e1c92782cf0301ce4302737cf6301ce3a4a6cdc71f1f421c9617790fc8de3393c9788dd0851f1bc40ff8f97051d1bc6377917b26364ae478146ef83fe1bae7cb8e4e851f3e840dd90c0823317ec350408382320214041828f20ee1bac77a835721760bb60e482ec8dd703ec7d680b4851f020c08c907702ae021416191590552074c17c93d503d240641478ef5007201c435f86c10dde4b2c984823700221bac05581ad23da02b2375c1bd26fe42ea147c2a905f20a3c0f4c1fb26d24abc11b4083810a0d4c0414185888a0e9a041c119010a38ec0ab8185010a04640ab907722b2020c0f490e9009e095477a82f902021bac85d81bd0e4907a617c82a903f608dc38b92392566406408082ef03d23e42041c1191dea055c042907722b20be40e982a902020b4404190e9009e1bac85d81bd0de11bae990938d062e3e440df8a5281070be415481fb046e1c5c91c92b320320bbc0418f90830b38ec8ac810120ee0614147d33921d1061602582f9055207ec11b871724724acc80c82ef1c423e4208cc157010a046473781850dd63b0401c8d9b066a0a8c0ff80710d7e4b2c98b925f04f609dc172832f051e4fea375c18522b60a8c9f041858dd60724151818506ae44dc76c41858dd60d5c07d809703aa072406482b30546061486a80692242407c22190d121960ed435692f68dd71bac1ab8f0502123c3481e803900763b647888e932606046c8d88f12a07b0a8c81e4f0585660a8c78286bf2596497c1798f0d00c6024c3e7841f22423c56014815e8e771cec1784f0d85464f1c17690f49e0b01c403c90bf007e00e47828f0d1e2a095c1114f0d87760f34786920f1e2142fe9b4807100723b8a375c3570566025c07d82a300c6024c85f86bf0f9e107c89086e521ea457c9be86eaa2bf03ec94b50f5a7aa3fc285fc0fb217d39be08c8e6f010a055c87a90851d8200e403886bf259644b28adc6bf26d24ce483150f5a10a03ec17c925f25461b1c85fc071006e02d2737c11902ae021473780fb020a042485f93471e0643048ce81bd227a4df49ce90251f4243d48cf507f8d921e642304e6f82ae046415181ff20fe39bc13d83291e0644de01c903c9cdf0a8c737507f82ae04649a3907f21824df494b8fa0a0ff0a8c9918fa1007640f2737d4090e4104660428353023136462ff86a094c70d5c828472580ce095443380e114c60b7c2fb85cc8e471b9496046f38036021a375d4051e5d14962fa85cc83d301347104185839207447f8411982ae021408c90851c0207a482881cd26363b040c28fe10a4a0be40f393610e0d14960e08f49009a39ba0c2c1e920a20a8c0ff8063060614947a48185103d1496181931b1d8207a482881cd0a4a) (q (ReplayFast.packedGroup 6 0xb7a3d4c47d0d0e033c04e809b013212fc7f3901b0f5209c4143828b1006412c81190030ae2174412b917e90e33abc17e8ef28f7f035c01582468eb303642a182e50132230443688bd117e069c23f85230a163f9c17d87590f7d0e5e78a809d01324dfc438851b0a420e5c464487788ae4dca1cbc6790cf64f6c06c80cf012e00b400d847307160e5c43d89471262244c05484531e0e0dec4a54397a7b6130c4b489390d0e028c41087a30f9a44442ab8457027221da053c91d0d0e24e449a83792649028e05189430b4e225a051c0d9019e025c046802d0036026c04c83a708e60e2c05189290b4e2252051c37908a6423c818915d234e3c1c0e8811300c209b413783970732029c05192c290e3036404e80990c9a199c2a4851e908b22d442288df11aa23749bf88d90d0e238c41087a3098a11f424b813910e1235646a887091d746142ac48d5834e237c45a88e30d0e4f92422c8e911e222d478a80d9013a00b404c887111d6140c0d3884509de19ec33383a711ea152c29b8ec1214a12d484c484591b221c40d388b5019e00a400d809911aa199c33d84f5108a050c96681351b7e05bc78e48d591ea069c28180d9012e02642a585371d8e02a49ed88d491d721c406c809d0052006c04d809911ba4dfc824851b0a3a1934328867b09ea4ad40a185cf11d523a619188e8a80707cc0cd53fda3ce1a4a9edc09d012e00b400d93daa7f7179c35353f59d3e0bf475a46498c924fc63d18494a7df1e8c32453e98bc6220249cc5e512714f9e0d39208a7cb206c3da9208a7c7192c2e753e18a861a9a9eec38d09554f6e1c7841aa6e317844614ed39da23b4c1949370a7ab1f5c39e53cf84363aca9e6cf55037a3a129b8c09701324dc476953c783823f429dcc21b11414ed604e809708d210629d5c5730b1523ae768827111d5412604e80990a7a146a475c0d7013a02644ab851b0a7a0d444758ed29da3026c8248ed1037a06fc7ac4ed1a092025c04d8e8903763b4282ec097013602640d380a920ba3ae41428eb6a097412c44149398bc624e29d0c47f092d4dfe04e809926fd21469d08133027221429d0c839026e21ea9cecf1d1cfe06f478f538d88fa132c24b526b8cca05442658135097e49ac24b45bf8ae609c41ee85bea70f1d043d2505d812e026c04c8eb320b60a1c82e537f890614729b8d36706063c747e881c11d3d4db601c8070a6cf025c04c90471e7a070475a5359900e1aec30e47558bb209c419985bd0fd61d523fec7fd100d4d2640387d70b11412604b809b01323adc82481c11e7d4d1e3f585bc91d723ac19c898ca603258c19c88dc9cd710a473552ffa6021a4a310c8070d761882825c1a712ad3d7604e809b0a491b8634386e092ef25dc2ed85d5131525de4bb85d312f13b4e04b80991d773aec97f8f5d037e3b4a75dcebb20954cfe3a686c68eb31d6419748e38bc6238a99ec47708314cee293850aa66b1af424b5331838206ec761532b813a025c20c5325a0c6125298cc5f50c654c2e339880d26071f4c3f6863d0b153aee7a181c11d754bfe0dd81bd1d193b760df8edca5e30adc1058240a5a30ac4101824904812cee5a38b3b06f62caa960c6390c8612f2370c5d904e21b82108c2110426195a95fc7b70f8e156295bc203049a090295ac5610a911aae03181fb0d554ace04a842b0f9d4aa615481db0edd4a9e28c91fca54b04140705297888a0e92924c2af23e124de2cc859519b120a6414880a923f15cc2c7490d923e24341be8936923f0dfc1bc891ea453100c2008e8ea44f1aec40951ed9d2e05c473f51b1a662142a8d7c10701f23a528cfc29d05423e228cec5b70109461e0e88113035546163e68820a307026c15c80e0a303043c0898e80a2f7017401a460981aa034c34f8608a2eb0a6c16386dd269109de14d81fd050a09da8b4c4310739459e06f80d522cb09048adc01f010d456630b82cca2a7048c0af51458562093c16f513783ba1562894c2fb2019444623e84c5092d052e23e814aa1fb14b434a882f8ab21f34418414b898a1a5424b879f105d05160a5801d02891bee37d87c6a1eb120c25350e989de432a86ec64d0cf50e463ea87e887130e240108390a1ab1044238429784360a5a868c5270ab1432e24184a8a18f1e743e985890c861252860c483095542fe3c487c6a17714b434850b785b218ba84ec8070fd616fa84dc2d90c6942261f8851ca10b11a42b75077892e418e3d18820a0a30fc428b503d8dfe2082812c79d0a5a40663e385569fc3120c28b4fad88de15aa7d0c5fd01c13e5e1aa856a9f2304e40e2497386ee105247fc1290365231e47f89730bc6231a7c1c2b923e123fe048809311fe3de6343881b05c61d3c1994f63a66a19ca7a4c2e306653c4e21c846f01c13c462b985be9e1b11fc2864f0580c61dcc97992a30ede3c0e00682309dfb025421687ce9ddb025c07c80e084430074110434786520d1a76cc3f907fa0d9c20e4e6f9db207447374ed99db23f6c0ec90889db3075c0e981db1fcd3b0605e8fe69cdf07540e990289cdb03bc07280ed1df939ae1b183bb1c9f0e749d280749c77041c9d646cb8dca1b2a710c1c10155384601f80ed078e01d26f5c29f265e1d8c19f4d9b807e0ebc1ce93a500e502de02580b694c70ad4314843b0c0d1c96091934c8de3048c0d941b58a22) (ReplayFast.packedGroup 6 0x39940b790389cef412c18f806d00d601a4033903f1cee41048a691c505fa0ed493f88d2a0970c7c81f8fdd0796248a6cdc35f1b35377e06e8dde9fbb01b403480671cee37c425a8e64863f0c7c33d831f207e037406886690cfe228c2d384771fba239a81fc0dd0cf6377e333854891fb05cc6ef431f81ba0c7c2a488fca04f3c7c8138177205305ac6de502780d23c7c03390239bbe059c6e0501b804600640a14f1f82fa05e40b78f1e91fb23f40b080692036402c0b7817d1fed406e06881f6a01701a40338df102d6385a7f3c35106b523f642c88fd063e19bc06e80d100da019c013801909e615248058fe708ee39cc8e0838f236a00fc1d78327267e01da805c06b00d2009c00c8923129a25c41c7837d22760bf48194fdd80d601a47ee48fd9fc6239c18f80dd0a92130c03580690cf2402c0d28987067223f2805c335130e402c4b3501780da01ac034903905fa4502805c6591fe749d47f5d34b10613f8e334867891bf3fac930487990f2237a18fc31f1fe6199c33c85a710b20374068847703ee3f8a7f9cfd11fe32244190883a91c30df44704fe380d2019c7f18ded02d6384a7f1c17d02de3fca18fc66709e619e418f86a51fc63fc218fc6670cf20374068831f08ee3f9e2d388a2863f0c7c9378fe71fe30d2c4734fef909a40627f5c7a70f893f9e7f5806b00ce38d4036913f004e00641c78fe722713fae036806900ce009c00c82fd1bda40dc1c790311fcf0ebc491431f8cce01ac034869f063e239c0358fe705f60bf48974fe780d601a480582f9204d3f8e03580690d42200c7eed14905fa40fa401c0dd01a2200a7e8c06b00d20d2c18b4ef383f61dcc95187e104660c8c2d04ed384b6022a763c29d25e93b060b793d29d5f1ab41184ea98ca2195410a4ea1831e05626f1c1fb157f0aac118498da7361e524b4c0510111258e91b83a692af0354069869f0c1925461b383f4929f073495e494b8cd61a8a4a3c5050361251603081d9265d24fe0eb810f02ce0dc249ac3750cad24ce00f814092630344067836700b600d2402c05b07190b1604a85b703fe4bd411888050e360b143b285ee91d307d44744929888217041ba83f69203201c3f585ba8eaf1d5c3de850a8f771fac3dd48f59db21062478c7e50e6d23a6235856a91c7238c4cf8137157d238e09981391435237e41b8139109d21e6099813710f1237603481590052038246cc06b048200ac07048d5938602a44ca48c9901a1f4c2c448818bc2220245ac37d112f15cc2c4488d8cd60d2c352488186f616642c4487b8cb619ca426c5db09b2165c422c37d218d124632184910b1d1efe1f8841a8b7f179405488070f1a10321cbc4f12195064602b80ba814f1f543fd40a189e619ea046c19100e9020e4808845011a225c46487bf1e2a035c04d80830142220c13880a70cf6199c1a8888d067222d2053c0cf0052006c04d84ef09ea050c41c92cd02a23c940bc8de28143033c01680290036237c440867b09de13d443d8143107221d4966838f02a20df479581791bcd020e3df8f1501b2035c04c80a10a06069c041867b0cce237c1a8854b014e0e5c138853713190e5e04d809920d20be483940838132025c9fa80a90052006c04d84ef09ea050c2df85650ac2029c041932b127e213413881511fad020e067801b259a0274016809b013216d49ed8083071e21340a8839681431efc78a80a111aa09c446c88df0cf613bc9ed88dc91bf027404d93e291bb3c5404b8029003613d40a188dd128a24cc42a80a9026a054473f48dd9e2a035c04e80992092146c1a885611da5236604e809912ae4dfc28d851d129e148423d864d24d619ec27a885c81430ce446c80a1013a0264824851b0a3a2544290847b0c9a49ac33d84f510c923669bf84ef243a4c02050c3350f7e00b40149301091a199c050867b0ac21a9246ac7bf05ca3c5406b809b065a1d4c3cf88b506a2199c824867b09de13d44a28855026a4e3245ad11f05fa405a44bc8e9130921c69bf93da811b23a40468984906b0b9419c86e08f531f543a94759a2720bf481845bf8132025c9fa936705fa4f1c78e452b8bae16fa1cbc0970132028c499890f0a0a37747f183c11fb909be04e80990a35028e0518ead08023aa2051c403080a40c2046c8451e2a036406b802b01320e5c2a1808d0cce091c1a880a3014e069419c9301034e22320d2d02905fa44c2051c0a312a614b44b140a38a4614dc4b740a18052006c1ad8ed302920504279867f033e0a3c253408d81b20e5c2a188451e2a033c016801b013219ec3df80a309e60e9c96681f70eb21ea40a88871011a21fc291887c811b075404e8097011a026c0d381a5117e20d44a9852b03c63fac7508ff11fde09b413780a1014a0d8c96148719fa205f46ee47a990aa148c42b47598132029c3ac924110a91d660a88ff702fa37c2051c7bf01b20e5c2a188451e2a0264051887b128e251429181a7014f3f9c17e907081473c5442283970eb219e43df867b098603642a1847d0f52028c9ed80a68147164c06c85430d0e148c296891512c61a842f380a312b2177c22c9358814721c404e8097005a006c307838f082e028a438c0d9019e200e31284768f5319941728f1501ae033c04b809b013221c43d482fd20e2448c17d8271050e0a2c898904b225643841a88f5d04ae))) (q (ReplayFast.packedGroup 6 0xff2a52c4db09be332aa51c59b0ce552860838476a93f165430f549d8f46126aa4dc459230952663fc861ca92f17a466c4d5d8bd23572a4ac5e91a59269e09c8137134d12f624a84bd0752155a411c66702311fce41187f2a4db11fc786926d0929524e1be90c710194dd607a9374a923499c3dc548f88ca52362208632a91750f40cf5489864a26eaa43c139222152161be9254a907112c20e4ebf8f46205443d4cdf9d7e337aa40c14d097d51fe0f984fca8fb0c8c618547b8d021fb4406887aa8f3136426d8cd2a8ef203433949ab86460c944d5547583ba0d6aa39c6670d4951c6a118aeca13b1a0c2ea8573213936266c485db1ae944c60759130858b0a6c162546f80ba0e320abc1d302ad4bf603192fc8e4703ac391540b82fa502a961c0f1258551b607a9158a553018c9544347854a0d1a377c4310ddd4dae14e936aa8d7040c97246b781de1ada94fc0ed253d3b762ea8edca863112ca18524182224902057c043015d39de1dd8e76928f07544a348b58baa22d2a34c2b3254949ae23e926a8dd704243754e21808238821b8c1d706e14df60ba937c84eb0a9413a527981e649e2a33c0f1248d20ae214882a904f0a9c413543f849650faa0fc05d283d506e210941aa8cb065ca0b438385620e0a930c04124c1247e2ea891ea28b04048a25371857e091a40fc061103d2076080881c901303944044d9f8bca4dc2025c04b1b3d1bd615b86f4a2bb45848ae83af1c79518e02a8228a8c30fe41fb848328bf0d9c255545d831a48faa2dc44728b30aec070545788ae155aa2ac681100d514e2628494a8a31a1c403544f826e4e32a26c5930cf1512e1a5894aa8930ac412242438406090aa23c5db0b1151164628232a88703b475744af85fa05bc087803b095e054c06380bf046a4abc03844af80761bb491c92a30d8a08d406084aea883195418e543f809e4d42949c249252550f60ae8719034150ee07e80b8a873110415d85c50c0d3abe4628eaea86f07ec11b505580b2052276ec37f123d266e4cd899909be2692762cec51dba4152a1ac65d0cc2361a0bdc17b1b7950ce2cb859b1add50c61da92c0a85f337475fc5e919ad208e75f88228fe73afc73a87f31cf144be654813915553afe8978ebea85b04e40a5542b86fe0df4594542999ba0dec68454279a5e50961bf8d06a847165c2ca8cdaa84307ec1548236816f03dc05b541f84ae0814112541d890614628f4c65b23d21a424f6c9ed0646293aa0dc36108020f7a368c0c7018206f4368476984161da2a0cc2a905f24b72a0bc0ff01151c8e0e881690e464652a0ac17d01d601c21c1c2510489012602483bf0b0e0e0aa09c43f0a26151aa08c57907de1722a07ca510436297aa06c03b01da01c2a05c1cd0d99181610182468c07180c06f8604a813192c3288251041a501e1588240a7eb015c05a53e59baa05bc79953e38996134426b8d1ca7a7014496653c78e660b1a769c1011da54e6e01083a6a70717842c452c383824b0a9b3c3a91ce54d2e23f8494a67f07ec7635185a30a1572980c55f25ef140c2a152ed8a264a22762c1c103763b121c5c40f23fa432c1c552c3852202aa960d2c107820f1c8e152c1a34e0f348d652bd8ca2172a93dc1d71bbd458e15582a322c549860e080e70159490602081bf0275384e01181b28d9f010407386ce9c1f383470983a91c1d45261d48dec9cef0ecc73b5147804600640a484f1028144ee1818816a26305a48a38070815f0a4405746bd8d7a19ca897c3b9076a0eec8e9512b83fe4bd2838d3d50b21413e15192f68cef199c33b4ed782da072c0f64e69850e0a4470c4949851638e2497ce69080a36ea486c90d125e0dec4a44ebf9d7e0f2c1e691c69d7f46fc1e791c29cef0eb472c4e4f8ae617542c54e2d81224bb26f9c77f0e25377e15493829b5f072c73f4dad80724a624bec02700320e3a367c1c10d9d25c64b8904f037e3b5a4b8c1c103763afa49dc65b0d2124661f885c892230d8c1ef48e191c237046d581bd1b7d23864708daf037e37ca470c1c1037636b246bc21b0bc61642367c0ad0d9e04ea2c6c2ef0b19231600a80051c9d21ce333867890df07740cc431fa0e239dc18f84f310b10c7e18f886f0cf2377c847892290df25c4491886f025e259c0138019071e164c4a6831f08a639dc261837d093a1e843cd87d70f4e24ec46285e31cee130c1be831f089603740338589116a4b044be83b524ba150c72e486f90de0c7c013801910e60e3c88f487390de41c473b84c300d2019c4248919122206640ee927a90df41c418f886f11ae21cc18f806d00d6009c00c83b507820e3c89a48d7807603bc337806d00d2009c00c80710d8a1d2c19382fd071e21cc1da83c1205921be4378873922204e4439486fa0e221640348067033223840348067004e006446b886f071e379a46bc0dd00ce009c00c8549071e3972437cfd100d6019c43782fd05f60d54716486f90de04e446b48e1863e0374036806b00d2019c1d48e651bd238c417e85491fa2238446b511f80da447c891c3b507823eaa88fc06d00ce37366e783a91b99409e0348067204d402e0348f1f201541c64919071063e259c22c88a30b4e2602870c5db11d541c68388922a11f01b4033904b23920f347325071863e019c33c8ddf207e412e1da83b31cf540fe036806900ce) (q (ReplayFast.packedGroup 6 0x10ec23955f185d200d2af7c43908e557b615f8240a94b52944fe84e9194d529627184db13fd34de229855c92db25b429189609a3f34dca528d1e9873195418c4c29987230a269bcce91a6e13646b44a258a5a14dc5124a2b8a4628aa686c4531a1957ae33495e8823f047c0908656abd30ba418c55e783fe055a92dc5e924b557768bf926eabb7577426595da9db3106476c83e724595796af284df09c6271aaf2cb9709d6272aaf1c4d309ae271aaf0c4c909a62e5a656c4c909a632b2aefc47f2b99577651084d51961576e2638a06a05b40c46f383b5205953be10d94eea1bb437425455d984362fa2aebc21b160d57561b283a2aba715cc2dd55d184ca4dbc12f55cf8cba3d8aa4cc21b17e5440e3e994989e133c2488155cdab32206aae5c661265a1a429d5c57304360b849d555c981aa152aae3c53f0d4d5716235846301c147ae1928a2c8f771eec8f555438646550a616c3231859570e09784a8a667077499955c18c364c1aadfc38509554cb699684beab7b191c28555b5825e56d2addc7990e1955e61929578ab731e74a7a558b8a42562aadbc52111d556d61bb84acab67178c2ea8beea96752ccad355b18a42179c35455af81ea185c15093069783178c2ea8bc0ab5b086c58453fd86fe0df464f47ab89021eac2855009a0121f423fbd3fd0fed4fbe9f7849aa36319842408537236249d29d5c6b10fa24eaaad5d4732b4a150a7f7c4d91fdd20be4179274a57f13448efd2bf23bd56a622b918495b72b6c2e985d90baa2f7aad3c5730b7948c63419230814f029c3114fef88b23fba426c84d29314d1e4038573268d5696937844728e51eae3d584beaa4700cc24650bfa17e1022a74c4d92a452ecea748bb2ab47077c1d355a1a9561642acfc665097d567606a8548ab37179c29094f891bf237c2ab528b87ae4a2aa7ac7c7105a53d24b9c3d712e556663da850aa04b13648129254ab2f13e433f54f58cc214b4a7a559588ae114c65755938a420cd4a3955918d021a0c6c5558f887e0fda35ec65d0d7a4952ac6c37924a9562e2f386a0ab1313641bc8453092a10243c687a0ab0f18ec992533b88fe4ceaac2c4db09be138c4ff4d138d0a1a0c68955838646302a68fcd1f09ca32ca61ccc3909b2305aac0c3231621308661084df181d55f621f8548a67b025c04e80cf01b24cf2abdd57d098a133cabd53e3aafa131426793e3144155f6ac084c92af9560668e84d3194d55fe2368418aafb131c664557b899a32c2abcc323138555de32d865f189148260ac8316a03348242919018aaeb10fc22094f8aae7197c7b15571866a0d6aab7c1dd2adb0b0c1ad556b8bd247a2ab4c4d709a627faab3c0d50a85559615481e8a97752ec20d5563883603f423b556191de0c8442f532786464c9aaafc36707ed554e1919552aabb13cc33f555b864a276a4f6c32513d955663ad87029b1336242ec85d317e5555e26184acaaab10ec23b5553864a2792a5fc481297d546634295189b2b02a46ca4d73843648ca5f6c52d25092f760f188ea8f730d9c1fd47ab8f561ee256dcadb0bbe176c5ee4adb9ae6178c5f64a7b95b6178c53d555185a60972aa7c32113a548c69188896aa9b086c57e554ba4ce552632282f0aa8f03ec319554581be0d42aa1c32513cd55061918b12aa7f114c2ab51efa3de19caa9ec21b15f554ee1e483c3076e469aa9cd2670faa0bc4a97858eaa6f0c944ca480589062012a9ad323083954062349500aa67196c68455318baa176453b4805894e432c1b38804aa5f0ddc09784aaaa5b120ca95c05d2a53016425555278b4e0b6412f5257a4ae21eaa92c5e30fd9548e1be93f1112d54861be88b527e34fc43ec551f8b2621ca936c37f24d931061918c40aa3b04dc24b54f58d2253d42ab551b89b20df424a551988fe4c92a8bc37f218d54561918b80929f03cc4a7551386462dbaa88c21b299553363d694ccaa1f12e474c550d8fc21dcaa6ed4dd0fb11e3e341878ea6ab19a418c47ada6aa18d225ec7cd0f5a1e8c330847d0a5a12f2a85c23d062d542641095078f46513aa82c2d90c65540e234856aaa03027c20e54ff8cd253b2a7ec4690acd53ee234862ca9f3199c35054f78b4e21caa7ac44b29e7179c316544d8faa51342c554f180aa02ea84ec1f30ad13b762f390b68f1f0dfc2eb8821100242743c787d508160a2c76e493586e624d2a77c32316e153b62d38678a9d31754a7454eb8e820bc267ec44101c12ece67e85e30bc22eca67ecbdd0bca33f2a74c5d90bae2ebaa73c64d0a3153969ea82f0a9c71f643ed87410f46537ea6f82f0a9c310d42b554df8c8e126aa6ec7a30939536e1ba857c9ed73d4c7b581bd1d39523621a948ca9b3418c24e54d7827241daa6ac47d20ed534e2628d58a9a30dfc92954cf8a5a23aaa66c4410c19532e34185730baa5326918858a92031a0c2b985d51201531e31286a0a98b103c21a84a7090a120c1fe54c3886a11daa60c4350acd2c661918b18a97f14dc28454bd8d024612a5dc3fd086a1072a5cc1e32309517e04e80350282517aa5bc4e509d2280223cc55908f219ca6d3cda7246952d61918c3ea9671fa43ea8896a0331edc80c54b1806200840a347eb8fd63c42a57c49d092a0bbc2484f118baa3c42a56c49b29571e8c3ec54a788820aeca5354a98cd60c62a53c27f0066) (ReplayFast.packedGroup 6 0x10cc2138556985310cc2f9498f8a7a1462298c5eb0a621a424c1c2bf0489260629d94c10a2d25b6291855892cf108422e496180ba08a24adc47d09923afc24b49558b2a176c4a6d30b0c7218dca6443758ca2146428e83752b1d24b621f83f4925717a48818e4e921b52342fb85c89217488c13248f38d0e52e2477c29d288523b604c810725c1239e07a93a68db3017c36c40498802012246dc2fd24bd234e08180672759227e07f856e9117026c15b80e084270a0413e82130b91207e09192ec8d974984365881e90c705d40b48f26900717d4317452f8a5e260c431880312ce0c8c44548918bea172a445c65d00d6019c00c80251fa22244469888b24b223b416c822904b9222e01185210a46236c0d9941c900714bc429806900ce008c00c888a8a5f261c4318853063e148490e84f310e653e44a689230d4a0c7c4b388030a46037406d802700320e3c297837d11de227c2d386068a5f14bc036806b00d2019c81688e70972154c89a8e55218a4dac1ab9172909b11642ed884c91df0df4486925d12a9239e036806900ce40b425c91a6914713cc90e488b89ee5922429c86312ce3f4442188a30642217c18f921d0a42148c44588529147259c477831f243a148429188db1117594427c488781da01d2431d03f110e222c192806b00d2019c47383171146218c1aa819891470cd44b3866f098614b434a88310f9a13fc0348067226e0662445d03f110e261c1918967098603742a4806d00d601a403388a311e60c7448586551c2624b4445851912da25840d390991c0e0ed480c48a3864a0c8c32e852d1146210c4488193125623b492c88d29257036c16c8fe6914714b4261806b00d20c5c19a88290b2624ac03588591302228c16c8c289257166c49149079b7a12e46e7488781ba15244b3806900ce221c0ce89071256217cb27831e925713449f2490780d2019c0ce806d00d6133c9f2964f1fba453482084af2449221eb1f8887130e259c48384cf09a2263c0508862920f58fc44380dd0a92261c4b3806b00d2241c7ee914d2082597417e886311e60c74709888b0caa596448590a5034e2582483d65712d9221e01180190292595c4b6831f01ba15244b380232c9a256c4439289202e24ac25a90a5034e241a495c06912564102b2ec4d102de4102b26c66112ce133c035914d00d2410403691c5096e593406d8023003200940a0928902c2429492886ed2546497c13e916e92571334495565189065942b2bc48301ba1524b285141886207ecb1b4987acc25974b2b9141130e03742a489670cde19b432c965f066a20a42c98923211e3fcab30c967099e4502b2fc06b00d20c5ab2ed1410cd6239ab2bc96722821484b2b866b0a460c8cb2a88da90870c8c1928842acb70b8c197565980d2019cb2c5657acae25b2b2cc19d04f21462b2bc5212ca95936b26928105fa4cb2989d31300e559563269650aca70ebc8db496d92ce14b44b6564f8a5a218a8a0d653207f593c4c150178a5a40fc296806d00d601a480b9039228223bc18b8327066a1d1434a89070dca4b2c416925124be1d447a456538cce260ab28ce130a31593e4b3831f0a5a261ab26c06b00d2403e17d82f9201d239e19188e6ac9704e424e564982920672b23c8130ce55916329864b0639590e343964185c61ac2b1fc0230032052299ad3350ce54eee2e2844700660b9c10983fd0a1e195c34c93baac7b0aec108827ea5870104961546d854251b21a3c1d3068d4dae17e936aaba71754ae955a78baa569aa53c5c5294d225e2ea8896815f03a40574e2181ce388263dc68118f532463408c90a60b19a48f245078d0a141a96dc06125b537ae0e68dea84e709cc982563b85f25082b1cc29f265e1ccc92356378dd22afa93ec3c1007e01ca8bcc04f24f9050e8bc8142ac6b199c35082c128e558ce2379622ac63197426b8672ac5f12040d3850aac5b4994319562b8cce4792b14c107263d589e0fa96229f4317ec7d0527188fe04d424b92712505589615a92a4ac470d34070562189e24272b0fc53d0ad5587627881f30ade15a421c815f033e4a3404080e1069a586e168835a905320a443d56198a4e1fd2137c54904dd585e0aa831cac2b0afc317464f8c9a193c09656139dee147248ec2712801215e0ba81631bc913a642b84e509d2212a42bc85709d62472b00c6530c960c6aac4c5210ad130a60ca82649843308461453798906121c94452ad84820c5a69fc5370a5a34fa8aac52d26e543e62298cda91e317e4b068632852b09c414a45bd91e216f2876d2ad027532463438683192131ee342868718f53bfe2299589081218fc9bc4ef7813a5802773cee722aa3bfc14590f89dcf3b9c14282911ded3b9e773828721d9584621c8548ac1f0abc140560d855e0ad42e5560b855e09f29f2d3e502f2059c6f74221805e0882b00c367006931a6b008c5309be31a2b00c4db2c01582619289c086e70dcc1fa5607824e057ab01c1590639308661084e52c05581615e8240aafb55f428e517d858218328bbc2f92299391e7239177075e45f2b01cc0b181e136c60b55f38c6a57cc3175569899e55a2b00c4e5189d57fe18e91c9824e195a825d1c920964752afec5cf0bf209f2afdcb9b09b62e5aaf8c2e72be157e6afa8632a6c7015c9b155f7974a2f5c26c8bc4abeb034c06a860cabe7))))) (q (q (q (ReplayFast.packedGroup 6 0x20da710c1dd0ad615bc161835b06963dac04f84a5093e002408583491d5a06cc75b830905ce47ec4b08e209ed703649bf854a9d6f07742b784a509e23b2c161835b0692002404f810b1d6e0382765d02710b13ade0ee82c30ad60d6c04f856f094a127c004810b06923ab40d9843f088e106410985cd1d6e195c1888e211d7301749fc89609d6f192c1b5831d1d6308342be4ead8052008c17480e1025a14ec0db418783ba002404f82c3021615bc25284f10ad601a480b815902ba00bc01481871d3e55bc84a834901c210fc4b082131c413a7e187835a830f07742b784f10ad605740ac810d0052002404f810b0a9a07240de81eb0e0a4b1c0d68503030e01a484a835a830f512c2a5843f0062007484f400983ba01440c38103020215ac2b7849f09e2002480b815d02b20ba4017803106b60d2c189830f2b9257fc28e838d07e2536a710ce9f0536388274fd05b05de3cfa710c287058e1cbc39693152612413c7108f3c82c7024c0488eb680233a7c031829d00223ab40b18fbc9d5b070416291992009058e7e38f7f08464bea008c29d00c6023c75684311d8e2a2c97d80112002058c7bd4ead853a018c75681c1058a46647fe4ead9eee3edc21392fa9d3f3a7c7568f81058a401a756c2a1011e019421892fb1516437a74fd013058a3e22545c2a1253651b2543c1fd050a45d2365ce8b1d0a0e5474442c5821e058a10ac031071903de01980311fa900260ee8187020615bc2788051011203dc252849f09de15ac08080d30a9a0d6c8718009058a1a7c10a835105d204b2162c633058a072c0b5918103da3e1c38587330d962a1c7458e9528da3a72543c1bb1fa51b2e7618eb928da3b2a162cead1d3e39fc7538eb1037605dc30b89a28013123c0288187020603dc08081dd0ad615bc8dd849f094a13c4871835b09de035406980670a9a1b2c17983512c3e1a7434f863300120b1413e8a8b12a22a1c83781c100823dac0bb81ee9ed71c1c371832102752a1e03081cb02c63f5c04781dd037a3dac7a08f4b1e7e109c8b142c583ba153424781f9041a081c1088a870396058c54589511fae06f47b58f3d1e823d2c79f906d084e0b12545c41915163b627ebc16b1fa70c8c4d241638396058c0e0804121da07b2543c08f233e07040208fd3039207ac38386e302ee04ea004c08f03ba0d6c08680111fb2083410380088d97023c0288187020603dc08081dd0ad615bc8dd849f094a13c404490e306b613bc0338a87021a004410a86331fb21b2c37a8205001300248cf81111fa70bbc7e940098012023c7eb4fd9819e517c01a851d2b921a741a58fd585d60da2365c009021a023c02880890202040c067806700661b2c34e9179041a3f547ebc1cb021e044c7a08f4b1ea63cec21382912b5d1b2e00880d501a657241a8851d04762a2ca3083ff0b523f5436581131e7a3d047a98f3f1ea20a1c9224fd58022000c047919f038204447eb8fd925fa3f5210ac1010206034c067805100ce1a7cae483510a3a0d9c77b95f104764eec18e91bd0c960852543c051030e040c07b810103ba15ac2b7849f094a13c404490e306b6035406980cf00ce2a1c1b3900d0d3e0d44af8812d1dee08ec9dd917d237a170410ac635249a0852806c187020603dc08081dd0ade1294028856b237613c4871808f06b615348d291fb0dea07e4806906b233f3cc47968f271e3a3c8c211919f03924bd28d2c54d201a023c8358f311e5a3c9c78e8f251e72019421181c922c70a1cad7506b82ee41aa545c5cb0ca615ec096945e950f07741ad856b0a42034c2a684190a3a572434f834b0c66084c2e68c43201a41bc0e08a8b23f22a1a871c1b70366144c018909f88320e327c3c1cb1f0d41be7988f2f1e4e3c9479c84030c2e0a1c5da506b83822682806c1cb02d63e1e9cf81529f0b024c14d82852539061e0ee93d3030e1bc413c92229e2b539446b4ef185360b320c3c1dd27a613c42b7928d0ad210e40338ef1049e0b440c382f324493bc6033835b1e2a4c849d68349090e298e0af819a830f07749e9816120d613c42b7928d0ad210e4033854d05b23bc423a81ed081e07340e48a63030e4eb47ed4f158872019c1ad9321275a234c241819b1e2a0d2c2a54ef18e0e4c540ee93d309e215bc946856908720144033825b05b2095423a936307fe0e142078ef114c6061c09e93ad062e020c01a81f90465298e278856f0ad210e40cd83970952152c3288127272a173c0af8a6328953bc638293090e0e1d240b08ef10a6a4044871818705de3e1a778d00d1de2061c9308f84a0d707749e9814d09e215bc9469223027a072c2b4843900ce15340f687070e064b7c98a93a724a2054c0058011275a0d6c12782d905a20c5c23a93c501060e14207961d23c2484483580610426427c8b182ab055212d48d2506ba0d612d4837509f846e1f3c84f906aa75b128c13c932188724c8420793aca64310e499093ad8a3a152cb11869f2896020a9d3d3d3029a13c42b79223027a128c2b4843900ce0bcc04182792c3a4b842079321900a47f2970c51d0a9541b617e906ca13f10a4218909ea44b020c070522389e2066a8a6c10301154316556859715c9410600e9320a07f082c15b823ea02f048c0ac4fdd9bc61c6c3f1859e9de73bcc1ce400f9e0a0e74007801525e93f461b3958e9d7f) (ReplayFast.packedGroup 6 0x3d0405281c903d61c149638703241e023c3d8941d04e647f470487b3035a06bc1cc810d0f9e056c19d888d159d1ece3d983bb1bae218e2828dd08f673f342828fc28f63157c254848702b109ce07380110a9a07240f58707262200243d882731bad1ec603280e7039207ac381808f085e1f3c14c87b11b960a7c15482a51b9237146e3820b04a209023d8c0e7039216e60f58707262209ce01c9414815f14140be899c814b483c073808f0a9a36fc7a3805f07723d342af8f4f039e10bc0f587030f9e1ec43d48f4305520a9479e86f51e7d00460ee81bd0382004405280af241e09cc2dc8f6b1e9a0ee47a345b984e60044057920f03ba039c0048f410f6606f40e0854d093e157c2dc8f471e9e1ea43d8c4b91e391ea6034815d02b20d24014801d006257141c645b98382405c2dc870f839e072c79a45b9a02e483c0e085b90e1e3cd42178f2c8e1f00e4073870e8b73405c01c80e70b721c3e0b48f868b73017c0db8517081e0d9c50a835328de3c9c79092fb1f0a0a8479285c51e7109ce00880af241e077407380091e8206f40e08dcf1b7e405c6de8f6b0abe087e25c8dd6815f004405280e7001206f43d981dd094a15a41a984a300b60cd41bb854d04f21ec403491bb023605040b088631c0a37ec6ff8ffd076e37f433d8ed71bf209cc77b8e0112c237d414d82c70e5a4c24397870f00860e540fe8a87015e087c2dc965b0f524e0a139cdfb041a081c6fb825d1bea0e545438b07064609ca76bc21123f537f6189948a90c706f4073803910c60ee483e80710d8a1b1c384873303da031c1638287052241d47c1906090c700e40de80e7210201c436286c70e121ccc0f680c71fad1ec613c843900b606f407381dd033e218c0a0802f23f637f401c87b1210241e4143829b00e23ade9b282c68f6300c44318eb7074e1ec275bc03901ce3e0476b4dfd81ce37747028dfb1bf23b5c7fe829b278e1c2a431cf891c0a05a47f247b3814a0044073800903ba0d6c43184a50ad209e421c84a3094a016c08481bd01ce07742a6920f1d6e05040b0819f00d250f49ca82f3260a3e9c3d9862b08ea103c2d9851d04a2152c3468fc71bfa0ee48434fc7839a3f1caac81ec9f8f0d1415482a520d13e9e0738dff1f4e420a75bc279037a039c086811b0f62072c0b581ed1d6e1c1c84192df06e13ade0e581bd01ce07b438392df096a0dc4843486383ba07040de80e70012027c2a68f4110c63adc6df8ebb1f4f00e40e68f8783da3e06383931100e13ade0ee8eb71ed715a40da84a89d6f00442af81b3003a00c41c6840f017938266e58f9f07763e9a3d9c7b307720edc70447b39c0a0eec85347b19bba3f941dc8fde86eb1c240f640a59d6e129402d80e70012153413c8375014913b61a583491ed644821bac1bd02c2050408d8f891f010296052866f01ce00240de81dd1d6e12942b48279002210e42a684ed1f8e1b0436293090e1207b40e681cb0f660dd47ed835b0ce201a40849395211641cc315847507fe20242d9828b04ae417a1bac4a50ad209e421c84a300b61ec409e819f00d21c641a5830b06260d242a58f6b06d2195cae280350af60dd23d9c1bd1fb11ec64258f8710925714191834913bd13b605280e7001206f40ee8eb7094a09e400884a300b63814276833506b619bc3388e090c5616a23d7c33528e913b66fe83531bf63ff44e38323033e2dbc57a830f06264f5c12e40a581ce00240de8eb7094a09e42a6848f014a05847ec84ed0f661ebc3d887330e0e1b140f680c7039a3f1c6fe83531bf60b1c7fec287052237e47c18df49fb3039c702803900e61b1436387090e6607b406381cd210e0d4c8408fd7858e0a1c14890791f0641927e3c03900e50296252805b037a039c0a0802f02363e040528f8982fe05b46ee40a5891e271c27680a50f62258450086c5043601cc6fa4f8181ce38147f28039039605a498981ec9d6f00440e081bd01ce00240ee8f411f0212a426184ef1f1211a475b8fc710c6271c5008fd5843625527e9c5df0bb62e727e3c86314093e260e081bd10c63e1e4fd80a9138d3e060ee80e700123d040e081bd013e153424f84870ad206d46df8f4d007205fc03986c50e123b5c0ac939c9e8313c40d04a15886a557a008c0e7001207742b784ef094a13c400881c103ba15ac8dd81bd013e3d0475681b70a2610644318a15015227627bfc3b51e593d060e081bd1d6f218c5034eb18366085600e82149d5b3d1c7a583b51b7d2776172832e8023039c0ee856b23760c8c008486382fa2a5480b8dbe906f0c94502418784fa371a008c011013e07742b784a509e200242a68837037a07040c3835310c6405c75d8dbf039a00e4a0a817d2715218e54a886303963e1c0f6810d00261c1c97981b31e8e3d2c4088dbe90c72a546de8f2d1e620ed450141879e82405c0d981871e4e04347c3483783ba15bc27884ef106d215e0bb8a94906f26841928ae6830f218c42b8dc88023061c16181dd0ade129427884ef00120d6c19a8011106e06f40e08a95138627741488e2185c60bc4917832e952b077478f9028906f54dc54a401183ba15ac161835b0012027c085856f094a13c424f854d06920d2c7b58e21039206f441b909501c23ab421f84190426173475c848f00220c441b48eb10cad3ab6247830905ce25840084837a04e)) (q (ReplayFast.packedGroup 6 0x3c86019803105d53c7601884891dab06cc28e4ebd87d214ec28b4eb589864872756d2f12812172a734c5db293d39162a981cf03d920269a788089c5714848f4499593c604e44ca4e09864630ea702c4452241380628985429bff07ec1194dfdaa9a2d426fdd2ab0b1137e635f80709bef04e45594df58baa48c26f7d4d31a4d345e26f8d169bcb330ca3c8ca89a2f139468b4ddd826e2b126ecc15b1bab00bc1234dcb85a608f41324a2b929218b2512ca25145628da545c0f515153726171833384e20cca331c6630d020ce497f4dc7911a2524a254dc58bea18b43d9862e9b7f0c5caf481589873047c01a4b37863a57fc0ac4acf8906045c2544a95a18e51da543c5e726b1268e71183b92211265e00f93f892f7014c05d495181fe07da4a4c4472c49029e053859090fb017c03080651bd121b675b936890c70d2c4a5835b03e23e823d9d4f9203e49ba3d8c52712751ea6330932d24e91d7623e86610d2a14b4262932c8e4713c4256470f88fe15cc1bf938307ba4022386c05b094d1c1608e81210a311b8e23484148d9b0be436646e1838206ec75a46cd855208d2355c64d18711886154875c8b7310c475744ed8986164c338867f1685128e3018607088e1a921edc2bb04fd0f6621b83a48733588c352433786f64e0a162c5a70cfd09ce2b381070ad109b60ae854b0692252a135c26b037e06ec76a426b9d7a070482641ab83563a420c3c1871d0d087e1278e9e83df040c8f0802d0042038404383492c3507ae74b8f4d037a3d9a0d7cf45037a3d7a0d5cf61037a3d1a0c3cf3d037a3d5a09dce8f1d0e3a4421881fb06be0eacb1b40e78276039a0bfc1c1037e416209dcb550b2a2d82073cb3716b6165c5b440af92f6086c46740178b6e249a008c03d00e500260738009002e129405780ab002102b63848730815705ac0be81811bdd00460ee80e70012004400b80af0a9a07bc3838705261205fc0c381ab094a15bc2b484390e064c4413c80ab015a016c09d819f0282264c0178961013e3b9c0d78e1b077243ca0d7c2871cd20ee4873413b83ba039c0048011002e02bc2a681ef0e0e1c14984817f030e06ac252856f0ad210e4381931104f202ac056805b033e0d6c0a08113805e47ea058c02f028102b6252856f021215a421c80ad01620ffc09d40ad894a04bc1bb8113033e265c4d1899f0bbe0b8c178859720e102ae02180ad07fe02ac084813b88ea044e16c819f132102ae02193c9011e06bc09d80ab1bf6391472186f502260d8c3558e2a835f40846f283b9203906ae0ee8017094a483c2b7418781ce02bc0ee8017094a00240cf8011133105fe0ee8017094a15bc02d840f06ce0e3209dc04300e102be0ee8017094a15a42b784a300b60044073800900d2046c057809d081e0d9c77b8a150af61c64af8865706260d6cb0693ae815f128c057811784f21472057c4a50ade15a408d80690896016c057835b0586050409d81170bce0ad49d7887d10da221434293e90c41045e21c8117291504ee034843924ca18a404181179296152a057c4a50ade15a408d843900b60504057811706921c62055c0432792252405541178ad201a42b7843901c2522c1a595c8815f033c2768082814b05840ac4041842209f200bc01702ee039c0048011002e0104247854d058a02940ee8f4103de1c1c371813b248204340ac81b31bb902962a680e7002e010400881751f0207ba00bc1dd01ce00247a08011002e029405781dd0ad646ec01c811702fa1b3208bc1c903963ab480b8f7f1e6102be0738009002207747a08017014a15ac2a68117015e36f208bcdd32376373c211806501ce023c80b81591d5a00bc00e8031021a07240f587050e064b1c98487cf0356045c05883ff0719045e14c826d030d02be0738009002207747a089a1029a2a52052c1dd0ad615344cc817d1ba62a548dd8dcf0846039c80b81591b7e04340e481eb0e0a1c349638799035a116c28183ff0806374421f8950802f039c004801103ba3d0400b80a502fa2662052c1dd014a157c3d88dd51b7a05b44cc40a58ad2375c24f920f1b9e12e46de90171b7e50749538863154d005e0ee80e700123d04008854d002e405c7b5855f014a1c3c057821f1b7902be07385b8814b405c9078dcf1e5a00e40e59130802f483c0ee80e700123d04008808f0a9a02940e481eb0e0e1c143819309022e373c01c80ad0156005ca0e8fbb23fa02bc7da401787fe017c0e4855f08721ec425490cb1f723cb41b9817f02263ed44ce83db07b2005c3e781f904d60a6413e8f8e822f039c008854d001207747a080a5039207ac38293090efe4b1c1398335066e045c2af87b1150d045ea0e8dd723fa10bc6e883630a0a0f940d681af0006045c37080aa866f09cc07380110a9a00240ee8f41014a07240f5870526124b1c01c80ad01560cdc2b4941d09de47f41cc87a91e6a02bc79743998bca0eec1dc91870e4605a434386651ec6269219bc0e70022153401c83b9001207747a0855f0f6244c4799427380ca039c008854d001207747a080a5039207ac38292c70e06023c1cc87b304e6157c86591fd150e0ee47d18fc11e6610a48c38723066e1f3a543cdd5096a36f23d9ca87022606b428191fd0f66157c5678dd5076e3762567c3b907763f2a543cdbd07763cda1ccc06501ce00442a6800903ba) (q (ReplayFast.packedGroup 6 0x1740e781cd0396072474c8e8d1cfe3a0421c855f00d2026409185490a86454c34e85110616081c8025073812602547448e93086a460a6fcc23525ba4b2c0008df8a0130aac218804f0daa040c74d88c720120eb41db92cd1d1e3a5c361818f1d0639fc07881cb05fa4b72804c6d51d3618540278431201203c4741921f1d2e19c42d187dd258a4b2c83950098daa3a6c30a82ab20ea4022838d07120ea41e6397946ca0eb10c4979931520e70e7400ac015157d41c61ae8e9b20de36ac12c804f05560ec40448e97031e39fc17e946d248608d2837c0f5055641b61da85b8942b103c50a505f81e2073c82f506b8872019c08182c10d3e42544928e9b0c4a182a834c42908463a4c74a809d11a541962078e8ea0c34184744904f0e361d942f785b50b6e3a4c289924aa0c3110c033918301fe3a0c0e586f11cfd403e0fc81ff1d120ae413f500b8c2a249414e9143084e10cc74a8e99201600140ff8e890572234c8078daaa017185414e900b0461417e30a829d20be024c0068e8904620ae438d82810eca16d42f7505f853a4bd499f81ff1d0a416e7c18e88a0b30db48f0504d83b6074c74c85131d01412e1cf8e90811b0004006808ca08b0e7c7495029812a10849c95023a6d639fa40fc81f1d01408674683551d05239e13b86ef8dea3a221aed46d07660a8430b80f508461cbc395873525e61df43cc91690dde17c4473846106ba0d8c29685b507fe3a4cac78e98a03b3a2c150861701ea0ed4869901b8ee61b1c8b4800700e9404e15080f5076a16e47438617049a3a1401e900fa7ee01d2806c2a10c2e03d412982591d0e3a146f1900ba62a402639782cca00f05740d18069200e36ac0c78e9707620eac1db8e951d1e3a6c081928d0872460c1298e89209e3a1a803c3b9075e0ed474b8e8f1d2a10e42af815f0a8600740188127071a103c28e500586d200d2753c6171d4d400649286130c2a3a5474582b310313ff621380ef0c2e41fc03c4ffb84f212a27fac0e11f42046421c86329fdb0b6c31a810304cd3f967f28e5b076a46ca7f2c3a9075e39c263bc68318ed2866a52958509d6139450c4fdf93a23f6e2f28a0e9fb3178c2f08bb89f8f17844e44fc184e24d1a753c0f5261938567e0824491fb23f470a816f1fe923f60c188fc9d473a8c14582851d4d3a8e75182871ff53f0630282669447269c5114db59b6a3e2c74482911edd36d679f8db51d1603b43654a739f8204cc09b8a729f83272c09c899298ef1a143438c769f7f05f40b78fec880b3f047df84051d293f0620384011d253e3e14f86d8931b03bc4c689669f0316bc3164ca380660e9a62fc4230aaa0ec423047938802259c2db87930efe0f82618c05b0291259e2008966956b014404341a5a01e06923d6c9a1026e2b0233bcb77043630c22fbc5f7063e3e04b0845f78cfe19dc31685e70a4217dc27784f50f5a198450185210d2220b4655879d289d1eb618f8cb314123f8c60c926b156917de2fb84c30cee18b42f38521063e151492e87ad09e60c7c7c78ccb1412328c66a85e118be1a1c47581e315693e3e3308691105a20c43e686811f823e3c500928515553e3e3408f8e9f83326466185e10fd91eb6261831f0f593ee689791109f1f54943f68f1f8bc22e523d6ccab0f5a32741bf8ccc8bef17dc31648579e3e215c81147ad998a3374655847d2b72125233bc62d0cfe1eb42fbcfc70bee19dc18f922b1f1e57223d6d08d0f5a3f0473b8dc5236e0ebc73a4dc5876a0ea472f47ad8c5a17dc18f8fc10fe63ee46e286770c5a17dc3d686351f821fcc73392c11f8e4a9486780e105b605f44dc4fd7871e0d9c20c4fc7803600b470d838e9f8318b42fb8635063e04047e082d901153f0633f8fb989ea15226e2c62d0bee1eb431a8677124a37147dac10101c13e9e1df91be9f4713d42a24dc58c5a17dc492831f0fe6371473083bf1caa152c18f862d0bee3e3e2a486350cee13bc91580fb1f1e0fc41c44f8f88320e226e2c62d0bee0c7c2a486770c5a17dc3d68635124a4a941e690cd258213bc6e2913f1fc63e1e1238f6b803e00cc1c74dc589ea0f3407587ad063e05f433c866902ba0d4481b927b233519de033806d0cee37147b58f870fe613bc27a901b1f1e15847654f8f80da019c847904b1ce60eec8e04f878cee3e1c7c4c4ef0cfd3e1e7b586350cee19fc27a884920363e161ac90269ed719dc7b58f818abe19fa7b5c6771b8a19fc27784f50aca406c80588589b8b19e429086771ed611a46e24f6b8c96148433b80dd00d6019c013965507ea172433f84ef09ea3dac2b2862920360994813883a9ed719dc6e2c635130f0d642b54677930e19e218fc6771eba17d46e294f90c5a14842af831e9eaf07cc1ad4925924a25d27a6c6870d06240a7a3c54311193c963d18ed188fa132424b4ec588fe04d424b498b910a262c76841eb9d8a07aa47cc6850d0e23e2492cf250b3224927a1c521111909be06c826e9e7f0a2c1438f709e7b182c2e64f378b260eec960467d8cd219f2799d3cd1e753b3e7669045037e3d5270dc0d926fe13bc2a14971837e3b3a0d5c971035536ce6d98db59c3636c41428db49c370a1c1458e1a9e5f3a142c38e8e9e4f033c3794f258106164c7f189849c73027404d85ce9c3312941c7498b919a262c13889049b6736cc70c82911c71) (ReplayFast.packedGroup 6 0xbe417e8e8d1cfe460c2a884371d3a40247485065a0ca11d29d6c32903614dd630b9374a74f0a1457a53a58c1e185c23b8e94a73f072c0e6939d9cfe0c3c74651c9824a4722957c1fd054608c2947d2af00e900460848e952462038c0808dab020a3a0c9ce8e870126035406980111d22328c123928f054a3a349c4c3090622568a008c1051d0604046d581690396024c02f81091d2a038c06a83b50972004474c86bf0d924c443e7879925360a9c7468e9d237a1a7c30793890a914e760e582a31d814e5e25c9142a72707640ea81cf1cfe3a0474187251bb236aa9c5c3bb1d354b8634f85c525c14dae7608e86a6cb16d413f535d9d263a5407a80f31d163a0c9a8c28f04b65194747841724523a5c9a7c3bd16514d1e8b383a69f6b019c7da507d85e60c3c83e8e7ea67f0ed41dc8e950abe3a5a996c09125a94c8602e9350a627042474a81051d06038c06a8e8f245249f41e086bf0d921d9c3cc941b08b6140c2a685530a863a62986c3d91d214bfe0e6829f0f9d089e74581dd00de042c0d0816101c650549b48037000a3a142888ec71d0e080c1268226a5fb0eec1ce93a500f14bee0e68093054a1b6c3b092cf25ab06cc74052c18b8a09fa94dc093054a1dba93dc5b50d9548ae034816105e6107c9128dab25363a5c93d92c11d2210a4218922b1d263a74743809d057e0382960c41f07494a6e92592251b56107c03483d91d224a6c217842908623a647498e9d0abe4b0404e85490a863a1c335850f061a0afc32b80e11252170423684a2a44b063c91252c180de0324065841f089605540b082f325363a349608e830342157c2a4868d068a1d7c988931525a94b06034917b235e48ac74b52ab885e10ac91752a7853a0a8c74593971d114a6e034841f085210bc2188e931d323a7404e869f212a15242af927aa44b062c9188e95244a3a34185831325363a4421892a5a0d20b0474e529b83be478293dd2410342040c925d2311d2949068d7923188461084917d0451d21489691281030341489691281a0a457030c065841f077210a42188e931d3a027407082bb1d1207fc11b92af00f148960aa806905e6107c0f78e91085210bc2188e931d323a7404e80e1057e0aec7438e8927a2488e9768e80a2f706340ac436986d245ea8fcc06b26d201c47428037040600fc01a83691d1d40360cb80ff27bd06e60328421012a03cc0dc83a9076246647478e971d320a3c745919f0f221dbc3e786d7262a1c0c395877f201a45e68c3845905991e460e581c91cfe3a040c79016837303cc1b180650842025403391791d16467c3c887810f2a1dbc0e681cf039607247468e991cfe3a0409181b918be18267508e9683730264210860f0c2e3a7484a86090b6a0f9428181b8a34b0c3c743517988960f5c14784172452096c5944791884203cc0328095233e469474c81cf0aa612e425887cf0db639fc74b87910f82063c93c9179202e183c30b80d301aa3a0474e860b0a0a1a3429c51a5a33e4c548d281cd039607247468e7f1d02454c179830f1d0e50dc11b8e8503f2013c9ae51a5a33e019404a842101e61f3c39582c303ba2a2c1668e9d234a0d6a806c72b249a3a148468e9123f240342a6896901163a3c06a92f7283547e69268e8508421e44395900d12d23a3c91483a908b540368cf8253201a3a1c74e963b059a3a348d2c60f2379466604a83b31d360ea4747828f1d16467c8418e8301e6108c03281cf0f9e46628cfc29905360a747448e870416094c1205199a1063a0c2a981cf012a0ea474783b31d360a3c745805101e6108c3819187011249341298e85267e3a1a7c7c1fb053a108c03280f501aa111c2208e991d2602547c78e83039e154c3e787030f2245e41d48e8f27a6461e0b081eca2f3108c22d9229097212c49e991759cfe458e0c78e969f1f0254211806521063e3c3b992f325461dbc11b81d903aa0bcc73f87251d013e3e1b1839c9bb3420c0328e8b01ea00f403a86bf25963764743829d03f641bc11b8e9d05e6111c2208e991d264acc0ec81d51cfe454c7404dd9a1063a2c07a803d083e407474e844708823a647498095097212c473f8e97031a376480b830f1d023a340e98f8ea2b700f4735514382be39fa898d15b19470354651512b8406092c1205069885e41a474c5087a10e44ac73f5087896a12e48988e971d32065c76984391d16421c74a512b81fe062c0ac801d23fe4b2474a900d04b63a2a820c18b20820562879d0f3226244ac73f5131896a12e474b8e99032e1b0c2b08543218213e2895c0ff0316056480b815d11ba007474082f3056a0b0415d82bf23fe3a2c7468e891d0e3a5407a81ff040143ce2238e99096212e474b8e7f032e056400e9220a1db0d7c84184231de6161c745861b20fd439e0778074a0ff41fc1ce4ef3a1c6437c74b86c31d1e0d7c0cb80ff2106108c9278e851e5e3bcc743824f2592007caf650e3a1be3a5c3618e8f06be065c74e835d0c263a2c9279080a1bf130c2c98671096a39fc0c5815d02b219f409384a92bb5433e25a8e7ea19b4d4474250a7897239fa84fc3571d19423e07a861b08c1422e2588e98a10f0d7474d900d28c9420e1da83b1075236ac809ce970d863a3a806d00d202636aa840ce8f1e5e0eb48b4907faa1a167a83ec16b24a140161b08ab51d1d1a76049912a8a23)))) (q (q (ReplayFast.packedGroup 6 0x62c2ce8e8f03fa3a2c12782b1271e519440c843d1d2e105c20284ec83fb03fc1168e9b124a08bc02485351d3a062c2ce85291d1a185416481fd09650b2674d8e9d0c2a0a7c1618e8f083e110c21b843d1d323a543188e93082e10140ed83bf012a25049ba41fd845e092c74285291d1a0a7c1168e9b124a03fc03380e1111608f47448725050a07f474082c90dba09d229ac2bf1c0912ce8208049845e14a4746822d1d3639fc0248e99201a110c74b84b305f614d2259c22f00ce03fc1168e9b124a038415f8e9d271e3a2c14c85291d1a1d2439787450eb6075c17d834528da1a3474a85630a91012611785291d1a39fc0eb93c91d3a0ab434784b300921d1417d875b068912ce73f946509663a5a22fc45f2401012611785291d1a08b474d824f1d160bec0248e970a6b05cc29a422f845e168c74b8621278a3a42310c5a31d2e403474c86c31d1e08bc743822d1d36249407f8067075a0d7c217839d0ee64bcc9518795209e3a2415d86211cfe4484b1484411d2a3a4c7798e8b01ea186c4b346218b463a5c806950e8b4708bc743822d1d36249407f80670b463a3c1e1871d1d2a10ec38a8e9106be1f74744918305763a3471d91211d3239fc21783030c411f76743822d1d361c54748822f0e3a3a5449280672c520b0415a8e8d1d1643cc25a8e7f02ba405c17993d11d011c76117822d1d36249407f806721be3a4422293df1d1203841178e87045a3a6c16082b51d1a3a2c07a861b05f2491c921925e8e2b08bc07f871526a24b3238ace87045e4f7c7448445045a3a6c49290f31d161b3615a8fb48b4708bc1168e9b21be0bfe7ff8e90845f08b474d82ff0d863a5c11783c9076e3a542d0d20f1d2108be1168e9b05fe1b0c74b859d0ce23a1c0c58e7f1d3a08bc7428de30e361f8c25a85a31d22184c1b290e28b3b01449db422f85fe1b0c74b822d1d363a1c74e82ab045e095474586150b390bfe1168e9b1d0e3a74155822f1d1e168417f8e9707863f7412a8e8b0b3b19c42d187dd25961df4366823127763a3480785b520150bfe74e85a11d1e08b474d8e87032e0bfc7428f2f1fba378c1df871b1d2a1f8c2b2859d0cde13fa17fc19705fd1686747822d1d363a1c117860f0c26185474a8e8b04aa3a147978de30e361dd43f185a11d2e40342b28e990e3a10cc74883ad274516861e186710b4108be74380ff0e2a3a74045822f1d1608b474d82ab032e062c74b8e7f0ce20bf411a871b0fc643b494692e91d2943b674783c30b42485c797422f845a3a6c155861528ca3a5ca0b818b1cfe19c417e82350e361f8c11785a31d2a0f0c9468e8e9fbb3a147978fdc8e2b3a1c07f87151d16519474b90ed1d224f7c744808b21e707fc14e822d1d3605840c58e7f05fa08dc38b874b0a69433e0c590cea1db08b474d9087a8ca437c74b471581fe1c540cb808a8e2b3a1c84383570e29421e1168e971d3619fc1ab8e8d05f219c458d422d845a421c7484715a0820c5a116c0ff045a3a1c129934708bf0084043422d81fe4854742822d08be3a3415490ed04b63a2c17c963b0e2e4c543a5872f0e2a3a749ef81851d1200841b68285259a4884163818b1d2e4d748798e7e8e2b03fc90a8e8521da117c746963b262a1cbc38b874b04b63a2c17c822d28da3a5438a8e7f009243cc74b471581fe485474290ed08be3a34b1d93150e5e096c745946d1d2a10dc0c58714a1e705340b98317064e12cc8ee85631d3143b622f8e8d045a03fca328ab50116021c74b8e8f0316008473f831706062c341de90e3a3c23a52843d0871d3a438c21784231d323a543128710a1c7421c8798e9c8a5303fc9b7808726de0af407f80670496094c7428e9b124a14a40708e9121c610ec74a9013a1da437c80950e3924a019c8718e951c76487c74c93f989623a5a9b7c2bd00ce006c02780511d0a3a3c9b7824f04a63a2c74d85291d220d7c8768e9527ef58a474e861521014dbe00f96048a53019c07f8925057a038421b8e95088a3a74309843d1d26110c74c841f0b260d5c745863101ea14a474b86c31d1e105c91483bf193d14a633883c90a9e11843ca87df0b4a44acaea8f2e88bf117c29452e98c2608ba3b5c3c70bd70e9c1b28e8e8093075c14f80491b5603b4760816f1d0e4ba43b18733068a0b34346860f0dea3a2404992eb083e17ac74e82bf0c1501260eb80ff032e4034361936f259a022c74c8e8f1d0a0084024875f27ed012698a876b28423a1c1cf91e104a63a4c74a8e9b06c201229fbc29f068a1a3c9f4c1851d394f7e22280ff00ce026ca2c53cda3e23a129e4c4b31d2e4f16910935180420612294c5291d22421c74e82c120d243ca294c06701fe460c74492151d0a14a412d8e8b054607ec11693c5046e1c4c97c827727923a742db90448a53019c07f92151d0a08b4a328ab5010e3a5c00d802101c20b0474e83a70275117e22f8e8704a6459a22fc43d1d2610dc74a8443083e019c07f93c91d3a117c9a88e8a88bf0aac07f92151d0a07ec11680631d26025474c8e9501ea185c9e68e8f24524f1411b87130e364c543bf87990ede506c294845ea79b3a140fd822d01fe4f4c0c593c51cfe08dc9518944a7930b040c28445005a03829e2c2f301fe3a1c17e82939cfe4d340c58292a77703d474a80c101c6019c827823504623a240fd809b1d0a) (q (ReplayFast.packedGroup 6 0x502c25b833f064d40a621382ad0edd080603181ff01de0be4100925f1d024c5494d81cd03ae3a0c73f812322f602949f98e96a0270abc375500f84a24bc2806c0491d063a5c2aa844b0a4215b41cf844b088a3a4c1d383651d1e105c91483bd1931402e22282b51f6a006c492881d1d353d264928e9a845f3a441178e99096212e48ba422f9d0e3a440fd8abf0e2e48e498a84310556058403180491d060dd474a80ef02763a5c0c787911cfe1dbc17e822e827703bc7438e9103f62afc38d879900923a0c09d8c5f0c2e184c745828f1d35239e15a931e800f1c6c96587750d7e0e7400380768fc710c403282a701261f8c0ed83b7876e3a323f1c093054e10c407786b3876a1aca1dbc0ef06ae3a0c0e792bb096d0dd68468e9100923a0c21c810306ea3a5c3c8855f08ee0edc0248e830c563a2c07886251d3a0a8421886d51d0a183c081806500ce1f8c743888b1d12024c14293068fc718ac74586251d3a0a8436a8e8502061f8a1dbc43902060dd474b855f08ee019c74d892501c20edc16a8e8a876f3a6c1db843902060dd474b855f08ee0b0c31743b780ce10e4081892506ea3a5c2af84771f4215221bac1030872423474880491d06019c1ba8e9b124a0edc07088e71d1603c47a4906b057e0aec7468e871d1207348278717262a1c2439781ed1de215344364f499d163a6c0818e911d3a18547a4928d05ea12ca7a4ce8b00ce040c7a4888b04963a247428285173d3d267488e9d1d163a1c804825e91cf019c21c81031d36249407082d116650dd60818439211a3a4403386d51d0a0dd4745825b051e3c9c74780e1271e0d7c1d582b51d0e450474e43758daa3a14081843900923a0c078919f11ce4a341298e870fc63a7483586251d1a11dc0e6963b0a9a0dd23f1c0491d0607ec0788067157e1c5c98a87090e5e1f8c1668e89274a460c2a68e8d039a07b2473c2c30daa3a140818439211a012403388e71d2602740708f491d3a04ec7eec2bd06b53d2602482c320d60d6a473d08d1d223a3c1d5919f00923a0c07886d51d0a040c21c806711ce222c12993a71d11239e7488429012a01940248e831d0e04ec74e906b1d1a0734950963a81e70a641508fb51d1503be07780f311cd3cbe01092cc9de709f4744437586ea1c5a736ce9306da0612722c62908ed38169078e8e928b4b0474945a1878e0eec2d0494181e203b4473ce83009236aa436c60f08ed1f8e14d828525b117b615085ec8fc303b49b445a18b423a3a3eec0ed053e21b414286ee8f0f05bc6d5474d82d63a0a392c16f1cfd1c760be8e828e2b10c4216922e8df310cc129824f1d363a2c150861501e2434c4a246eda5e23a2236ed2971d21168e2d18e8510da0a14310c6b51d1118663b183448bdb185416645a383ba4a4c1ad459f85e6091a2c3c03f0bd514ce2db90591d251186155841f088610dc21e85f11d323a5474983cd01de40a429984608b030a6c0088e8a8a6b249429a8e8d0b023a2406580c1053204249c78819086a3a4474983630b0e36ac2cf929322b63a122cfc30f1cfe16760b792fc8b0f082c2944535853e0ab429a458185360a9c29ace8b1d3a042421d938e8a53093ca0344ed9d2a478474844bb849e0ac49d9824088bb0414890440b884600f41e690e70d921e6436387e10d7e1df496280ef09763a74309916908c211742cf937706be1784749840b087e1e1c74c87e50a5a17b42f882a71e2112ee01e83cd21ce1afc962844126ee3a4a25bc0ef0975101615f844b04a609441268dab1d1639b4742803d080a3a441da90e70d7e1b1498b8709096e37642238e831d3212ee0be8e44896f3a2c15f86070b6a239a202c03d0896111490684b71d1e16d41e090e70d7e4c5c3b382771d1250e4749840508420d841f044b7857e111430344b39d1e0d7c840422d849e094c745835d1d35079e0f38e8d00ce040c1168e871bfe1c6c3b284b91d3241ac2af84392432152474e92a70683183c34685f0845b0af411682531d362494469950e845b0af4081916483cf08b40098e94822b007c120401380ca012474181cb02d6108c07982c91d0e0bec00981150dda4b7c3b1874d0e0e4a6c19381ed03ce3a242a9820b067e024436d829f055a3a2c74e824f2bd90cfe0e286f923ce1d3c7a4833f06820ab449d411580923a0c0e5806502a612e400591811d321b6c04c829f055a3a2c74e81012781004e0248e8301e6108c0b581cb1b2648e4384815324a2079c25c84bb096e0434009811523023a6497681c51d261bf438081b90fe21a2c74d85810c320ecc83f42c985f607ec154823705271c5c98a92390ede08be0058152845b0bec0248e83039608b474381fb055208dc38b8761068a12e43468e990abe5842116c049066a08b474781fd251908b60248335045a0d6c3159144845b012419a8e9b075a161c59881fd849e0d6a024c22d1d3608bc2948e8d00923a440fe824b1d0a404c74a82c909663a3c79783ad05263a5c90f801d269a304417d8e7e8527012474882c901fe12d414944b380923a44361859d219e3a5a164c0491d2208b474d822f03fa092c74290131d2a2494033823d1c763a6416486c327f10b2611781fd047a0124748822d1d36092c74290131d2a093c745892500ce3a3c1af93f683fb08b474d8049210e3a42024c22f045a3a6c49280ff0092) (ReplayFast.packedGroup 6 0x3a420f2c5c10f81078634d831306a100561ed8e8703c20054744841f00c6048c7408091018e0c047488443087a111474c8e931d3a075428285b70dbe1e140f24301860a3a541ed8e8703c2005474481ff083e048c7408091018e0c0474e84471d32075497a430183fe107c0918e81018e007455f871b0d3a1dd40ea83011d320d8c21f8e92860b078400a8e89083e0f6c74381231d02031c21c8e9903aa1a720f0c1571d1a0f6c091812701de14e474a8439086a147c0f08dab01da03ac74583571d05078674080ef1d2a10d474984391d32141474e80491d0603c474580ef1d2a10dc5648b4f03c20954514822f1d09005620f83db1d0e048c74080c7002a07540e48e991d06110c21c80491d223a5413acdab21063aba00ac41f07b63a1c03181231d020244063801d265e1dbc36f92a325e61e140d68e9d04ea10f421a8e911d2a0054180c41f01aa0e7440883b11b56458c966427582463a0404880c7083e0f6c74380630dbe1e140d6802f04fe3a4c74e841f0122031c03186df0f0a1dbc979932f0f8616d40f285051d32110c21c8e911d2a0d8c2f7839d08aa0f820f2c41f006200741f283e306c20ffc1c68e8e835b107c0178445088e11047488e991d2614141b1853482af0f6c743806302463a0404880c7021a00bc0e981ad0a721d349698157083e111422384410dbe3a4474c8e930f0a14144a38363065207941f241578052008c070874d25a606b429c81231d02074c1ed8e87024e04940868031005e1aa43f781571d261e0c13f922d1d12140c9d64157806206b43f781851d2214e40918e810122031c0e983db1d0e018c09281270052008c07086a90dbe1e1499793570e9a1d84969810d005e0d8c359827f0c1a3a24346869903fe0ca41a382750cae055c0d88305060215c42ec85068d67018c2da83e50a06375432b85c30d65375634c854a8fdf06b429c81231d02024406381d307b63a1c0318031024a049c014802301c21aa436f87850e9a4b4c086802f1d321fbc7498505128e0ca4744827f12bf16d41f283630c311fbe74087830f8314641fe478380c616d42e286b3abce3a22354c6b30d523a62359c1851d22108c74a86b308523a4a359c6b308da11bcac785f50a911d360d6853902463a040e983db1d0e018c04880c70db648c40188125024e06b40918e8103a6024406383db1d0e018c29c86db0052008c20f86a91d321cc474a93af1d160b3430781851d2210a43598e928dcf4b0474446b38c0e182c2e086990cad1aa62178619830a3a4229cc0230052038c07780e108763a520d6c1231d02074c063810d004600a40178e9d0c32038c07780e11d2a10dc21c84351d223a64749868f0a0a12c474b81ad0fde1e0c614882b03cb16d413f8e88835b03bc74a84391d3210d4749850501864b4c3e081ad0a7215340f2945d1d05186674e83db1d0e048c740809103a61c54a0c44ed884e10c4276459da65e1d8c96743db9baa0c3c746831502463a04093802300520f6c07180ef01c23a5421a843b08723a4c28f8e9d1d321aa4282868f1a950f6e2ce8e9100ca048c7408dd5061e3a340e98125024e0c5432b82f30122031c30c8e9d0d663a54211932f0ec600bc9678e890b860f6a359c1231d023754179830f1d1a167474886191d3a008c0149629087603840848e9e8c3301940e98091018e00bc218932f0ec64b3c77945c7886208b43598daa8b3b048c7408dd5061e3a340e98127062a0bcc04880c7006206141cf83a71d3a3a4c20f843708863a5474c851f0d5203bc282868f12be18649974535a6ca0f92294c7330bd9044e1268e84818f00bc14c8113018e091a152c049049e040c0408e831d163a540b5861b076628120f3c4b902a63a6425a85491d2e15843a640c785d20bcc2ce8e9d0a523a4415285b50226032c06380c105320434018801d004600a401782410a6a3a2c14d829f1d123a342e185c5061e0c4432b8e931cfe478c09583631d02171c6d5804904963a0c742907d096a1b9c74b877f03ce0e3c1f092291d29171e0b7815322e248e401e86c51d0a01e495b938a8a6b4b4412782511d0a36ac74d84b70a6a3a522cec5291d22044c06580c1053200bc15682a11d1a3a2c2e38e9306c6091c1878e7f0482093c1288dab0b3a3a6a2e3c113053200bc12382a5054e3a242e382a11d160ab4746811301820a6401782f305d20c3c18886571cfe04ac740824125a2093c7428dab21bf00f4853c16f22e114a608980c70182043401790a705e6437c746830f1cfe43b474e82a705423a2474592491d0a14a46d5816f007a4ac40a950ed8062061286fc031055a4fa2853c11305323752152c113054a3a7415387691d110a9686f8445088e3a4474c90a7005e044c14c8247024e0c541878e8d2c7a0a92871c3b5233236aa86fc1130532008c014802f01c209fc744829b1d16181c16d8240a1a71a7c970848b0a95044e74382a91d1a0a8c0898e88a19f0aac74e843b254d421e350864b0b914206a1c8e88a0ff00cc1d14461855608c438d87990eca1182835c06100c6469473f5059856a0384223888c8b433a0c071806f021605a40e582f3057e41040a992390d8a01e49b485a11d0a4adc74d5041821a06cc8c044b784a23a6c49284b705ae4e3a152c2a51d1112de222840b1d210cfe362874b0e121afc3ad81d702d2))) (q (ReplayFast.packedGroup 6 0x3a5c039814f021a3a741ef8dab02d23a0c2b083471d2602542e38240821b005473f8073029e05440d88e990602048c740812902ae3a4403080c7021a00bc1368447048e1b6c91c81e70d3e19ac18d4073860a06c474c8301002a39fc063810d005e01cc6d580491d06072c1ef8e9d04da0d0a1efc1571d2200bc116824080e7005473f830503623a6418080c7021a00bc039834307b7072c0eb90208743111c34f92b4868f10fc700407382ae3a441da81b11d32048c7408031012a00047498073087e144c1fa86c90a860ffc3cc854d08b50d0e2cf92da860b06c474c830102463a040ab8e91002a39fc03080c70062008c0148e951c7610e474180e10396040c6d58169096a3a5c2af85430a06144c749809506c61b5c9d4877f007e00f41ef8e8f1d0a0ffca374301804600a407180ef01c210e474a4275a13e3a0a136c02f012602544a28e888363005473f8157035b12e47484123824609b474e83011d0e005473f81d1018e00a415a8539035a3ed47608daa835b09b474e80151cfe055c74884472a1d048e00a8e7f06023a1c17e8e8b02460c0474381571d22005473f8023005206b420f842320d203848d78dab102e3a0a0d6ce8b035a3a344a0826d1d3a0c0474380151cfe074404881a302ae3a4403080c7004600a499792a309723a64223909512ae434c92f8e88835b048c4a0826d1d3a0c0474380151cfe074404881571d2201840638023005200bc0d886d7265e09d43bf876309723a2474c81ad04fe03842da85c51d260d8c1f285032b921a341a241b182ae3a4400a8e7f004600a420f842301c23a5408191af1b5644ec7414123928209b474e83011d0e005473f81d102ae3a44086803101be0b0415d8e8d1d120c0c194812304ea06c421784290a063a6474983fd0c02152a136c3011d0e005473f81d102ae3a440638431060a0d1c745894106860c0c1368e8c868f0c1406f81571d220c0474380151cfe074408682af05663a247468329060612e425a882706863a6474b871301de4b1c74a930103610c1618280151cfe0c0474382fd0687055c7488431002a39fc0e880c701220c0496e8e86860b055c74880151cfe008c01480e301de038474a84392a1d0c060ab8e91002a39fc0118029060203bc4a08e951d160ac49d7950e86030c0400a8e7f060a0adc15e8e891d1a0bec13a4305860a3a7404880151cfe074406381a302ae3a44017824704820ba42e384b9025a3a5425a8e9909163a5c21c855f0a850c1604880151cfe0744063806103460c0436d92390c9e055c748810d005e0afc12382f305d212e474c844703ce1a7c18d430182ae3a4400a8e7f004600a4017841f086210bc2118e9d1d323a5415f9629275e091c07081030b4236aa13ac0151cfe02440e880c700c21672136c2b305723a2c74489410d39079600a8e7f004600a40f241578062055c1d341e5a03e0424746938f06063a1a0abc15705e6005473f802f01be091c0f0c2fd1d0d055e1d084431d32005473f841f03b210dc74a80ef021a031c21e8e93012a4b6c0b080d5003a4b343c34127910e001411b408d811a4b72091c6f70ec6210200ac03102ae3a7430c801502ae3a7415f8e8705823a3415d8e89225a00540ab8e9d057e3a1c03181231d020b0474682bb1d120ca40ff82b51d16250409380df0122031c08680310e264c5497c92c70ede09ec0d884290b6a07820abc1e50e2600540ab8e8b05623a1c1598e8d055e3a241368e9105f2209a136c01501be0e820f2c1231d0200540ab8e8b05663a341578e8906520ac474381ff024e037c063810d00624be4963827b036216d42db81e18a060ff47494157802a037c0188301021a048c740801502ae3a1c15e8e8d056e3a2419481271282024406381e11b56017c21886db25a606c4281876105860d0c545868d0d1e3a541ad92051d31078600a81571d0e0af4024956c82af00c427680631282049c00a81231d020244063932f2546055c746812702463a04048941882af0ae474481ff157d049e00a80df01a6048c7408127018e00c40118029017e07540e481d31d323a0c7469095009251a415e8e9d1b563a2c74383a71d2216e483783b9075e4cfc74a8e971d1e57bc0c6840f0a3a09b200ac031002a0c040f28e9303c23a740148023002a038407181571d1a0f6c743806302463a040488127018e00c421883051d060724997834725ba1f0c3e082f30b6a17cc346835083cb078474e80290046005407080e307b63a1c03181231d020244063802f085a09d434681e51d220c1474181c9265e1a743e18e8926ca17ca182c0e3009246bc84185b91b5509d613a8e9103cb00541d041e18052008c00a80e101c6055c74683db1d0e018c0918e810122049c09280c70062079418285b507c23a4c0f086a90cae170c1a88e8905e607fc92f8713262a4be43bf876f04f606a44af41e182ae078474643e18b82078432b430583ca00540ab917d1d1909d60148023002a038407181571d1a0f6c74381231d02031c21483051d320d1c0e48e83009209d48d7434780c6024496e932f001e0bcc9519006860b02440ea92dd05e60d420f2c0290046005407080e302ae3a341ed8e8700c6048c7408091024e049406380310d361a7c32b8e9903aa0794749842b2566141436f872b0f0a257c303860f24ca0b347454301874e) (q (ReplayFast.packedGroup 6 0x22c04480d302290d1e7488e8709623a140fd83471d3a2afc25bd31520f112c614e80ef083e41c474e8441088e3a4c74c90e3001e073c0ec8e830187030c73f4347853a0b0c2208e93088e3a64871809501de107c06f8f8f1b5600f46ec86d9039e3a0a105c2c31d3a110474984471d32438c1b1809500ca03bc20f820304163a14744829b068e1dbc979839c868f037c1f19392843f3a2c30d8941088a10f474e8e93043e080c1058e85233a3a2210fc43d1d2602542218e99088a3a744a08015048e09041f183471b56012474186f9043e39fa1a3c3cd068d0f8e0ec81db27390d1e02f80950542107c9ba86d9245200dc1b2923683cb4b44742803d068e111421e8e9d1d26079474d83cd0c262634aea8e8e868f00441ef83471e910f8607782bd056e0afc7468e891d3a075c049902887bf00449c7410d81d60bcc02f801507be3a2c97d924b0212107c086938e87bf0b0c3d743119d1605f49cf82f31282005404d87af1d1a0c3c18883091cfe47e435f86e52082054a19fc6bf0dca494496a4011820a3a0c0be92d11d0a005419f86b51d1200448a1433fa5a23a1401e81051d06042474a805f01c64e7c19f8e9b00e2094498892f124623a2494d801127390cfe0848e95020a3a0c9cf92d11d0a017c0718015079a01e4988833f1cfe0c3c746932d2052056474e922b096e4a6c376433f81c6042474a83cd25a23a1403c86bf0dca041474182f3007a00449288e89067e0c1610591fb1d190c0600a84b51cfe0c3c0af4127853a250400a9311262a01e4093816123da0bcc0ad42ff807a0a844a085b900ea3a1c35f806b262e0a8413b85b91d12222c74342c7857e2362144c1070c4a10ec9ec426d86023a2c74d86250876112c13680d3235e040c7418dab05fe3a1c1448e89058e0a740be894105e607a49e642c79d163a0c6d58e87060a39fc00a815e85130c04745844b1d3609b48d78e83020636ac21d862505fe3a1c1828e7f002a4fac1808e8b053a25042f3844b1b26497c94f93150e5e0b1c1449358860b0bf440b42ff9d163a0c0be80d312824adc3038e850b6a1b2c35a85a10fba4e72136ce8b0c4a10ec1828e9705fe09b430542ff92820a6416082bb057e3a347448e8705f2497c98a92cb0e5e1afc16382851d0a1b546d5818300f20f141dc82ff1d1d0c16312843b08ee11d474589410abe159474c8e832556073c1828e8700c60f841ef82c105763a3474482f926c24a6a1efc3df01c10f8603380690687408c6d543059d16250403582bf11b2222c126927b0c0d0c0674d843b02120ad41a38e870c4a0c0423a84770abe159474c8e83039e0d0c6d583051cfe01a406383dfa7b613bc2d4434784a223621a1cfb504b61bca182c16b01d6377c1a98e8c86033a6c21d8625242209b690e85a883634d7c746412380d203ac741806f12823a2c0778e95124a01dc40c93af1d223a64061c015096205640c68e96800f24944a08e8b01de3a54037807710323a441dd80c3018239fc39284b91d324ebc0358e8705fa001c11a40779b5603ac74189411d1603bc74a80c301c6005406f82b505620abc74e8e871d12413c38d877500ee3a441dd8123000e0d8c1af81611d263a3c0ac840f23da159423940779b56250474582b11d0e0abc744904f25961afc0758e8301de3a540d881e702c2063474b83cf00ee00fc70241e7802a05620d8ce7f12823a2c1588e87055e3a2482792cb0d7e1c5c91c82b31d1a03bc74a816f06e2000c03b83c71c09055e98b82bd03623a242db81571d224adc74282771d160796128907f048106c621681b1201e3a2a0d8c095002a250435a830f20d639fc3e781d125a9055e15e93170b6e055c13b816da56e3a120abc7671056140c74582510dca0054a24928906ae3a0483e8e8282570d8c21692c50739048e1dd9168819701ac3638733124a03849c782bf1d163a744a085ec818f042447340739b56030c06480cb018e043403982b5275d043600a802b003600b404e8e930852258c74840c780d64daa039ce831b563a2c039841f01c2031c743810d0b4236ac0b480c30196168a086ce831b56107c039869f0a923c4c8de40c7818603240658ec080e70afc1608e8722763a3200ac029004600c400a8e7f02ae3a440918e81025204ac039841f086210bc21484231d3a3a647498e950a260ff41fa85c10cae1a6490294131d06157cae28e97057e0ad4160816d1d0e3a2c7468375227636aa039c0731d0e06c474c81571d22005473f84b51d2e031c077894106023a5474580df0abe079415a82af0a863a74744925f1be6079a063c1571d22005473f84b51d2e01cc74381b11d32031c0118029021a072c0eb8e831d1a01241d08dab1d3a09b471d8e95210616e2136c0df069a4ad2086c0151cfe01cc74382fd118e01cc74380151cfe0184063876f262a031c11a407383623a6403982b71d120afc74e8093018e0ac47458941002a39fc03082bd1d1a075c36f878503ce1f3c381932f0ec6037c0868e8303ae150c2a5854d0d1a07b40a8834483cf048c74081571d22140c289882b1d25043603982b71d12024c06382b11d16250400a8e7f00c20af474681d70dbe1e1415f8e9d01be06c474c81231d02055c74884b51d2e15841a385431d26140c4154073860a06c474c830102463a040ab8e91002a39fc063802f096a) (ReplayFast.packedGroup 6 0x3a540818061086e038414c81b91d3a079c1258e8700c60a3c84685ed1d321cbc3998433262a3c0c99741e780163a6c0dc8e9d124a019c0098e950206018421b80e10586012474281e71fba3a1a0f3c00b1d36185414c894100923a0c0fd8231248a4c54142872f1d12519c15c8e8c8373002c74d892500ce004c74a810300c210dc07082c11d1a0afc74382bb1d1202b600a92b925a901860098e95020625040058e9b124a01247418067002a3a440308e9d0876038415f82bb05823a1c7448e8d012607fc0e68ec7085210bc7498e9925da4ae4740406180c23a440098e9500163a6c0248e830c2a0a840dc84b3277a05841ba8e99039e054c05683e08373004c74a824b20123a1a030c0131d2a3a444a0800b1d3615340308161277a3a3c1d6835f03723a742f6876d22d106e60058e9b0a9a040c4a0892500ce10ec0708299057e0aec7438e89209e4c54397886d0599018674880611cfe004c74a81e7118e06e20f3c42f06ea3a620dcc0491d0606e4746829f00ca040c4a0800b1d364bfc39581530bda183caaa8e9c83730194081894100163a6c49280491d06019c83985511d3a1854150843102a61cb4395877f0efa1f3c2f881cf03921a3474c8e81240610e4a09850323063a4c4158e8880c30b0c024835b00923a0c0e580131d2a040c4a082c30016019c83980611d0e097c86782fd20124a9496e406180ce040c839800b1d3624940248e83057a234c0708e9908761be474e401380923a0c0308e87037239fc0e5816b03ce004c74841e780163a6c30d894100923a0c0f381ed0e161ccc7789467060a3a220f3c0491d06154c8468e988027018474380491d0606e473f816b0396092c742894100163a6c492806706ba004c74e8e8d03ce154c74c90951fda0a920f3c3b3084607b4add908e8373079c25b80491d060184743824b1d0a002c74d861b1282063c74b83c90ce206e47488c5f0f2a1e5c3ef87330b4a086c16741b980163a6c74b83c908960124741908d1d3215b421281cf201a246c48b81ad95163a72030c00b1d36186c00a829d00c239fc25b81530e6a1e647508e970792423c0af922502b1054e4a082cc822b0a7421183b3211e1e5497993152399018614e894100163a6c0248e830396018474884230766003a030c0491d06072c14e806300163a6c30d894100c24c3c210904480c30254822400b80923a0c0f78e7f00c2072c0d68e9501de045412d825304b23a2c7438e8502d6467c17e94370e2e4c5495192390e121cbc0a983e1059a002c228932e822b06b474a80ef00923a0c0f78e7f039601841498e8b233e045474e81b91d2206141cf8021211a3a4c0448e992566154c38191868373012474181ef1cfe05ac0d68e9500923a0c0dc8e9303de39fc00a84b91d320b24048922285930b244d782931d16467c0f78e7f00c2012474181cb035a3a5407784230ede4b7c3e7870309723a6408a8e9d03723a4c22091870a9a150c2a485130d3e46041b88e8c859306b474a80ef084607bc73f806100923a0c0e582931d16467c3e78703265e1ccc1d48e8f22f225a208ac2931d1607bc73f82c91d22045425a8e96822b3a440d68e95022a0d1c25842c9835a3a541498e8b00923a0c0f78e7f039605ac8468e990aa60f84385873328d90a4e0248e831e4e06b474a80ef03de39fc0e5806102020b2474e8427242e021c045816b1d0a00840cd84bb1d224d1c74382fd05560a4ca1b44bb835a3a541c98115045d0b260d68e9500923a0c805822d1d2206e474941ad83de39fc0248e8302d60dd474c82c91d1612ec0d642c98b2609b474e81ef1cfe0124741810302d60dd474c84330daa3a140e5806100ce25048cf84ed08be094c74382fd286e0b2498a8e8d20e61dba22fc10308bd13b60f78e7f00923a0c0b58375035a3a6225dc437273620721f0c94103d90a3e0248e83039e3a643c883750303060474b422d88821b320f7c01502b2063c74b81ef1d22422c00a815f02b213b474a804903de3a4474181b91d26141c1168e8b09763a1c1478e8f013a03bc912843f07c23ed414c8f048a0f3a0c0e781c9103e3a62276c1ef1d22063c74b816106ea422a0f7c01502be063c74b80491d06019c846839f1d32073c2768e95086e07ba276ce93089608b4745825b051e3a3c20b9229269d08b625b919f0586012474180ef002a08b474881e702c242340f68e990e060e7c0af8e93256641ac1ad422d802a08b41d88608845b08b425bc0491d0600542aa8608845b012474181b91d26005425b8e8f00ce014477b81f9233e112c276931502be0564179818f045a08dc74344ed81de005438380a503d912de00a8ea10752012474181b91d26108c032919f01de3a5c2aa8181096e07b474387070e161c0c83a87330f9e0b3474e80930c1e420225bc0491d063a5c2aa83a9089608b602482530ade2cba08ac22d0726045497984b71d16459c25843e188460f8225bc423051e3a3c1f0c3a92745045608a818f1cfe08b40248e8303723a4c04e806507c212dc74591671f6912de38380491d06063c73f81cb0846019407780150542461c3b785530122488c74c4115845a0452258ce9109623a1c8388e85096e378a258c35d1d36012474181b91d26027430b82a10bce019c211806501de112c116946d0e6604540c78e7f03964cbcb1688aa822b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a5a00bc00f1d223a540618e93002e3a2404d9395271e3a1c0348e7f001636ac9bb87750d920ed407780f30d6e0aa47468357204e01e2079c1cb03ae09d200bc26901863a4c748800b1b563a541da800f000e3a6c0798e8704a25024163938f0ba2005c74e40f3801636ac9bb87732546413a061ce95001e02749c78e871d22030c74e82b501c200943738423001636ac1da80ef05463aba06ec2af05bd030e155800b1b5603bc836400f9d22002c6d580c31d2a03bc1da800f08823a4c9bb87750d9201e41ac871c801f107c748800b1b56030c74a80ef076a1ab44628e9d157e3a1c0078e93087e3a643f186ee801f107c748800b1b56030c74a83b501de23143568e9d157e3a1c003800f26ee1dd436480c1006e00f486640c3800e003c06f935b1d35003e06f80dd01b23a6c0058dab04ae09447428e87007a003c74e8de325961afca0a8e8301823a549d78e990972030a060c3b521cd003e0058dab002a09b42238e951d3203bc1da939705e6003a05fc16100ef056473f4063885a0f041b093ff0f250126036903501c1001e003800b1b5601b474883bb1245003e6ff803d251d001e492800b1b56003c74383df05624b44742800700923a4440c81e51d29013e10682408093002c6d5803d1cd63a4c21a840b1d29003e0078e9d124a002c6d582ab00924e540708e8900ee413c96586bf009e3a442188012809f002c6d5876b001636ac2c3807480930aac492800b1b56037c20f800700263a4440c8e950c2611840ff8e89249207ec742401387763aba003c00b1b56048c003400f924a002c6d580c7056a3a5407080ef083e111422084471d223a4c74c9377012a1dcc97992a31cd600f474292d11d0e4aa4827905b1d19002e0318e9100163a6c0248e83017e3a1c00980e30202040c7458e95022a0a7421183b3096e36bc007401380c63a440058e9b017e013c74e892500923a0c033801301823a2c06382b5045a3a540708e9308460ecc22383631d320e74909927881833a1c031804f1d3a002c74d892500ce0304070843b068e3a52060c04f1d3a012474182bb05823a24746904f2486519a009c00b1d36013c74e89250092019c0098e8b0c363a5421d80e105820d6a009c0631d22013c74e801300163a6c49280491d06019c06382b5045a3a540708e9301de108c1d9844706c63a641ce81cf0aa61dc497987090f2a07b422d81612452014496440bf809e3a7400980491d060afc4c192f12bda44ac9cf8e89003e3a14043809300c63a44032800b1d36038c08081031d163a5414d828508465702031c04f1d3a004c03180bf1d0e328caf640bf80163a6c0278e9d20163a2c03181031d2a186c14e80bf0f2e1ccc0a940bf80163a6c0278e9d20163a2c03181031d2a186c4a08445074e0d941b68e8f1d260efc4b34063809e3a74222800b1d36249403380e100923a0c0278e9d05823a340e682bb1d12024c8058e8b00163a6c15f8e8700c60a644a0801308be3a5430d94670e561f3c2108e6c80c30a14165404f80c23a540058e9b009e3a44009928d1d1e0eb40098b3280c3013c748800b1d360d7474581010c26004c90b8ab50965013e02780491d06110c74c84371d2a154c009856b16a5013e0058e9b124a013c74380611d1604049c740618026013c743913100923a0c0308e99017e3a340e680f31d2a109c06040f38026040c045816106e903060058e9b0c2a0b0c2f380131d2a18c445588a9151502fe0058e9b0c2a0b0c2f38013124a012474182bd11a608fc74a8631273e41ac21380be80c3002c74d86150586249407985e70026012474180670866073c0308e8d057a038411f810320d63a5431880bf91562a2a030c4330d1e519c2f8877d0e55013e0058e9b124a03cc0248e8300c23a640e780bf1d1a030474589410c2a013ca3340c180c23a6405f8e8d0d1e012474181cf0866002c74d892501e6019c08093951d12413c34e871b01de1d9474a8533185102fe219800b1d3624940248e8320be3a2c1598fb480c3002c74d892501e601247418061019207340e48e8d1d024004830406180163a6c49280f300c23a2c4a0861502a6013e031800b1d36249403380150e5e1cac98a8efd0462378c74981f91d0a0db4027803480c3002c74d892500ce04049ca8fb51d120acc74682f9209e1c4c3bf8101002600549e88e812512140c2898e93085a401491e401380163a6c49280491d06019c0098e8b04aa04041278e851d0e018406080bf01de3a540638e9d1bc61c5c3b0813b086e206415982d308ee3a3417c83450d1e3a641ba855f030104ee0098e8b00163a6c492813b05a23ed209dce9100263a2c12a8e85049e002c74d892500ce01840778e95018e3a7400a84391d3212e473f822f02b101860098e8b04aa3a141278e8703f6002c74d892500ce00540308fb5083e04ec86782ab1d2a3a74805822d088e3a447498e9907660d8c1ce8773254608cc17993968277002c74d892500263a2c0308fb5083e093c74380491d06019c09d8e9d018e402c2238e951d223a641d981cf001d04ee0058e9b124a004c74580611f6a107c1278e8700c6095474280491d06378c98a88c70ede073c74c84390f22110c74a813b1d2d01860098e8b049e3a1c0248e8305320ad415982af1d3a3a3474481cd0e2a1a72009c00b1d36249403389410026) (ReplayFast.packedGroup 6 0x3a1c14e80171d2210f474984431d324acc39580611d2a11148ac8e9c80eb018474a8049002e3a44003800f1d0e0a740058dab1282017c049876f2622018c7478365030a06b2031c03f0782439a030c0172619012638a8e9d0dba005e00a8017019201240ac922b02bd005e00a801705e6450c00b800f03c1005e030801702c200540a78076802f003c74380171d2a002c6d58007053a08d438d876500c22504009826d1d3a3abc1d78e8f07723a5c00a81e91d0a1444741917b1cfe076474c84390e220d0495a4061801e3a1c003829d001636ac4a080150092057c0ac82f302c237e2024c007001e3a1c0058342802f0e4c003800f1d0e0a740058dab128241bc1a383b508463a7400b8e8901360aec07080691cfe0124419805f0f9e1dbc36c86bf262a001403c8151046d01260eb80611d19005e0078e87001636ac003829d08460ed48378e9d07260d1c00a81ff002e3a34160804900c239fc8908099013a3a0474981d503920d8c74c8e830d3e45ec8be81270b6a1c843c0827b03520f92030c2c103a23a0404c8e1301c101260078e8703fe024c211800b1b560ed4003829d1282017c00a87cf0ede1afc98a8079046e05840a88076802f003c74381ff0126108c0058dab076a001c14e894100be005400b87cf0ede1afc98a8079046e05841818076802f002c6d583b5000e003c743829d128200540eb8e7f002e08dc96586bf014a01e200bc00f05f23a1a007c00b1b56001c00782bf1d3a005c74a80491d220b0c80e4049802e3a5400782b71d120afc74e829901be001c4a0800b1b5601249068e8f073e00fc1e08e9300c2018a024c00f000e005c74a82b71d120a644a0800b1b563a6c1e680491d0a0e7c0564049807a0a1475b8074802f003c15b8e89057e3a740038941001636ac00b8e9b0c2a02fc7428085009216d42db872f1d264c4450a8e111d1d02fe003800f002e3a6c056800b1b560afc74e8941073e3a442f683bb0e66406a056c203000e002c6d5800f056e3a2415f8e9d01be035c03580151d2616dc0658e111d1e017401a836506d63a442e883bb19ad005e00b921b1d21005e00782b71d12024c15e8e8d057e3a7414c80071282002c6d5805f0862005c0568e93142a0d9c20791fd0b6a0e34826805d265e3a149ab8276815b003c15b8e89057e3a740038941058616dc056824d0d9502b600782b71d120afc74e85b7002e001c4a082c326421b2a00bc00f057e3a7415b8e890532001c4a0800b1b563a3c01f83af00c2005c749812b0d7e01d2030c941001636ac12680751d0a1b1c14293c6802f002c6d58e8f075e003c15b8e89000e005c12193a71d09005e0058dab1d1e0ebc01f800f057e3a7421882b71d12024c15e8e8d0532001c0868e831282002c6d586d907c6413474c944b2409003e035800f1d2a4b8c7498061002e3a42030c00f1d2a01ac21b80e1005a478200bc00f1d2a01ac00383d7002e3a6421c888b01c23a24492826d1d3a16dc030892504da3a7474d8439000e002c6d58477267e0bfc089889480c324941368e9b1d12250430780850b9a3a1412688a6802f003c74a8007001636ac00a801707760ee41368e971d3a01841f181cf03b23a0c73f818d02b501861508429012a25040058dab00be00549978763097239fc9cb830f05e606c200bc429012a003c74a806b000e25040058dab002e3a6c1368e9d0542018436c803d02d901860058dab002a0f8c0ed81d91d1a39fc0ab815b0d7e058403c4017800e25040058dab124a038421d8e9d0a52406a007c06b000e2504161800b1b56017c0078e9b124a186c070841f043e3a441ae8e9d0416111c22082471d323a4c1f18095097239fc18796391d19003e0078e91000e0b0c0058dab203a005c120820b11b1005e0078e91000e0b0c95b8e85001636ac01e80c10d8e1ccc80e8e9d1282101430780491d12005c35a40498536018200bc06b000e0b0c0058dab11160c446ec8e82801f001c4a0800b1b56017c00a92b7211a3a1474c803d084a003c74e907f0542091c17983e3073e3a4c04a92eb017e4a62007c4450091001e0058dab1d16003c00b8e95000e3a1c15881e4800f005c74a8e8b001e01b40058dab015a3a140038e89209e4b2c35f80dd01863a4c04e80e1056a0acc74e8e8d084e0802061c0ad1d0a001c7448e8b209e4b2c35f80dd0186005c74a800f00da002c6d5842104023a3415988a501c103761518093002e3a54745800f001636ac02f841f088608041db8e98800f030c00b8e951d16003c03680071d36002c6d5939501ba507c21e860f1d1e3a4c01f83c1131902b600b8e951d16003c03680ac8187005c74a8e8b001e01b40038e9b04ae09447428e87015b02b435f92cb255e378c7448e9d088a4e52056c00b1b5603bc00a936902c205bc03b40179d16001c74d800f086e048c74380071d3618ac007843704da3a7403693951d120a9c00b80ad05bd005e0ff800b1b56095c16882311d0a2064965803d01321afc7409415257209d2007c0071d36002c6d58e91001e005c136862b1d3a04ec74382ab02a602b43758e85007a07ec079823101864b2c74186bf282902b61578e89056602b4746415386c60d7c8328e928277001c0078e9b0247094415888d8822b103c23a40f3886258dc8a081ff1d0a404c74440c3801636ac1dc84770aca)) (q (ReplayFast.packedGroup 6 0xd1e0d1851c868711eca4080748683177443b41138bba044a19fc4ef09510c560ac930502bd0c46b03871909510c3619c92ee860b08f43034301834e573217fc0c507190b4e2ef8800859f0e247d842cb88320b2602b9380858f0d6431942b7890a0314adf42af8a7e499434f8fa103ea0d6a031c063237d09ce13984750acd0aae32a82e70366584a152c38f00ae1062151c58b27aa08ca14dcd830bd235fa14cc08f00be03946d6429788763912149c0e10a820a3e05e851a850b038413dc5411b2109de2f287ec84eb176c2f49103112d09b62e785c90576182a134c7f70c39093e26984d7099227f2125ca2b0c69075625281d48487016c70c41d183a23a8c752423f844241520a1c05b094a050a119c2e305e108c634094d4809f0c6c18e82bd009d08be12e822d857a091a113d2830df625b210fc3dd0f7616ea105c4c521f9080e2f1821b0fa61ce4100d5490b1507fe328908883fb137409b81fd026e1cea0fec64720ed07ee26294d083df38cc2e741eda7fa32bc1bd8cee83d303142be92631265079e266852326e5079624183f1022e12aa0f0d28103bf20b43a887b72b7a0cba065c43f0195076e72c84031cad073e051902e8397072c0e78b3c83ab016ca58838e83a3027c7518ff905224052022c0390086011470e41cf9676072c1bc8b30839b0a4414390e4839750ac59d41c985220a1c86d41b98f5a04e40998a1c836303e405c41ad80ae11320d4c6870fd9062e2f495a6830717d4a25418183160c5a0bdc43507e905ce0fe831682db07c49434169a07a4a0a0adc1df0745055e69f8d68800b0014a19814f0b3235b20a9c453217e34da0a7d4331b05005600a859923dd04ee019827d05060aeca08412b8cce16ba093c3f10a49048e26d8f628227115c30e410d8bea1a8a082c5f91b4103ce1bf938281df0e1c25540dd8c7618dc83b40cb86ce0ff2064c13520ed031601880210281030e09b81331579030604e806b057e33f205fc09d087e0382056c523257d001e0038f011dd20a1477c40ab82662bb2052c0a51e6205e46f640a582ce05bc6e9408d8a5a34ea042cd3d0a5a353a03cc0791fee05bc70b407982fa05ac6f84077a47e152203ac64d0caa0c6a039d01709fe19a418d40639fca0f047314061811e0a6c14393068093042490c403f815623f200bc2e30baa086c6e48271052e06fc17840158b321642009c3f10b9d004669f8690801f194c3258318801b4f940b9818302f5002e17c8344800f001c8ab828b21f5001e148828721dd0016666893728463392001c6030c1611042e7400180060bcc0088e87001a39fc0008007000a4a4c74285811d120b5c81f400580060bcc0088e8700023a2c14d86208007003473f800b1b56001474181690002001c0718015001e3a2c08582a100063a74748826d07760cfc03c400f8022003c7434011802a4b540068e7f05fa00041518e89000e03448678e95053a3a2c0058dab000a3a0c0b480e3280a45c491c803f007a1b147478e8500f2507c1e68e9a800b000400381051d160a7c74682a11d3a0a74743800d1cfe000c748830109723a5c1d08e988007000414f8e8d05363a2414e8e87000e03549c486b48003001c00092410002002c00880070216000c74980052095000e0068e7f001610b42158002802300040038109249500160068e7f000e002c2118431085e3a548d780039d3a01cc74c4001801a39fc0058dab02de000400683db1cfd00060008e870022003473f800701c6002c6d5805f2532000c01e92db1d0a0bcc0094001801636ac0068e7f02de000402486be8003001c071800b1b5601c400b800100090126372800d1cfe0054a0292d4802f001c0068e7f03963a0c8d781d91d32038c0058dab24fa01e4747908323763a42002c00701c6002c6d5805f0ede4a6498a80050461004e101800701a6091a008c0911d0200540d9400d800e038c06880cf001636ac00a815f02b20584915800d1d22004474580131d0e0c3c18a830d1d1a005c742820306d2366c747401782c2002c3ee8daa80270044745829d001636ac0068e91002a057c0ac922b02c20bcc00380e31b363abc11a8df900263a3c1da92cb018a3a6c8d786bf044e3a0a008c00d1d2200540af815924560584179800701c6002c6d581091d2a0ed40088e8d061e3a1c03c86bf25965112008c00d1d2200540af815924560bcc0078e87000e038c0058dab0552041474181cd02123a541da808c801f001c00580111b55003600a815f02b248ac0b0800701aa002c6d5800d22f648341ec810b26264112006c01502b2001c005800d235e0682006c01502b2001c005800f001a3a2a007c00b089600540ac8007058607c4085400d820a0682003c00b1b56005400380171d22018474a800d001e110c2228e991d3a073c0ec8e831cfe01248bd8e970796153c7fe4049801a005c748800f08863a640ec8e7f002a0292007c0171d22003c743800d00c639fc0eb8e8d00da460c74480490d7e4b2c46d4063800e003c743829d002a057c17980490d7e4b2c11a404980c23a5400b8e91001636ac03185ea801b018474a8049002e3a440368007001e3a1c14e800b1b56250403a8e8900ee3a3c01f83c100c61b6435f8095001a4b2c7498237087a460c17c8e8c80ef005c7488365002e3a441d3800b1b56017c0038941001e) (q (ReplayFast.packedGroup 6 0x1dc41bf87739d6a54622ddc5bb17391bf62ff94f88b7732a462a8667225e2aac05481a71f2219ec2dd86fc8ee317742f08cd08edf02ec0c8805309551db609c93348ed70fc48de85cc8ecb32c4a128cd28ec7086c50047578cae1d3600c8e328d97006429e90490d961cd239ccdf719611cd629e86a085270fcc149472b8af224b2394c6bb2ada187a297d22702250a961f890510a36122c0d941db8d0e315a0a3c32317f1034629e856880d713246274069854a4972033c9ff0a7a2822031c68523ed009e1928b5a804b47240ac402383b636da00cc52f00c6009c00c80230e5600940a0806900ce003442c402580c619a4297872b004a01ac033867504c63fc2013c52f00c61cac01180190cf613bc0a38923004e409c0684027803214bc031872b004613bc0a380270aca21e41c787388e4b050425440db875e44e2012c019004a08a2031c0630032008c39a81411f0a034639a885880db18dc31f933480c7018c03680db01a2006401181411d950346068856503ed036e03680db03e614ba06dc06900ce06648a3852e80db01a40338023003201b406d8141001a217a036c06d01b71c94297406d81b60344035806900ce008c00c81410e5201b443c800d04ba02d441f884f109247c426f86188e53008c00c81410eae214a031c06b00ce018c29787290eae22bc12e8067085a01ac03495610e9a0e74255475780ce10b4035806900da09743a684ab073a210a3a6c02512c11ca6031852f00460064394814080db0c9441d4063ac7e01a4033874d00c613dc0ce40638e9a01b403480670a02003403188488e9b01a4033874d0eae212427e800c8eaf01b4033875700c725f4031475789fa1d36034806703e6066239cc06d00ce447c7db8faf075e374a39ac52f03e601a40338725228e0662399d4572b16044a397c7b527cd0f7e13883de8e5b52aca23472b89ea1c92394c4f10e4b01a403381f3033d05c66d98ee702e207421bac5e106e91c867df8de70e3b05ac706471b85f60be480846318c6244ca38ac9190ca24142389c32315091c2e3e887db0e9e1ca43a080168e13069c80c470786f616fa21ec43d1cea594c8e1470389a62e6a21ed431087a399a37dc0ff032e2ad425646f9864a273a37bc89707230e44ae941c183823cca0dfc6f7037e06f47b246f7800206ec76d46f39926165c62e46ef8dd616642ca86ed86463052375d4b50b361b9e1918c1083833b3c0e081bb1d65109e2138a8a852b1ca414a46df841a091a36ec6a106a10eb61d68fa68db746e48e383a923a51b66b2581390969024e287843f06e50246049809120f51b5e0d391b0812b0f74936408f8126023c04a8ef48d9f478c25544898cae073e24584890069028e05181cf1d56101c81d46cd95a61fe490e8873098613cc2c98aad158211f4366852129f2179c3678ae508b218742ef8a788d9f164c2fa8ad92a422b8a366cad3243a2ab443987c70d9a116457285a714c11b3626185568243048482a46cb8d4a15a406685668d9319a405046c78466320235bc46f0c651ace340868719291ab668d8d65098a34d2218cd570a5a35e2150c09b28b5017e076805f054210c494c46a9993a33b41be8cfa8d3b0ed44774287a1d63b9414390f68d3714dc6ad457b8af215ec22f464f89be136c5cd463185fa40aa310c067009a30e230dc6330d42040caf7461980023e4c1438f988c2f131c67446159e7e0002309c53b0a3505d635189490d4903ae01d80eb02ea01c2306c10908ed1826ab48cc909a2281a14dc29b1b0d17ce2348635083203ec2f841b5836a3fea2f8c41927ea10522f7c5ef1a0217945f045ef8bc617845db45edab662f842ec8d748bd7112cb0f45c78cd614f435245c585d24efa2e1c5f50d4116ee3cf84c3274116e69c393a089bb078c26e92708b6f165c42645a588b223ca2d1c4dd09b226622a8c5511019168626d93a08b3f1b143f0409f813e106a1b8c5990bc20dc22cec9a7144604cc5634587805205022c0c031004205222aec1a708fe1d5c4ee41e1834e07822aaca8302722fea2a9c0e526d9030e0618139142d15463ce93a08a9f153c0998ddc8a9f288409c89a4815702ac525453991fe49a40d94535967a176c5a04533873625a48a6841c8a5311a431a4513963e17545914511987e1754625410f821e1b3a284ca0f0bb6284a283c2151da913b61cd841c897b24a428b44bb893a12de9c38232896b4e1c17844b38aba49dcb2544b1824a057a094c1292511118669f8d5088bf04f409f803488b71784a8b40cd820e0332228c4c70979113633090ba887b0ecc6e2443387da3c7214ac5d9052910b60f98f40885710a4488429782120a5a212c19525c91086104896088171a34a1a44058cde50d20b1c08f02c5100e2f193aa87cb0ba4aff43e38b2e351a078c0f11bd50f8612795da87bf1754a5943db8b322d521b2c36506de12aa1dcccc10a5a32d21dbc39f241e10621d0c141028a016c87a4115886a04521cec64d2881018e0318fe507720ec41d58e5880c7018c1ce83c5077a39821ced1a707963952031c06323510e4e325865302b5091615e824486eb0dfc26d8a9486e320047b187d50c7222021b6c557251614221b5c52d1fe5059e0b38ff686d31fb422c87c726b2562c2ab430d8a5a0c321b1d3330ce50d862a0811886bb3d8c339863d1191) (ReplayFast.packedGroup 6 0x10be1f8956324b91026a438a6e865b162c03581511fa60c1c0ed8cc310021e7c7dc4307a092142a0a8c58b03b605441968caf1952325c65385db2b2a0c1c290921d09864dca183c32d195e05446538c972b2a32a42ed83070b150cb60a8858b03b60cb4290842f243a21cc26185930812327c2ed847d29ae2a8a217c1db19a2326c66184570ee213149b9432d865a162c0a886670cf6130c4398593193a102666c84b719890cb62c5815119a2326c661877108ae3344183d4f90bce076c439859326b105462c5866718ae01ac29e91e5111a05444fe832118150546333853d0d4a0cd413984c3111a47940ed8ccd081227ec1718c0908fa05443328aa324d604d49c6879b0e861d3c3d386b1060e0cb42608575209e10bc37444098ee20dfc29e94d10f421e3414780190cce14f4352904907ae55d420496270bd5162e66d8ccd0b1632bc264865d000a076c7b185e31745162e66681db0bb616542c5957b2b9d162e00c8ccd0b2a176c035858b0a7a412447485b908c6168c1cc96230ff21fec32686590d4e1f9c40790510a2e179c33983d72ba632b22dcc53d2c3e51fc2b345a3803223a422584630c3a588c9fd458b999a162c6578c971962168c653957b08ae16542ed81db1ec64d6432f85e72896302a2d1c58b196232bc66685950bb601ac0ed853d04e6223426195731815162e1c4858b08e2168c6508ce50eca332422b84f72af646ca2d1c58b199a076c2d18c9f03da13243b888010faa1e7ca5745a3aaf616542ed81db2b9d162e035853d0b16339444686ec8b1701ac13984c30a7a22346668cdb0bb616540ed88011ec61f542c542738a7a09ca2c5c6390cbe03cc60442738d9609cc32689808abb1e8c0fd450b8032199c29e88e9073255d405e8612896f0dfc2ed90c70f8e1fe4a2b959b0225116e29e94fd28fe540a1bac37f06ea18e431d93f12705080622d947680d70804035847f8cce53b459941fd88fe04dc25a951c80d708040358cb10032244c192832313fa302c2d18b2a80d701ac10081fd2af6130c234856f03e60f820feccb90b1616e4100858b0aba11fc32481fd064612dc0c182cb0a1507f600c81db14de21d455485e3043607f438985bb10c60b6452b46499242192225bc1db16de178c28583010bea148425b455d8b16157465b8cbf17322a9c10d813904663c9439f455d8b1615742dcccd3174a1ce410d85b88abb01ac10093b50c921b3419181db16de157454246cd80324ed444682af2895192600c8325064628046088b310b470b64431458b83b631546288b83153215762f1847f29ad142e0ed850b1e860c02285c1db1002304c66b85730c911376192832313bd12de350866b18250db6010922c8597178c2ea8ba0840332ac1658667040232f462d8cd106da19ec8f284dd0986331c60a85230cca2ac40d3855d05f61eaa1b6cc5b17462814171813704360bc4a83873e84030b2c0358201096e13741b68cb889bb199c8f2834b2b550db67e9866723ca0db423f858a896f32e403582cb0402142c7e9847f243a130c25b85bb0b461374762813517361e94171821b29d512de00c921d098621cc2dd84b706962234a2595a50ac2157c1ad932b056a038416b85ac8b77271c4cc8763027216e62dc8232896f11fc1908b6f043604dc25b951c8a1732dc500847f1556069c90e84c32a3a1e6c19087b518223d0c285436d83b61fb436642019fa6199c0ed8c5518a22e0c23f820113de19ec8f284c318a6148c40d88212a321ed43e6837706d9080610d8137243a21cc26185932a3a1e843d287d70e8208022d1c1db1552168c4cc813720ed162e0ed858b0602148c607458b834e206c180874f0b150a5614a8e4e8b17564c4ee42cb859632946278caf195232c4ac185950bb6076c4468521172e086c55282d306021f54321858a8597001466d806b0e1e16ec1658cbd08fe0c8c60a888d0a422e8c558821b034e04e4285949104650b2e0ed82cb1732086c55382d30272499c11942cb8bb6076c23f88070d761cac1a5888d289614842f3806326b2187c1eb844b05860d6c16584148e57076c2ed868b0e82201c3eb872b0cbe1df2395cb6f0436235c4aa8493046516ee62d8c5d0bb616ea387ccd319a23f4c2ddc65d0f010f764b995d280d73274655806b0b760f746668cb90e1e335a1eec6670bea0434a7c837386e60f7214ac2950fb50dce15c821306e63b5a1eec5250e562242035cc9d0b760f74035464985ca197c3f843dd997233343248cab19ae0f743c78b9e8c93060c32495831961192666d81830bea19242c990b71665192623f837f0bc2076c60982e50cbe37ec2b885c907ae13243ba926c865717945ce40958ae60f7423f837f012a534432487a106561faa3b9c0190bea18b44018f5d210e172480f864b021901ae62a8c5d18a2313c1bf85e100d51c3ea8f837f07ba1c3cacd86f68b7732746558cb90b760dfc3b887730f0d16ee3b885bb0f0e068c65b8cd1243a130c0ed881b2bbe54643da85211e1a53e4a8f8401150d1e1e64e8cab0ee233341bf81db1972336c23f84c9264916ee64e85bb0f0d1e46017952280d701aca8c4787993a1e1c65543738c9a0dcc0498d908f0f00142d48c57071233341bf90930eea32e23c2c5ad10e51e0e05481a7279d1e060ed877d89923d8a3bac1a7155916ee65c85bb1956)))) (q (q (ReplayFast.packedGroup 6 0x16ec31a8349124a164c21d80e102da040c18782648b770b642c9835b0b76372c15f81808b7724942c986350b760d6a420c599064a280a41fd2ef107e1a6e34d8d38887f507421f881c907f14b4977483ba6f60c5a41bc7eb0b2618bc16c83db87b62cca109c2130b9920ce0cd819f009a481a415c4f1266d209e0cc8ab50955207e8608eb12839207624181169033116c317481781aa151a013c66f004e26da408c4830cad1fde02684aa885f133c5a240958cba02521c2c42f0952129c1c2845e885f1214217845f070e12b23fac46f01c106b620a81ad08311fc62648ca88fdf119c070470d8e1a12a23e1c4830f851fae3378004823b047494447e3911a111ca2540c988fa03223f0c2d706b51f7e1928a1a8fbb0ba4b0b47cf864a28e23e1d52d27ad1eee2ee95a88f671a0c6434739864a28ea25ac47d027212d424b471386463082323c01703b61df46748cd3182e3174559864719921c4c0ef8cbf0a562e942f1881a83bf0ce4b0c8527034e077a389c77d182e3174172871319a5191e5598c5d002e33a466987390f66191c65f47b386721b5a39cc2e50e27076c39c8ba50e26178c39d47ab8bc635ca3ccd29503ed070e0f990848013070c00481c48e4f14dc1dc464989865622323c47f00d514ae19c91e70e9e1fd429089dd0346507223fc4832c4207cc27881b50ade147440283f129890abe8ee947a831709c40c541518a424272033c1511fa6334200bc06708fe005a0a3c2dd24e5005e00b8cda80d70c84503401780ce192400b85e30596060ca8940178c92019c03581db028e0abc3be8183111a14845568cc51036201c41088010e9e1c9c3e6926718ae2e7c00b937f0e5218249428a02802f005c65d434787ae0d1a157c64900ce076c62b877d03062234a2585210bce0abc0d383010c86191c5cf875519ad0abe033944b0bce060c0ed8a6f1f822aba0a3c067028e14ac44687ab055d14ae0358323181a14f4b108798828f051c03386490efa060c1578875276a22e4487852b124d1df61918c128a57069c240852a828f23dc0338147055f2234157944a8c93192403347298cd60d84380c45b0d61187e3c3835a8b2b13fc865452b8f7614aa1b9c10d06e61a82033c06b0b2a228c501832119b21df4035859511461a347e987b30e521c0493f834b111a512c7f184c32b4a179c2c9852103b61a2c40387410d76187c161835b03ba150c870806718a62e6c09987c1843608ca380c8a313be303c5fc813303c6076c34587010386068c41087cd02d23034a0e921d0a42130c942472983b62aa4542927f06962234a258fe3098614842f38593153223aca2881dd0e511ece7e9806b0b2a228c0ed8aab1402304466181e324fe223426195b68efb01ac3be85948f5b0b5c16880e08f5714f448a47958696512c063835a8b2b336466d832300d633340a88795155a16540ed88070d761eac1a5888d2896179c2238e6905860d6c0f881f30f5a1f0407087b316651f06015801b26fe22e448a933d0452417448747b386960d6ca2582bf0b52242c18b47ad91ee2e0c07095110c0231623d5c59503b6201c3eb868b0e822fe45b7821b11ae08cc4aa8377025e555a3cac795106e33923cacccd03b63f4c3ca868b0e821eac50381330e2608cc62e47ab83b61fb440685952c62280a3ccc32513bd1e5e25186a28f2b2acc19289988f27334ca5b8cc28f1f1c141d0478d804a0c5a096c12d01de00d2203c0ef0b1505d61ab817488031d342e840a3814605bc011c023125e10042038db88f0f0d2c04186388f030c94500477d89de48723bac21b15e91dc610d8b9e8ec74f4c12e425f84c6097c0288efa8e87133c662472b9e42568a389c21b17491c3e0f190e08ddb0b7422d85b92b8d1b3e07d80b88033006436742a180320a82244c0190911073e00c81ce8af700642bd4175803205d222fc01908bd0aae00c82aa819b006406642af80320aba142c0190509092e00c824a83df00640f740bf803202fa082c01902091ba600c92e2818f006406346e780324162366c0191fe91b2e00c8dc68d630064431439980320e62332c0190f6518e600c96228bd70064b1345bb803258a22dcc0191f41168e00c95c48b170064af8457f8032460a285c0191dd9130600c8e3a896f006484a445b80324992070c01901c100d600c8034885f00648f1432d89865362183cfab1f6612e479541fb86fe27ea0a8c5e30bb62e8a035c15108fe01aa04fc3d7013d01ae655806b02a207ec149845b18ae0cb41838cc919c22acc09c91110f421e6c3d287270e9e1d0400b8ba4860f55ec183432d80d605440fd845b2af60a4c0ed8ccf225e11f483b85d917390c1e16581db1002206c3cf8cc503b6197492983070afe048a183c1db08fa1974b2042938bea0fc409389190426192c15c810c83f732ac1838293176607ec5d9957b03b611f48979076860f00640a8806b0a7a41242dc846f08ce588c1cc86a70c9a17f4314898f0a2e23b41ad429382a201ac7ae8293060e0cb413d81fa881350ecaa380b8865b060c3738cd2860f00647ae853d268a58cc2dc41fb83b620043cf81fa8527006406f80d5052509ee2f18f1e83f732740fd8cc482a332ac66c806b0b160544183866703b63f4c90e88730986164c1968cc510021e7c13d8409222204e4a888aae84f709ec217837724a5) (q (ReplayFast.packedGroup 6 0x345c6f74a238d024e62046c08d16ad1b6e6058f62877b17bc26f83b2875b0eb4a9d83bd236e0ec48d643ad875a1b6a1d9cc290bc2178c5d4432b84f60cac64d43ad875a46cc1d991a8877b0ef41d591c281b7288c06d4c0f981e30446934c29977a1794675492d84ce24b41314c15a85248ca49cc9391b3e22ea15dc5cf05761722608c37906fa3402607c37b06fa33c24ffccf713fd302e340930b181530362f18fda981701b46944c0980da25f2602ce39020a2a62557cd870a5a357a2cdc59b155d142628485dd0bc228ea2cdc59b0b3228ea0b7cdb302de0742601c805103927960d289e4830b0e9c0c2839f01be084a5fcca3d296e28b25dbd5fd0b912ed6342868718f12ebe342868718e92e8e2968d62974310cc13780348023102c0084b9b907609925ccc27d000520ee12b824d10760d6a1f7c3ef0b9d2df6abe851896df1a1c6454b6396c6177c2ee85db175d2d8e5b18bdf0bca33fa5b1c5e10bc62ed2046c08d0a46352a5abc08d1ac12d1648789d69683000c56d4b3b8bbe178c6bb4461a3b6055e0ab852308c1243e2ef85e31475212e04e80971096028c4874b2f88b2156a3f9cfff0fe512be7d79139206212bc72c4b2386f60df45d4471d94561c72552cbe10b2e2fca1e1c3c30c19112622480e0879f0ebc88443c9954a3c3a1e2c43908e90f0e06f80d505bd0efe1e283bf079e0f0c1e48e58954f2c8c55383af0782466a591d1971c960ed48c9499b933613842758ac4957f12dc31943cd835623841d7826b00020f340de8f44957b448c7d783af1f6d2ac61e083b522e528166e68dd2879b3d7c1d78f60878b0efc1e683c5077a39d21e6ce5f079646da1e3d5e5178a13844ec43bf879a0f1c1df83c11cf10f1e73883c723a527fe6728ca108ae33224fdca0513f6115c4ff4aa79c9a0ea47284a33954e28cc22a8a0c8ba30e7c2e84a2385fa18268168a230c112abe525859714791c76707871d02d618268a48de889ab1354304498f95060d6a455c8ab131d2a9e229845914251356ab484d4954b0bf446a440188ea10ec37480d90801174694b85d08007000c2e54aa39cba4d9c73249119222307215dc2bb04f92a662e585cd013a1d321e6d1b923660f3472d4a959c4a444c1da910a9517016c1c74a8783ea16e2542cb53169240945b24727a24a0ebc89340db81b61c9a541c0d303ed29eeaa2929508ed28d670f8e2307523872393ca351c690ee639383b90a46332a1c8c3911c9d28d671783a91c61036e06d83c1076a44d206dc0db227d00e601d80390001281e72083a91c8522aea178a06887b22ac21e4a2b82de288c816471d8e3a40b2511c3c1075e40da50bc17902de3dfa4efc4390ad109a62f4826889ab133426a8a34810b277c0424a15a11a4a5ca7c48b586fa537445a4a07a92e339a4f7c271178927862298d0a810b359c29b808493bf148c04249dd856a181a4d3c37d2b4252124d2d23f2941266640387d706fa162432193248b6f16dcac58fee931f337c67147e789ae134c42543dd8fa61f9c1ee8896931b2b740d38d42930310cc2c5497d81ba3d8a4b9c65d099e3d8a4b8d323016a11ac2b7496d857e1a8a4b3c58912bf190c24d494b825e252a100c4c904011fc626987f092af56345d7494b86ee43024a4c12f0959251e26989fa928b134c4cc494196e64e845ba493781521154206493388b233d2497c017196524b6158824686eb136c1ba492b87b62d8a2ebc469083900f601e94148963005c66a4485861612c2180c4852b7d0aae343830082d31a1c0b441e78d0a079a074c2e905550186074806088070de477f42a98d06100a10fc5d7043d002e154800a92534de47fd492384a23ab2490c5db1255193e32795f692371754a7445118a22176c2e98c3c922f014ca5d464fabf6193c2728bba887f20741fb8279087d245632a88ff131d244e1be837b141524461be8c1a9217134c2648cb291fb1a1c3418c0291ef120429b830091e707c40cc48ef82723b420d0c1f303411b7621c843b0db923b62f48d7091cf068408d819e91b70b84602469b8a5a1a6a32fc65f18751b8670a8264830f061c3708971208d236634386831645023629b808c8c0b0b6413382652c2a181246ac8d513c117662ec8b790baa2df22ecc5d90bc630f2464d53114f523165e08bbd0bb2348a457c8af0b32033470444bd8c9612f2457c0cd0ef922ae79b8e771caa0efc73048a989e2070a453c46f096d229631f849491170b8c36c4887819a220633785990c8d21e611e95d0897b194429e84bd0e6921de329804e90eb0d3c2fe894a82e705cc0cc442f899210ba437c23d01c121b623784672241218e085810490bf2c242968afc90b31a1c6394853883a213e236846501c1213626b89f49087267c50780a913a120dea7d8469299a17ca3f5c599002d082e2f185d517c9052e0a5875d041604bc0a6886e819b1fac066883706921fd41ed484199f6028c51c47f585b224942c98635216e10ec3fa4837819a1fac1ed89250b260b64317863506b63d5c21d810701c20afcae847cf9aa6444469040cd819a21043e747b38d0e1eca2ddc3251371033641b87eb0b26210c2dd834907b60b6431a89250b2610ec06680e102063fb4132830f0476066409f82288b7720dc3f585bb07b521265ab85d915fd210e41b87eb0cde164c1ed82d909ee) (ReplayFast.packedGroup 6 0x7cc16086290ada111c69d42c183e60d6c2b78083058221b4419400785b21c1c1e380071eae20acb108083114d001e1e38d1705b21c1c4f69543128a51ec2618cd705fe1f9caf184831a0207d42a581050ace47cc3128006878f0b64abb87070bce0f1c7ab880385820d421e3c66f13da550c34089451882130c5118521078e159a383c66f0e0e200c04189571a25200e383880298832514a3d495786a632ea401c66f0c8e134c57b470785b21c1c6bb86a706b6158c319470785b21c1c0f98f57066a102435b8957098615a42908c4110063402620c66f0c8e137c1de8825178e31cc694821b182b1a1c60a495785b23d5c19a954512ae13c4b108521105215fc773951492af19bc323895718820c8c55ccb8114170c8c10d8c0718562a5c4cdc2e30969255e43d880d0f3a51ec1d9894512ae17947688139157125161918cc0878f191c22583c68e0f27b4340954305b219bc319844b0c8e3644af189470e0e25121e3c4df09d619bc1e3899b122616fc5054d9193da3544a3d4d8f8bf61a7c04187870bd63eb217fc4a90e1a0bfc2534d778d6e18cc23387869083105c420412d860204b2186c661061935d61a594a88d3b108c34e46fba4761bea1b5c66106d51e3e3c790ca9aa30c946064b6183e20d6a401c48305b218cc3b9855f180612a23b9d41d04f2207a374d4e70d4118b63b988030bea0b5416e86e90c59044e5a98b6102262cfa6a7cd531ada044c67d4d478b66001a585c2e105c62c2a689c6a70a7e116c65d4507890610fc2838d129a2f0644a1d81b112f602e48608d169a7b0d645654bed97a227445f68a7686eb2f645dc8375178d24be1bf837b125d2bde5b2947b11e32bdc4784d3b8c6a020c22d49359e4224d269bc6cf287618d2637d0c7169130367ef8c0d1f8d1af626f86bc914b137c1bc88a493bf277c2b749dd89ae134c50448a5914a203433986372b0d22963ce88a48d071a1c3418c6e933b11f4b2140c3893a4d2c09b80c3133921de32888768ed31e5c4ee898e84ff1da413f802f241134d616b8c4f266d34ce2f487fc9253120c4944ccb899e134c6654d238906337c408416d83e615bc2b4843908ea040c0b68e9f04b9346e0e08ebb11c255940c3448782b2121c2554d17ab9215aa689c43f2181342e18b82e7048134062b7846719c533fe2a49611088e18ca67ec4f12c4220ac567938499f313fc5674cf7830209721a7c64b0ca60d2c1a7879699eb1bc40274cf183e633be12e8e9f033106060c0835a925324a45be40f581ea0e524a2c4d71289251e26b894699d70d6c18b81f302b13136a3d8c4c97fb1a143438bfc9657134c5954b1186462c42673c68712e52c4658884e51619338e2a58568959718cc2b78ac783ea04123b6d5cf0d0a18dc31f86831a261db4565443f818a10fa49bc3550d4d1e263ce87890fda51ec31f81db092a2f1c563893719e5338622c8ccb08aa33e24f6c66f13d9337e47f8b7c8423084476b960b06b5335e21d84470acd33561ac8cd504ba48ec2544cd586b21b0c12e48099012154a668d5c92a05333e0af819c98170fc448c826d1816332621d85f0914b22943f64cc7817257d42044cc18bc2178c5b84af78bc2178c57b4bed89a22fb2478caff0bca2cf20bdc031005e2edc2e5817b11e209f265fd31b189532f63c8820c997716bc3174cb9887610e43534cb79da22be2658c6010bfe0382199c2e506651cce3e387f90e65080657f8af704022be229accb116b2177429a4cb585861ff2659c97316a1087e2b981a70902087a658c5e10a6932be26784d7139d2e1e3428687170d32b657e8afb27ce2bca54cc6332672492420e805d1531320662c8c80995311640f34ab189f249fa503ce471562281a4f8c6850d0e27c22d2c20d0459139e27385a4994b58d43034ca3887a005a499c4551265328625883cd15c1303e96695508ecb303c3b24c8f847608f45cc4c779b1e36941da8da292db19442bc93dc84d719ac0ac831a835f09ac0d78000923f247c6bf422d848e08b44b64bf389a24a12130d4f10d9e4c6c05c80bb04c2034c00f824694671a1c3418c8e93f72fbc6fa8be09187531c2b548bfa3e608ac35148bd8b9617342bc83f4917728cc4fd42db85b62fe245bc0b501f62fe204acc771dce22f445d88c3119622dc04a88be877b0ef4195424984920934317474d9fb22fca09dc74d027600d21a7c66b069e4ca2632c6810d0e18fc63280f318e5327e337957a993715c415d4c97888e09b2643c5df17b52e3e2ed85e317cd2dfe2f18b7e97172e2c2ed85e3171d2e2e5c585df191132066ab85df17a10dce2fa837298a314f41524b4598a22d1263ac805159d2fe6afa86b697e7340c2f28be28f271a043428d508ba31e4c2758bf889970e7c8468fe081e70dfca5680f28193132c0644393872617420b2c1d102ca36ca59dd0331be20ebc81c47b996762fcc2ed8be08a0f1ee42834c5f8bca2ae25d4c39f030a00cc5d449fd89e60b120fdc9fd03f6280262dd2e5125931662f185db17a9315644b8a4098a3243c2ed89d0989f0f142b4435d8c6e0d72625c41d0836040c3744c3d8bb6178c53e4c39a986106a3dcc7b91fa2207a614c15f033127be69989ef18e1304669894951a55124640394d9264a1f5c24843ef8af204ee09d83ee9817034c06a860a975315e45db4b579bca))) (q (ReplayFast.packedGroup 6 0xf7e7b1868706462ffa13bc6890ce609dc406435d800e080433785d1016e0f7c4468521000e080427591eb06ba0c9451d856713e913ae05b888d0a420d2c003820105b2060c1ad8bb30f66077447591ea87bf0804aa1435d864a283a100c201016e0cae2698016840302dc3f580b704022d8c4a6821b17620d7400b4201840202dc16c801706ba0cac49e86b08657005c1ae894506550d762f0835c865753bc4a64201816e001c1958b6304020f7c446852109d6253410d832513ae27142b3c68706810cae05b82d906560f7c1a5888d03060d6c2908bb303ba23ac31b847887bf35441ef44eb929a0c9410d89c887bf253410d9578865702dc00395532896060c2f3801707be0dec19543df87be0c944e78a3113e61c2c62a43df95aa2a741ef8a748403253410d86f8816f080406686ef0402033400380b702da550a100c007016e08043a68d5b19ce322a100c201016e33ea100c007016e10b41004493864a2742216c4cf09a6330a100c007016e51ec43d85e5102a2f443e68b9d0a5a54fa05bc2010ce202da1dec21b1b2902de05b80070402133c3a68bd90436305464140b7840202dc1de84e519390ef605b8201000e134c64c40b78402133c0038bd30d02178440387d70d161d0410084c3016e086c46b94c906ee19144a482f086e313943be4201910e08043a6837117720e5e10d894c86e308043a6894d04362e9c1aec37106f60d72100c87b101a1a04a3d952504010cae1928a0c840317845d840b7816e0804195838d819a1baa195c201000e19bc5ab8201016e2d8ca3d8ae11a5204e46044201910e08040038c9e8403001c05b8b63040102de003866f016e0cac5ab816d085a19bc5ab874d076621ec406879d11de13aa13bc323183a09dc5bc432b800e02dc337832b1a3e1a04003816d18d219bc1de864f0d16086c3a092330466124c354837586f632aa195c007016e05b41008007016e05b42f095330ce620343ce85e30bc20cac1d98a711646592a100d47b129a086c1ba416d85b2164c2cc95f2816f167404ac323064a27a2003c66f000e025405b820102da0d2c446944b1eae0ad416f8109020220ac2d980170712423421e416d812a07cc0b6882b2c4213c421c8ce3058313c4601839682db080405b8007019a14d40b68b5d168e1324a3d427ba8f656b44a6416d816e05b40034201816e025400382010696512c7ab86ed0c4e18a416e802b003600a40168087071a258c6514201816e025400380cd0ada080452f8b5d168e04e44ad4201800e025405b856d02db03340e5816d14d22c9cad6890b11162d2a0b6c8f10d02196c6b98200816f025400380cd04f62d8c05b816d0696223429e81b728961f8c7ab876d0bce0b0c16880e111f20b043fe8978858323e45b187fd119a250c48288850f0625620b6c09504f62d8c00380cd058205b43f8842da8f6340c25888a51a5105b6003809504f60b040f980cd085a130c69a816c816f1b3c05b442d8cba2d8c35e42c19056588427884390ace10b4601854a84f702540f98007019a0b647ab833506960d242b680b704f61fc43c482c11ae11e2616c874d12721ffc2f395050d6e1fba13dc27b07120b04684892f15d22fac10d80a91dbd02de4bd80b719e11af67b1894d0c7a0bbc632427b84f60ecc324c37d0d79025600380950c922d8c3c4888d0a7a14841928991135a26d43f3c48105551e2601380cd2c121a0419289a9136226f410d923506f626ba324c095000e1e24324478d869e03823c4c32506961db43f1834f10b603823b6c1f50fc109fe47b8a26843f23dc4e641bd843648d204ac0070c92223429e944b0306179c04a8027064a52244d689b51362087c4c84095800e192443a8183069609fca25888d0a7a19bc16c81bd06b606c42b08a8707c20252324c007019a19246a88325147e2804383c4d328f519266a88325148e1a04a3d89472bc6086c919837b14051676066866f028a0e2427e83e10b3a238c7d88325141e286c1bc8a008b3b3544337838909fa0f84192947b028a167450489131f6107ee48981fa869f0d2c335944b0c0208f41a7878c8adb20acb1084f108ce31d42a544eb98be29da0dec2d9069622343f1887506b607d42b088dd00ea0bfa003c1bd000e1bba23ac4df0ef90f1631e8c64875b086c0548ee8837b06f4139c323162906f60de826189a61df20dec1bd000e19bc2d4826104e620acb108599078909ce33785a916c619741928f631b2e0c8c46a41bd837a130c003866f0b521df41c484eb09be07b42cc827303e60eb4846856c84e707cc2618c4e83db0c8c4f141bd800e19bc2d482610c921c1c0f9865d037a09cc23a961e837b001c3be8b6303da06dc0de41eda9463d8c40686850d0e2ebc4228c66837b0e24a5a81ed1e1643248839093037a086c53e4475800e1c1c33785a90b32157c23a843b086a0a3c3b641ed83da52d23b6c0070c922d8c843876c8e0f001c33785a9028a1c1c88c82ef1f951c1e33784fc8c932d8ca3d877d2aee19cc40685fb0c921e24452892f1a51192667988451a0517ee1918c4c8b33020416b82668acf040c23a43c785ae0b4404180e0800f001c33786470b323822160c8250c9251ea003c707000e17ec1e389ab0106116c0f982c0878f0b640418a870583363c1ad4007800e26ac383866f0b5e0b042618af68583) (q (ReplayFast.packedGroup 6 0x2f245c485372c5d1c9632d852d0a6b14d4414470b8bc6176c62c8b8b27ce2f32375c5e317d51b4e2d086eb09062df40d98279218208545c7820b05b233fc828433b94ea29b44358869067516862d086d3193d1686066947b0b411bbe0f887e08b431b4c2d086f90ce3033433845a18da60334338872928960d2c3f187ad06b607c465883050b4233da369c6d30dde1c2c3928681099e2b4c5e488f717111c9634084c3019a1c4e10d92332b6a0f1a385c68d098624a2377c6ef0df2332a377c6eb19951b4e26f86d30dde1be63f18f468ddf1b4c0668c7b0d7a25cc5ec45c583260634180831700ea08f411d80ef0b8a48dc07046d38da61bae335834b0fc61f0c00387ad0866101c67b823b07091b4e06686bd17b225cc3438b928d7b03342644015ab5a2ce45a5837d002919de1f5821288f3178c2ed8b04867721ec40a87cd1016479c32d86950a5a113419d84790aae3afc4a74671929a13241778c09178d163632e9258802b197400a42038fa6080ca9788d68993178c1cb44958fa61e7424a849d0c861632165c4c91655098613082ca880f0d6c0c9818d00ea101c18d466d89a61d0a2fdc0cd12e5168610b894c8b3b0c944de4511864a219226fc0cd28f501b67b1894d05de01b226dc02f05ce08ecb01420584520814369442d992e17221e3c8012a965322130d4851781048e4408323024507961f88ace824709848ee83c702462ff4ae7412382460f1c26d842d03ca1f5c32e9646878f178c5bd412384c2048c1e38bfd129a20043cf821b05de25021e3c5e316ee2db45b98a6b16ea04e42d0872f0f35048e09183c70cba573c343863f0aaa4cd45fd43c78bb2176c21682931889048e0918a97180e30ac343813912fa178c5c042af87e233e2130c26109be0984216851101060abc0f9962109e220ac21c85ab08d616741e3831110651676091859c878f18e41e38f568b3b0d742fd8fd517010abe04182af17fa048c21689ed0b3a19b2288c2af17fa048c288866d86ba573a288c42d27b6167455c44eb89e220aca628ace855f098409182af09bf310c2ea84db91fa573a1b8c3c706b50abe21683f118a227b45c08c1909a6282c2788ace83db13c42b74123864607b415781ed0bc6048c1b88b768247178c0f6812306ba21ec40591e716ea2ddc29387b115e2495c24dc5e7089654120f6c2610646126c0f6842d09b62c5c4d581f32c4213c484285212ad62c6226dc49b0cee1444a3d449b885a07b432d868109b626ac0f984f1210a126a26dc42d0106196c34085f909370d747b141ed89be07b4275849b09b65602275c12309be13ac43d44df83da10b44d5849b0cda2c643be85db09be524c43d466d83e619bc23490852a06130c2908645a3d211d62f385f283db19b4338842d0cda191419284c308d24cdc23a81ec8cdb19b419185d928f519de216887b101a0b6423495050bce1ffc1ee83351eae4c9a338c66f0e2519b6091866d0cde13ac389887a89d720543e6880d0f6e1e743409525064613aa336c083085a17e4322c2610c89197e171821b02720bc2322c87b101a048c191835d0ad917e616c84690c662b2c2f38ac7098655c43ff449b86462c3a091c32302460d74130947a86bb176c5bf4123885a126c4d5812309da0c8c2ec835c89db11a429781f3266e179c2b584c31c55126e191812309361df42ec865b0d02201c7b187d709ca30d433b8e4e89370b64216868d0cde11a429785e717f217c41f480c122fa3d5c1ad849b07c221ec40683dd264d126e241866d0f86097466a84ec82470c8c21685f90cde126cac0865b0d022bc42f181230c8a1f5c4098b1110f5191621681e5184917e6191842d0d1a0b642fc865b0d0219bc5bd85e3100e3d8c3eb81e5184117e6041852f158e17e47f3463784360b8425a4347868e3c420f2c48307e2079476a8377005e326c2c445f3aa0a3e022e8c4ff0e4916ae2348d3d21091676234859d26320d5c376459daa0611a42fa93190a7e051c16a80e08adb1fb4981821b170d1546234806987e201a229ac7af08f114be23493b5028e18cc2f883e908b513ae5358b7716e62dd426d85a1267606ec868449b87e216bc2f944578e16393a216c42d0646307a216c8810bc2001c10b82611299016602c93b102810f7e17188da8723179c1c843db91ce4152100c68116dd05b609c855110f5044e1bf849a800f044c0b68201000e2d4459e83df0a6a2d6422b83db0d0e2c7a1edc0cd26b20f6c2f3944b16b90f7e0b6811311420804013800711e20f7c340868516ba1ca45a643df819a32ca1edcb51019a51ec2728b30840305b4aa0811382da001c3378201115e0f6ca2585e711e22d4c1ef85ab02261a1c6ce821b15e5044e3f687f902250f7ea2585f511b225ca1edc16d000e22bc4a2832315e2086c588894c840305b4003866f0402039c5b1827b099e2d4a1aecb1128f508060b680070cde080406688f104f62d4c27285af15ea295c5948d37075909de3eb94548403001c0b6894507b62c4413d416d800e080405b835d02da10b4a2585e7019a09dc5b18d5307be1a1c31b8c8918c614bc33943df8fda1fe46a7438d8d0e31f213bc88d0a420d2c16c81830d620d6c5d987b312ca0774475416d8402001c05b816d002e1394a3e416d8402197c0b6838d16c60f7a0b6c35d0402001c0b6865f04ee) (ReplayFast.packedGroup 6 0x10bc73d8255287e46348a7829d046910bea068553231a4ce478d43db890641441f8959d243217c20c8c6c9002a11c41d081912896005c0a785a91a0e0dec8db8eb90b3232c20c8c471002a0e840c880050b52055c2a291d48323005417b8190877b180c23880050b520a6c8eb83a193fe35944f08ce4872f15142304363842e164c1e342a197ae2fdc1b18ba48027414448c80132b3a0a82127c7930f7200141e38217049e2fa21b1c4cd0f510d0e2bd8c0a817f02fc4fd42df9bea48cc10d8be480db01b419d42cb99b60b7c6af4191a19643042618eb903220d0c41087cd0596357a1a1c68115de2fdc1de8d0e86771eac5f4432b89062df217bcb6329fe17ba16fcd491a0e114c0f342cb9a0e2abca9f8cda855731e448e8d4c84f703bc9eb424f8a8a055c2d4821b223508965d18d8a83c341441f8842c817f28cc3d5406d99b60dec6834015849e005400d802b00da089405f80d7019e025c04d80cd0cde0784165424f802a01b405f80cd0596178c9dc84e9129901b600a801b005608a400393db00da005400d802b045202fc00393b505ee178c06b809d0052026c9bf8159049e19aca25834b2c02173c251424f8a220c9447c8855108e23dc41c40bf802a035c06780970036026c01580cd0cde093c11280bf111e078600393b505be351a05fc24f017e005444785e3085e078205fc24f002a4dfc00a888f0bc603640668543111a02fc13d424f802a006c015822900da001c9da824f0bb6178c466424f80da005400d802b0452001c9ed824f013a0cac67e424f803600ac114800727b64dfc47c80cd2b9d01b600a80cd00da17542ed85e31182233446582d91eba22e446884e50e49087e340858c80db01b400a801b005608a49ed800683c3026404e8029003600ac1148007019a1974339880d10161e9c2b6851d051e2e84290834b068501b600a80d926fe150c036888d017f23e426788fb12a621fc47b896e80db4dfc47c80d9019a150c446947b12e625ba00ac015017e178c16580bf0bc617540368015019a05b4aad8325181a2d142fc89d4817f02fc0f08015049d02fe05f80150b7502fe0f084d7002a01b40b681e1098602fc63d80cd13ba1c4c4e2821f132502fe24190f521961e3c567870d074200bc1148007081e15bc0fa80bf047a33520f0c0cd03c209ec00a82cb043601b4a25834b0fc625542ce845b150e0d6a0f0c0cd28f60054036816d072e556a0b6d44b06961f8c3b685b90f1901b600a806d0baa178c657816d2ab60c945a2818313a905b6066887b101a005403685e3059617541928c0d168a275416c89c702da19244e5416d938a273c066887b102a1f344c9816d139a149c0f087af21a105b633782ae80db00540b68a1902da0054066806c81bb19741b1835a80db0c9426489cb14e60374036416d802a033419d816d195e130c19289f10e2505b60b6833b111a148400a80cd064a27c42648f63132627344e2863b05550cee00a866f02da19ac1a5859526820c6c17484ff07410b2e19289a882db05b400a956882db0334a3d8015019a05b2130c23d04b905b619284c913b5005606682610676088c00380150bc611e445482cb02da2c241a586ed0d6105b6af0816c859722a406685a109da0f6a00ac2610676137c27582cb0676137c1308223000e13ac0f98161019a0bcca3d801528960d2c3f1888d036e179c7ab845b0f2a0b0c37382b501c603ec0808ed9083a0fbc1bb8a8b1ed609046378d1b0ff239a453244eb83e620acb1084390f2a152a26fc2610676088c00384950596193a24ac4f103ca13aa19dc26108fe0cec2f195e106760984338847f019a125426f870b096e1c0a26fc5e30bb619c47ec84b717e9125619d82610ce211fc06683db10f620343ce86ef09da12521edc5e30bb617547ec8bf117ea10cc2a8433b84c20f6c26f84c30ce207cc2b4933708720cea26fc2610ce2137a35ec1f3019a3d5c19a83490b464a44414467186961f8c3d68f56896f07cc16c84692a0657247ab84b72a090f6e130847f03e6193c2618569266e14ec3d68f570692168c469800707b60682327c2610b42137e066947b09bd171e1f8925d0f7e0aec00f93528b430d2c2e344df84c211fc3384397819a0e5a23fc1f310565884278843908fe1e5419dc1f319c5098633782610676137c2f184790cda2c2432785a082db2be457d816d14a11686066887b101a1e742f185a1196d19b639486f88b432be409c8a508677098426f85e30b42098426f85e302c2033433686f9161221ec19d880d0f6e32b2336c26109be11e42f185d50446001c066866f09061ca4584887b1016479c5818afd20a211342d7961129e516862678afc8b1b086c1e344df8cda137c130858d019a1be413d458d84c21af45848729111a005c2908b050b1a2bf2130c66f0b42178c369864f04c11c2e2f085e307662eac0b68a708e07178c2ed8c3d179a05b45e144958bc2178c1d98b9516461252324c37d0929098636985a10bc6058406682610df21c2c32442618da616842f18161019a1bac324887b101a1e7437782d9067633fc38182a504c11c0e47783b28ddf178c2ed8c3d11de2f0a375c66b0e52512c1a58adb0c021bbc1424649978e19245d346d38b42178c36984cf0e051b4e2d08161019a1b4c37c86eb0e1721ec40687b70bc60cec38582d90e4a))))) (q (q (q (ReplayFast.packedGroup 6 0x49d200cd3ed04260fd41b380330042031400c44a98952323c3558317268212aa254c8010faa19442b89601268212ac1bb95d90b1d1266002806c8923002c21f4479826629120d4c1a907d20c5a21fc4ff18e90fa6b008c8e87bb57ac90442db8eda0b6c07087ad047a0d6c18b86ab19d61bc4017801d0a3202d411485630ec6107216dc53b07d20a3a124c6512c8a405c5be42038906002c2838ebd02da080c16c852f05b609248be823d19d600bc00e8229181d080e00a800b0906141c0b6829b000a10fc2058479066a0d2434985a3105a0f741018bee88f316a42418ebd0eda11e443795d088f3120c75e87ac887f2fdc6c58aef076e32521a7c34f0f2d03b673e911d208642a48c780ed21bd081621f8204889f120c0d484ff0f1e1c34ace8077259a00fa039c483211223fc0394163836605640b1887d08c207545038aa70c1228ac14f81d7146a36cc94e8395089e4572230c0a508b2285c22a8db317590986966826088bf03541f584630be1101e0ac854b11d2101c070445785a20d4c128800f173104fe09f8068885f13bc93f41e58906414484481e103ca158480b864b2c0208443b544078692542a1f6c2291d7200bc0a090c0874353fc3288c8f05450e168bd831a854719a43288655166d06a680b832a827f157c828400b8016249404e80970052006c0158099002a04fc98281f3121222240578229119e070417185e3025e052440e82a305e258844ae86430e6e14840d39598827f002c06c80cf013a025c016801b035253fc33480a108ee0e3c20b813e835300544c2800b83524c1400580150ce20fb416c8f5706921fd469783a108d212dc1c282a087430bdc1d08cda87db002c0d48671260a00543dc800506c70d8c69743bd8a76538430943b78436115a1d0d5d9134d0d8e1b1837d19b50d8e1cb86810c2e0d8c5fb430186021f621cbd23310020bbc3ea879f12cd0e161f7806886eb1ab4a4c8aed1336324a1a1cc5d174a197c5594319827208ca0d4c015001606a4a7f83431a5d0c4e6c3942d15cd08ee3408858835300540b082f3064e1d14372800b04760d0c7f1927f0b26130c0d48c59062506a61ba85db06320df400b81db1036479c3d381db19ba11f4a6a86610a5a06a434a4375971e2f9c11a8cd8847734bc7f1927f0cd2130c11d8d19002e164c5c78d2d18da1a1c1b4423b9a322e3c6558d2d1a62116411bc68122a906a649f84be827f04f40d4801503223f8c2c9866905ee04fc00b83130b6e08d45f3413f802a06447f18593002a0bdc189801505ee04fc11b41a9827a00540c8927f09863f8c2c9866905ee08ec6768d2d1a3231b40d48732847700540c88fe30b2611c41c48bbf1a5a08ec3d5419188e20e2427b819086c7086c13243439abe336c5f495d906fa13642f1826480ab01549a943198bb6095612a88210f4611f4a294313998a2f4c11ac21b134d04fe2ed8313046a165c2618771027d0c4e2ed825510021e7c40387d72466511c3b886432a350c063d18498853b0e7c1db841a84cb124431e863f27e2163a12ac63d0c7e076ca8d85970e59093e229902484771a040ed8ce11b4908de2388389046e1a040ed8da51a1a359a11bc8010f3e336492a8d2c846b164c33e800483231d94abd83a12365060687f9101076a28d209fc1db092232aa09ec6a906fe0dd2005c47f0015018e002833a80170054031800b05b21ac43648191027a0a841a4823d19ee06045cd413d85b21ac409f813d0d9215ec09d890d047608d404081810afe301211ac13b047609e419586b305b204bc132825d10760cd411a85e314fe2fdc5c886d7179d064616c82790d621b2417b832b0595002e031813f002a058417983270e8a4b2c3a3877f0322002c11b866b28960d2c3f1888d060a0c644c08542846f1b24301829b07fe04bc36482f3000a16a412785030996472c21591cf07da0fa422f81f9047645443d68237053a46420c8c063027a04fc00a800b03220fbc09d858b04a90646364812f0686093a005c0630d9200540b082f3064e1d143ad81910d1a0d2c13c800a84ab08ec6ba400b88e20e8400285a92342428c96781d3001645b437a914a83231b2400a8190846b09741b1826483230014359806c80c700540318191046a030616c86b10d9203040db82a1069208f412a42a1909e0924afa85f284ab1aac1ad84a903e21712124c84f01c2523c2f840c185b233fc364848321820cac7f080ef03660fa4207802f0be608a4afa917d018233da11ac2d90d6208d2102d0c11d620caa0c8c0150d92018c0c882552b2200142d4860305360e5c86083770675064603181910cd6512c1a587e3111a0c1418c86ab28c223fc28e85428323005436483bc80c70054031819082ab3d3c9288f3480c70b640c1823500c602040828633216e213c12986d5069233da031c2d9030633fc15281b70602018c0f88355070a041425482490d55018e16c818319fe0a940db83010d920d6c0cc8155066a0534189805504f6081423d83d702ae0a842f180631a910e160f883550b8905561ad819906920554427886315310c0612e8cef047607c41aa85c5070908d617b82d90d9233fc40f82ca8323064411a82558fc622342a187e3069619ac18090cb0f5a101a11ac6c9002a06440b082f3064e1d2c3628745259600142d483db0a8a055c7e682ef2236) (ReplayFast.packedGroup 6 0x2c00a806129fe153c0a280190496050a1bacc710f822f12125d4ff0a9e0b640a293e30a020dd4335944b06961f8c44688bf10ea005c2f3835b1f26213c28589ef0496106430c837d0b260f5c37b8bee86eb53fc2a782d906ea164c85b86352bea21e442743758bda0d3e51995d9078d050e9f18501028504f609e9232868b2af450243138f722004a6c926706fa0d0a167c0d507d6332410942258736312a052cfe306b6115c12882e726a901960018c8f23e2097200cc01100162ac427d93e3002a05142a780191ece029423e84970f4a1d040c8806105b20d6c032833506250646a25834b0fc232c2052ca211a3a078c562406180160044558801509f6153c0a293e31b322ac49f180608033002c0088ab127c613ec0a280150a9e0064052818300ee0a940a1c765059d0296005923f150607740088ab127c613ec0a280150a9e3664052866b111a05d426d85211a5e142c13e83750c3243845eb40a5801648fc54180111562005400c80770322182c38a40198022002c00a8ab109f64f8c0a2854f1b3200642a2818300c31ee4a6a8d2e803322340ab8fc880230044334801900c20d2c1a280a500320044a7f80610696002c33484db1fc60054179834f02863b4c1cd825304b20094b228225018a1882112c545011a05ae112816782d605dc0b3416b9e6a05ac7b4422588e20c9c45d87472312445478b8fc521ae4c249614143801606dca7f834b0cd249fc7f1801505e608940a18257070e0a6c0aa80c507450e1e0ac934124c609ea0a1c00b29fe49fc1a581b7044a15142388603069219a47f18025028625ec062810b07460fec2244143801600541798155028612aa012c02524c605621a7c35500c10296030834b0022006433480a5068b120c29c832a859b0c9c96b9250853f426484883af1c0d029600c8011014a018213dc1b7004a0552052c00b29fe49fc33484db036e029415b857d06960d247f18025006a09ec252811f122e050213dc00b002a0bcc13d8154806b19a41cd8253189601441f2803482ab151442b8327144a1d14372815505de124213dc66904f6050e12682a2814b0adc1a4923f2942142c1fe8417053e0e1c24f81d50b1604b2030c019002219a4a7f800b069e002c008801902ca141c00894ff001600640b2866909b60a0c7f1801505e61514030835b04a2095c12d93550252023401ec03d014605f47298e371c7e4f4470340a3a18642e482b93d1217900f6238803c80c3002c33484db050648fc1fc81b1011e53fc23883a50a8a180c93f8fe3002a0bcc1ee81b70f5a0934129829f1cde02140a180a301da0ee403088aa810b21f42a284710c06021407683b91156029450b84271c910a7e8bd92630049059633484db056e15f46918fe329fe059410cc35b04a20f720b2ca83247e528428588f4803316d400886690016136c93f94ff002a0bcc00c868d28960d2c3f18a15002e180413e86f90f8601cc14287ad08e2038c3f080ff01f205949a081432c022a9c5038609023e0a7c0eb83450ebe1d843a48731064e058c166416588e2005c50a90c1042a056410c8db502ca22ec1778286843311c44e9846117cd006600886690016136c7f194ff002a0bcc00c845707420f6c63d821906920d545cc81b70ae2108c9a09645049a094c046854500f20c9c3a286e5087e124685a90671c4e4654801443f8436274a211c01129fe3f8c2c984ab06ee2e3c9a4421987b631ec2a2800b0b6a136c2c9835b150648fc0208b990c1652842b8800f2c02093412988dd26f6038c2558377011a0e54211821902f33df40bc8e2684330bbc10d82191f9e3e6c7538f9488472d149a44019802219a400594ff01d20abc00c923f0692132a1cad189222a0e548b543b988e20c9c45d874b231244542cf8e7281470ee45128a2b014636cc5dc852d1759021623883b9010a11845124019801603a433482af036e0d2426d927f1fc653fc00a82f3003247ec1d08b9901aa0e4c32982cb09564d0418e824d04a60a6a165d3d304490abe691832b04f206cc00e896c85371514238824900f200f619388bb0e96435c88a8e730d8a00f2124c3b90e3a2892112c54508e208540a1815910ae22ec51290d721423f149be8e728353092469140e99fc653fc1ee823d04a20d6c91f81a9099501865158aa280230184005801500220b64112829b0cd60d2c3f1888d10ea0d6c26081f70a161074abf88f5070e03a428785d124c6204214dc2d905360d24150429b86b62a0c1504225887e0b2a008c06100160054008866b06960d3a008cd8914660a6c41087ed0f9a20b400884830b2a045c1eb89011ac629241128bf315d5074ea25834b0fc61da2008c29b0022361a030c00b002a0184248406597ae086c3634061855e12a416c8183175201841a48355109e13243198635102e179c2c98bb502ae13fc26a91c521b24744a1a81d30bc601920e9cbd713b2078c53f40658676288c1d48ce880c3060c30781b706b62a0c91f81f70a16041c2a381472afe529c0ab84ff09aa47148b790a52346462c8e88f1900ca108c0e9806089530abc5da84a9066a0d2c3dc87ed105a055c25b8d6915de293c6c684d10e1d12a615786f9055e2ed403187b9176a12a2031c37700c5132e305821307ea00cc2bc8b9889930384082948d0425124600a849105970bdc16544b78816)) (q (ReplayFast.packedGroup 6 0x19e433d93050b2613bc26180c30eea2cb44d78b1d05c607f2061c37d018605ee3d087d711ae2c020b3c6690cf613bc0058b4882230dfc1cb403b987211c2007c00b001e3f8c088800b001e00ec93f86690142130c7f1859302ce05ec2f18a751776266c5c4417b82f62aa4629899b194d05ee4d38d1882cf49fc33480a10986059c2f1817d02f62a045c9899b178d05f65378b9713362e0a0bdc5e302f6114439f8a7906322e320bdc5e301422efa0b3c66901423f8c2c9817b0d02059c0ed417ba4fe19a405084c31fc6164c09e4167934e34c209ed4cb027a532491988210ae2190c1bb87bd02ce26640bbd07702722ab20b3cac118da34ac9f385c71a21047e1be8264807749fc33480a109863f8c2c9803b022319b42d6403b8eea56b4340803b0bc62c0201dc9991691003e04d800f0076002c088811e821719a4085415582ee42d208fc2d51fc63b4c00585930cd205540b3887710ae047c0a08353003e4ab20bbc17d1c4d059e334802482ab26444d689a9076e26ea088c669150648fc1ab845d0217342c18d403b801e49fc0bd809b09f2002c1ad834b023608ac3348cff004a21dc69181b70446042c01d81108237022c8a695f88077088c01d811f0282014c03c816f10bd04465128991135a26d40d390668077215c01d410b81ea54f40858167263a01e2085cdfd0a4e56b207cc5ad1fc502461c481cb21e2073476f404f828a0bbc000861505223e2a00cd381036203e401083fd0be1004607a89b30db22642007c09b1fc619a400882d50c4e248c1518041001d004604d81831fc605ec93f84f90cd2002c1ad83490992035400882a303523b5c00c876f117a1894085931d12d212aa00cc09b030605ec334927f09f200440d481b706b60a8c76b8349099233fc30785b500160bcc1f78533109e042c059858b0eae013c08d803b044602440bb817d0032370a048c223012242bc8568e0b253e42aa048d40f0266006201dc223144a03d44c890b51efa06ec83340118136060c7f18ba902f60d6c1a484c901aa33fc93f84f9091e002c111866925e20044184830f02aa007c017803303f2083c40893790942127c95e808903de215c312887d04920fd407a8091222a0ffc7138f7d221a4414833803b06be0ed4088838082f749fc0058a8306aa04fa0aac20d002104fe334810504820f72082c02f05ce0e1207ac21b135103961c4940f039606ba057cf711b863ddc7bd869d1ed90276062836481373f8c00585ac808b00bc173826a801f0d4c2e58923001d00666fe940f03c63d947ad80f51eb100461209605131d002e00a800b0022006c014801910c2242444481410266025c00d809b0056026405788cf045207047b78f3b0c2a0ca41ab8f72803353fc00880d901ae033c01680290036002c179927f074e4b34261801909de050446e838f10a20274303944b01ae036430380970002006c016838f124a00ac04c8229008a25fc07288ab116a3042072cddb01ca3d4c79c90a71bb50276067801b259a035c014809b27b610041a2884a8033004406b94ff01b20064303944b1312004400d802b045253fc00c89771e9a033c4928029001605040fb898b013a0b0c699885d12d6240c49384e7110502760058011019e07dc014801b0282035ca7f80d90032181ca2592cd01320054179835b04ba0c3c13781548033004404e80290136002c00c80ab86960564b0085ce80330044a7f80d901ae027404d8f3c8023002c00c8015002253fc522813315cd004600c94ff002a002c008816d0d6602ac2f6882110021e8c933813f29fe0dd41a1810506fa537a09fc0150016004400c80ab027e05ec0c5413f827e062a055c019002a02ac0c5d4ff191905ee1a4833529fe05b408282330e6e1d3cb2d82d905422b9c28381a705562f3a09fc2d929fe0d6c0ee813f020a08cc39e873f0fae1bfc48f8ae706ee1d94a8081c6827f0b641ad81dd29fe04fcaec82330e7e1bfc57392831a9104fe16d85068157006400a800b00220b640558349099207d4237856b0a421adc2f3833529fe05b408282331b0e1cdc20591e70d2d0416a7f95d881570b643b6835b020a1324319823d08d2158c18b86ab001e1bc40ac851902f5006609f800b002205b400a87b903ca564440d87e50032080c055813315de2a84575818b14fd080e00a800b027e1ee4008816d03ca5644400926704060dd411d8261154a0d0a11dc7b9069d080e09f8015001600440b681e52b221ee44009267040608ec1258261843608cc379424bab221ee42c6423b84762f3a0f2c13f002a002c008816d03ca153c09786b304960ddc19d847928e1092e255864d0ca219546478b3683cb04fc00a87b90022002c0b681e50d662004933837504960c4c1a184e10b35092e00a87b91002499c1ba834306fa0e5a0f2c00b002204fc0b68015000a1ee43598499078e07946a4821b04771acc53f8bf711ee2e4209fc01124fe13bc0058015037249fc27784c31fc6164c0b6813f15b63244a6a8adb028716345df413fa4fe13bc2618fe30b2605b409f806105ee0f14a6a40618cd2136c7f1816d08ae018209fc66909b63f8c0b6845702da49fc277823b1fc6164c03082f7027a086c5df406182da0e8433484db24fe13bc1f7845f027e152c20388e9003a038411482608033292452789f91496062c4ec40118022) (q (ReplayFast.packedGroup 6 0x2f7c0b78a3a800703e4334866f0016080400780a100320bdc41087a3011a19bc17b800b0cd202840018047040220843d1927f1fc6005419a835319de094c0c7831d073a337c01a912f007a340cac68d28807b198441f40158cde0bcc0b083270e961b143a292cb0cd2028493f8fe3010a3e8c03640038cd2028493f800b002a02941a9800300fe33ba001c34924fe3f8c3348253031e0e74b228ed7000500660058669001e02841008fe3007a2b6c41087a3008e01d400c808d825e1f3a00cc433010a0d241a9801919dd02161ad817304a21bc43558b7c80eb003c01e8adb008e19bc1798161064e1d2c36287452596002c33480a124fe130c7f18fa300ea01fe097803480eb002c1008adb10421dec2c9806d06920d4c01a8cef225e01bc040931b18960064070837707ce0f5422585f080db2b6c00582f306b605cc128825b2c1e1bc401a806d014603ac71f925f1c6d011e00586690142080441087a305e649fc26181dd06b20d540c68197063601d466f81291f461f3c023806d8d36019657081391a51011e30180ed11d6356c6ae8d54807b19a4050927f00160bcc1f78185002a02941a48353003233bc032812f03122a2c01e827903fd00f60b0866f1f4606dc01a8067011a2cec166829e806b080441087a30f9d006603f931b071e312a00ac35906aa06341f48cf68023006447a400f801e49fc334800b05e6136c5588011006a0d541a98025040a130c3378015007a03140ea81e90c420e8c14d403d8a8a19bc01e839b02d5005634d8a2515c204cc00a403d8a8a215c51283b8806b003c0088ab1040a49fc7f1800f002211c433484db0506002c261866f05e6151401a812f018a075408e897b03d2188400a83fb0d36011c1ad82510079011e9bd8840806b3f8c10c85450cd2136c1418fe30cde0bcc91f835903620f741fc83a504a6023c012831b11fe39bc0424011956219a426d927f1fc619bc1798165056e0d241aa83530afa348c01a825d0612195c250827a801f003c93f8fe30cd219bc1798ab1074203a476b834906aa000c1c982af099606dc06a82cb09564d0414d82532c89003e005927f09862ac41ed8545001e04bc0ea8011014a0cd41a48225002a198434d804702aa2d14977401595c2322c6ad8d45147e078c1134011a47e5284a9a400f95620f6c7f1866909b6115c1d083ef001603bc2c58011001e47ec1aa81b7025a0c3c12e839b23fe07045698a771556005456e400f80220fbc55883a101de162c255800b07b63f8c33484db08ae16d4100927f098602941ee831b03ba2a0c91f94a105921b0c37a91210832038c1eb800f17c635e42588d5b002b1164143400f8a8a1a6c0078179145900461f78ab1074203bc2c583db1fc619a426d8457001649fc2618011066a06dc096830f04ba0e6c8ff841907ae011c5708d5b1a8a28fc0f18014808f0804330869b24ea20b441887510f9a2fb43f68b8b051a177c4c6833080230fbc55883a101de162c255800b07b63f8c33484db08ae16d4100927f098602941ee831b03ba2a0c91f94a105921bd4890841901c60f5c008800f1a8a005629191de801f1514330869b001e0e52008cad11a7231f464082ef02d1003e2ac87c523ce1a444758611168a02b46a1400b801e002c00a88b300da011c008800f0016005400b87e328960d2c0f982232bae3d5c3ca86ed056a3ed4373882b01ce16cc71480fb222e02641da829d221d02fea71859080db0044023800f0016005406b892b2bae088c05f806c81af003c00580e7002200540078047017e1ee41b140bf89e220acb10843919fa152c24a880480db16bc04c806d106d02663b28389220d01b6294845f08b5011e005800f1256011c008800f0016005433680991ad22f5c340806d0bc62b5c68e809b82721632036c06d1ad1026633680990d66575c05f85e314fe2e445e282e3013502feaeb80be819f34bc09c8ae6817f55ec09e40998cda575c111806d17ee178c2d7809880db1accaeb8223019e120c03685ed017e252c1e3406d8d66004c03640cf9a7e15142d7911a8027004c84486530c9633d2061c91907e2194432582110b99026e26284b4808f0054007800b002205841798046813336742c687ab025e0ddc860854502ae446a023d5d70f720c9c45688b1160e2c9453387470d0e1eac1e394c9008e04c42ba85770d5d025e2f081108023002c0078011002a26fc5838a670436178c099809716d6512c0c185e716ce2c942b982710b7a08ca04bc6810d161d041198b2480f3178c10f4011801e002c00a8b6901ce16cc005800f002a176c1118b07043636744df8a6702661632007c0110016003c4928899112a0df4a4287a10fae235c44740118d92003c067800b00364b2406c8097005a00a404c927f00220c542778867028a214444a83a7071e22641e6837d0ac20c1a008c00f001620f4449927f0986004444c8137112a0df425d93b9111d004644e927f107a033c00d92c901b2035c9bf8e1b1136237429181f700f1003e005800f0136030c33493050cf613bc33c859309862d240b3801106ee072c1be86e30a5e01a43ba8b3507ae0e42008cb49002204d40bd849c802326b4171801080d310cc034416794a2295c4c8837d026e11f418088d680d30a942af8068821719a498288750696060c012810a8187003c00581670cd2) (ReplayFast.packedGroup 6 0x557433f84c300ce32ac052c47d03b605da051ca9513460f2c1d88e1e81431cac1d3409d8f22081a04cccb124dd02463148664811f51244c18632811b559caf7408b8116040c44f4089856649ba042c245130649ba03fc8e100260ed40d54073874a0e8c06a8f2e80db02741d14069852e1992027d08d252e1a82022c02f003a08a2005d2cd27a61fda001c003001625d201ec1cb0e41009e65294f8803306bc0d583a9002706fc82981bf26623d2a008c5dd06d1003e0d781eb075606aa001c013000600440078019004e1f8c380402783e6088c00395030a42002c45487f108d20334337864516b900660058013001e2bfc5ac85df0022000c11180cd000e009c3f880190b42512c1a58baf0bce32d47ab401995fe177c00c4027892a13aa009c003002219c400780cd001611fc3f8802705b23d5c19a80130d6e179c3ff8d70804f002c0078003002219c423f8201019a1fc40138b632b9d009e007800b0006004423f87f10ce203342028673101a1e740138d2511de2b72013c00b08fe1fc433880cd004e2b6c2ef845f17c61eb435e40278fe200662028673101a08043f64011800600440b6944b069600f2008c00b001e009c0078011016e53c410b80cd0cde002c00c82010cb635440348d510cb603340278f628023000c02282d9001e0334337800b08d200642fc82a101be0d2416d801106b501a603487df028a238c00086db09c6210a034d52d07d9013e005884d09ae09fc4cf4045801e002c39c800b092619bc00c8781019a177c383403d8cd60114af68dbe804b040455a401383e63d5c1a480e108ce2afc2b5400f8006004c005800f16b6042c07c400f802601b4005806916b6000c2178fe3260a19a400588e3028a01cc0078cc70002210c01e8ed3004a215a01ec11b004a01fa007c003260a2ea4217800b028a01cc1c48fe3009e0b5422d86271da61b3c01e81b7001d013e001842f260a002c471814500e62bfc111835b009e06cc18a807f0112012c00f861523f603947b7407f90ae26da027c223005e00748fd80bb009e0242039d27f260a15842b2898706aa18cc1ee82bf027d01a6009806d001635bc001842f1fc611a4039806900fe540c0d980852b923b642f8836d116d021629783bd0c4e45f41ad407fa4fe4c1433484690ac2261c1aa863307ba0414af64069885e49fc034845f00fe152ca81407f88d22b1c1634073803a00c41c785d70dc622dc9c080b507e23342036c00b0b5a3f8c6b74061a11a0e7c1d1836f0a2d00d61cf83d90109004e00994ff00d9005698d86cf29e2099a009c00300264c1433886b30016334c3dc847f1a4e131c23e94d715bd004e00180130f720bdc0308ada8027002c0098003028a238c00a84fd147a0f846938d992a1100560b6800b24fe130c10094d51a41004e001800b085e35ba001c0030026002c59840138026000c0058cc2802701cc0668003001612c400984cf0a5a495c24d91e88027000c03981db019a019c4b940038006002c6a940038026000c03980350016009c3368b588027000c4468521069601cc27280cd006a004c16c80dc802703340058c8915ba197419286870ce63d8c51d880d0dd61edc9f38d428007002c047807300fe13940668003080a16bc04684f71b5200540098389039646e2009c00b019a02847b183591092004c1f880c30c9a195414b81ac802b151400a91d8811b01cc06684e5080a19cc40a87cd1016479c40687b7011e002c111807f0006001c100808d0906004c42487ec811b023434d85571276112c23a408f80fe01cc2028099011e03342728673102a002c10080a31ec60ecc228874c81470b64050c00b04020334339880d0f3a3d8c67f82a5118a23bc464408f89ca1014047409980fe026416c80a119fe1dca050c2d90006002c050832b19fe0a9413c80c08143113c51c409980e6101403f84e5011f033400582d90ce620343db808d0d3614d2046cae119164f9c6a2407f806a01fa042d5d5082901fe0058d6c80eb213c20c4073800601b60058d6e806b00d4036860f019a002c640865d09a60e347b1406d806a000c0058d58808f13349b94035800600d444685212896179c266860f000a11642ab87c90f96203c35d861d0f721974a5140358006002c22c84cd040200d42ef93730a5a17ec6bd403597c62f8429680cd24ad006651f83251af5000e001801929fe088a00cc003008e088c93f86690142130c7f1866f0016093412b82590fba06cc82a803506b606647c1833506960d24185815b00322d046b882010fda20b434a8d5280331944104842116fa518c65080190cc21a6c64082f729063fca01ad27f0cd2130c00581dd031a591418b839d06960d2476b8201168200d2023c00304463f8c001824d156219a426d82a304522584a94403d87e6084a01acd5311d610c4a4d94cf0961006601e80650069003e59883cd14bd000e0078002802b2d742938b4c801f53fc0058b54800703e400187e30696512c00787ad06b633dc0f88cb10609003e001888d211a19a40e9944b0c0216d400b87e3069649fc7f186690cde002c17984db15621be413e8191050a120c03981dd0d960a2428580e301fe0054255827926f60c6c007860905d2058c49982cd10863b0a00ac66f05ee005c93f84c300160ddc0ea8215015605641eb800f08c228b40a98a0e801f)))) (q (q (ReplayFast.packedGroup 6 0x1614a4e40978d0216340758097176103ae3258c0b171a058c5e540d18cb2034461d8c851ad623b433140d18d020b7c1e3858d01d616144ce8b8c81371a040a18d20810319ec326833f24fe1c62028c37f2b42044a007c185243a062c0c28051001e34640d48185001e19fc2d38b48801f0144007818502722ab404f816715750146007809b025e07cc04080d0801f026c0c2812f0cfe164c33d86590c9a487493f818b0306027c0e181f32806068499b80d113be454c12d931b08960f646718f570a3a0fc419a805102a604e40078caa82a72b940a98ae2830748740c2818b0a9a060a0c5cae9027234c204fc09f15a5060e0c2812f0136060c33d86590c96193433f921d24fe14b40d381ad027211f42628ae50316179c2f48ae303c2172c0c785450d6a45dc3ae41ad8cfe06140d381a99a5a32ac6908459099a176c11b41a78b4e2d2409c8a60813706140dc4081858a07cc0d08081189e026a0cec321136506460f980d0831f05340cd819d03ba20bc181912904a64bc42e5418b8a5a1134ae58831029a1f3489b819a830b19ec32695c2830704bc86e927f184a49fc09c8a8e82ff04e454640ffa47603fc07792cc82fb16e407086a3056618ca044c2b5011105ee2ef836882f329642298a5c807b0e2401e89b880bb01749eb4177899a08da0b9c4d111bd05beaba83f682db238c1bd837d03f604cc55b416ba10a16b20b4cb15064226e20b3c379049d0596002928881db041c076405380a625c20b1c68511ed056e06f86dc82a7174c13440d189ea4c142b7948b240e4b9c41940c78bbe208204fc1391a31001e8628ad8800b412429e815b000a17ac0fa80e128e61a9c2fe81f30a9a16a4088400582b614f444680d12c3e001ca7c87350dd21a9c3268787069a145c0d9827911d211bc084810301fa001404f84fc800f14f40b1828f01a6587c237806111d212f407e8103018e2454068888d002e00140ae8007028a054c1c486570a2a215c056c3cd1341001e29e8772800b13d400285a90dc2088c00380ac82c7031c0ad861e818f587c82480c682b714f40ad961f086a0a3a0adc53d051e110449b4157815217742cb845506f616fc206863d0f161f5419b4155899a0da20a9c66709f9053e35284850cad04fe1ad800306a104f65428b32826b2bc410d8b12826356b45ae40f581ea26da08ec4190be203ecafc41158d02198423e93ee822300540828321145d041600a80031866025409481110bc60054001811506ba330416c81048223044408e80950cfe130c34080030a5a2f74547412d80062c32094c0031875047604a800310e63122088c00313d10056001811113d204444d08111002a284404a867f09863e24439811105c2047409489d7143e12d410d8a3a825314a423488370bee261a08ec09502223e2433f84c310e628744e981b9148e177c11840158222274c00a8095812a002200ac3ff023a00540548f89028a06e4000411d82521a042f280950222418c08e4129812a04444df8873138104764df8f89135e56344d9409580060252088c3250012000c1908a8f000621cc7c48321026619fc08e8111098631146248c250d0211f4a6b85df16f50476190811b80062c5208ac00315e104460a280030c0a0e6c5bd82d90a5200040548c1e821718cc937814708ca18e2082c605020a040c31a4105a9da0b142d386050c9a13e496692e501dd03b62b195ee80a30d9c028838a81d7176c40d40e9800609ca072c5e70425033e11c822c813f00c410a90c107e9018e75481ce8013000c6238be915ce00246af80cf00c603ac04f8d07191a0b946b785e301ca361c0748d49034e03b46bf8573076e1d542c98edd125503b60678063013e341c6468ae70006311c6b78be90012357c07585e301ca361c0748d49034e336c2fa85f3099a112c80c40e997d2178c07482931afd03960ef881b0a56352204fcd6f01d600246af90f9013e2fa42df8ae680c700240678d5f0006311c6b780eb05c257645f48d830bbe018c400926705e204bc8608d491952336a04fc37b19b500266b795d917d2178c0018c4705c2002468380ed013e352419082c11489027e5f48ae70006311c1708d6f0bc657640048d0701da32341908a452c4214843f34009991a35bcaec8003188e0b8457380cf013e35240d380e509020022072cae7025e04cc5228cdb03e607b4b1084f10e4622a40a79363036a16a40bf8ec8813f033c00180e5188d002617887370e7e1ed437f850d038a002404f40cf991a1a1c6b795d917d2178c0018c4705c2033c39d40ed87fe34bc067942705e2538c39f858f0f46257a072c49501c903ae3438c8c81d32fa413882e1090615ccaec95390ea61fa41a3833281cb0c8452240dd8ba6496a06cc40f23fa045423889970712085449890e881af1fcc1df40cd8a5a3fac22640b1803e02c2061c71b0c61030600180828177140c2a240ad8446299c5ad8b07075a2d0a055d5d716b5019e03380a58006191a035c00309ba000c0358c16813713d499b406799b2019c26180ad140613cc6668cab0bb60292033ccd900ce487405d8cdd199a176c1868c5680cf02b40338a030006331433d864d243a07cc253882b2c4210e4a45810319c604545674067995602ac2c981db00ce2e7c556809b199902ee0018c12815702ac05bca03015b000c1908c128157) (q (ReplayFast.packedGroup 6 0x3463f694f4811b189404686a08193037c1a685fd27c10306223869f0a9102be15e82b106b502ae27a800c81530de448840118d0e0b8c25a8c270022306a053c4f30019026e0018c2e811f1a34333808f29da2d3a04bc4732bde208a047c0970136344404780a3808e28a2047c08f1a96199c2db85db0b2e479411a8bc88137025c0478d15179a0df400683e311ae130c3ec87a32c962b3204bc0471452228c6a5408f802e352a033c0e9011d018603380610b724f8465c8632811f0094004406783e61bb41ad406185ba2d82012c0812b4a51cc012962b0a85009603085ad0102009406081f100c216e493785ae80c30204030802510e607c400284f7011e55ec033408f80060bd4110823f199d019e49580e901564462030c081004a001400188a326fe1bec0f8808f00c21a9435185b90a82260ca50806701ae063404d4061804a0204451808f0906000c0308699130614648a9809a80c302044518061004a023c37d937f000a1a9c2a088192942025c033409b800624ac07480c31635025e49580e90156088c7149117076a443a047c1f126fe04ac35185b90b61020602389b8804b011c4dc8025000a000c040809b011e21cc04b409b800649bc04bc4f72915023e040800301060d6c0128005056a0e0c14b8627252e019ca45808f09ee19d404b819922a6057c28e802f003a049424485c10945025e0018719047e160454580030115023e001848b2c0e06640908c31011700f406d813481030d6c01280050202020427b95dd10e502061ad8101010e013400e800314c50096001848306b6020404584a7004a522a045c0050a824dfc22d83c3012e034c0458425004a4302045c8a30b62018403384830006022c21e882727ea023a04bc8a30a824dfc22d8067000a0f0c00180e11f6a03ec04590c1033246ec047d15300fe294c1918a668117120c2528117073e16c421e408189064dfc3538519056a454c040808b02021094413408b84f20662040c0810a32454c0cf9343033502062a08fb5291501e606f867680d71874ad8855680bf006c2c340478642000c58a805f02c201ac082800d0cea011c2c980030b4e311461d8c330bb61164600868702aa05dc624406b80be05840068047020a164c00184ef184a046c2d38c451876176c4d3821b16f5017e1928008808f0584023806a80b713e4006405389de0032023c161020a04b42d38066807f176c1b4403d830228d41e083ce806b48ec2554029932a04cc09b8a88801f4a541ad400d8cf619340068029001e19fc2c9921d006a0b1401e8beb243a19ec326867f0b26003c0068029006a0b1401e8be717b6487433d867f0b260034014864d006a0b14007803d17a6176c033845902ed00f601e8681007e354c640858c807f1a0403c8d6d199a14b42ef8459008d00f66b88d6119ba086c2f184cd023e129c6984035801e19fc90e8b0116ca164c03c8b54805319fc01485a7160219fc01485a706ee003c2c9927f162a00d45aa402986ee0034007867f0b2619ec32c864b0c9a487493f803d00522f6c6b68d71199a177c26686810a5a11641a080dd03ce33ec6b581e11a8100a65c7802911ae225c2c48be717d62e7c5f2863d099a14b422c834103ce2ec40f08bca80532e3c46387d10fb21f4c8f3877b0ff200a410d821d17ce2dec5f58b9f099a1a54226845907aa0c8419e862300be0f42014c7db0e821f643e687d123ce231c178823305c2019c4728c49188a116434a852d0a62029c0788028807b30cc6a98bd3006b0b8410d8f1480531334597400d801a00d4014867b0c9a129c90e81f31056277c06c8acf19c500a601a867b0c9a003419f84a700b649fc0a0802f12c2575417f803f01fe00a401e8c3b00a30c8451c403d807a553c5bd403d8436028c0334029801a19ec326867f007a0bfc01f80ff067e014c253805b028200bc4b08029006a0ddc04085930c9648742b1846301b21c143d6826d18f62b6c14182df17b605c451c403f8cf61934006833f094e016c01a8377010219fc2c9864b243a15bc2b4844b23fe036401f842d148e290c51c8275148100f693f8168806b19ec326800d067e129c02d83770cfe164c90e85a70136050417f802902d611a41ac85ab023a18cc1eb85e716aa1bdc5af400d8cfe49fc04b800d184a34b42d3809b03390036007867f24fe01442d3822301360514045803d210a11a41ac803502ba023c057800d01e900f6045809b028a19fc2d3800f24fe00f40ae81b1001a00044d08a110152274a01ec15d0079022e04d867f0b4e022a04dc67f0b4e0642028c09b012e003c33f859324fe31145f3847d0642290c0648d051ada086c02840c9a4fe311433f85930cf619640688d7d055235b204dc09724fe026c0648c4515b60c840688a42819349fc041867f0b4e16ac1058b548137026c5d885e319f5026e2f085e517b5025e30780970bba174c2ef85db19f649fc5f28b7b01a2553a04bc60f001e19fc2c9867b0cb2192c326921d24fe025c6248d311ae211f41708321148e026c06485731b020344684805104362faa068c1f30cf6192c90e8c0b08be338a064cdfb06fa337204dc6850c7a32446a580f303c2342204bc6810c1e003c33f85930cf6196490e927f0136034404b8c3b15b2321406483391472054497740978d02196404b8a8f05c211f48fa83c71042) (ReplayFast.packedGroup 6 0x53b4042800d004a02240648083002203e400b8019004e0354aba81192b4a110c36684f906ae00dc20b804b016a4b9c0454037956a03dc54593c31851009e07a86670106004407c8019004a022406480dd0bea03a4313802700c218e403a8415016603dc1c7402781ea199ca76808080331194079401181ea199c33c802501ea199c0db94ed007a00dc008800d0112186c01386250102088c0258389002e065400c940f039605e4880403d806e03d41c480170022199ca768085004a02241b98679011a2854319808b06b6057c34f960724c6053a01bc0f50cce53b416e867922fe0d4c937402581ea199c33d80f50cce0d84041845b0cf203d42d38223010a164c01280830cce024c048809d142a005c04c808900f60e2427c8161012e038c204861b039600f423d960700c602b401b8db303a201c4362874b00660bf439381c91dd5025e04480f50cce02440418361012d022e111808a80f703d433380930122027403d4097812e05f2012c0f50126024404e8667004a01ee241803d8a721472012c0f50cce19e407a80890cce024c048809d09f253dc11180850bfa0d8404180e10712285400b80990c4a009401e813500ce036c060960722a6147a012c08500f6018c0128516813b199c49a816e812321c407a809d08da024405040ad95f22c0c57e891b15fd02862dc810a813b026404980f50cce0d84044932b013a18cc31a85fd0b4e021411185b90142142c059835b00c6030429c85188143027431980f50cce4cac2dc8635001a10cc2d38223010a17f404c80930112214c12180a10a721464012c69f00490286241960700c613e403d88f2813b4cac07a866706c203e431380dc8133024c07a8667117d024e07a86670bea170c0868099112224642e482b90125026607a8667021a19442b88ed701ea0c7c2d3852507ae049c2c988f10132228c0404099802e02240e580990b121f645a48b530aba2cfa04cc03f167a100c5a8409381260102044c00501e901fe0bb8016806703ac193403189060022016d0c1001100ae28b800880535074004401b898e005a002c005243a13d42778017003600c40158029211a00b2015c87300fe487427a924d0b260e6c2778145243a13d4023802b006213bc002801700660004421891304363dd2019c01702da00ca03fd21d09ea01f602389d28063487401584ef071100ae00d802b01a600c49fa8419006200ac069801b265600b400280cb069a0262018c02b0112034c90e84ef00364cac016853f000a199c0be841d082a4c6c018839f194604042d64031813a518a015d21d09de006c995802d0a7e03842b084f5000a03fc50a8031028a005c3338029278605649448857000600ac4d0807f00ae03ec1c7920b04b900ce004868511c61eac5394029828a199c1a2800302ba00a401580da80630e6c03e8fd7083900b633386a500363e5a013c4450141006e00d921d09de13d40a2401ba43a13d42a68111243a157ca7c843b0cce1a9400d81030f0d006e90e855f0cce53e4352801b087604243c3401ba43a13d4277855f29f2199c2b292970036020400b80050006011c015825d00aa01140b280ac8037199c90e855f0aca230c27780270cce48742af94f908761a942778389071e11ac00d8638804f53e421d8033005a00c401083890276009a080c667000600ac12e40ffa43a13d404040eda682121a051d52b27ad026e06f82ce811f165c00b4009800600240918c2c801300246a080a3014e344400b837d01362b240478d4b0d020034261813929b200342618139011e352c17086d90b060452073c1030abe4862072c17f1845033e1e08016816f0ed400b40a98776005a052c37d002d01ae17d959e802f029400b800d09ea02da00bc003199a3314609801719ba2e7c62b85e3061900fe5a3806b01d6349c01f94f71a4901ae0758d272c5601aa01fc0eb007e349a035c047143500fe01f8687153634640ed84590cce1a1c3428c670d061a2431e88730b2600342618c6b170a086c0ab944d18c21f243fd83f100d618741a680e4807f21cc2c986671a3200342618017007e05ec5de404f8bfe19da015ccbd0459004600684c30cce013c2b080a929ee19e4238908d002e00ac0b088a3032e064c0c68389068a0044080402b8056199c006804f0ac202a4a7b8a8306aa1e5a054c081002e013c076800d211a228c0cb818d0712000c11180850115013e1aa94728023000c2c982ef007a093406d8a8f00221552015c0e701f2011c07a85a701fe040400b8593001a11c408984530986077401589f714861a1c3dd402b81ce03e407a80170cce013c07f85a7001a11c400181f11146065c0c9818d071202a4067822d005600bc019820d050a1232054c00301b612bc0548c248227005c333804f001a130c02381dd0226228c0cb819307120d1467d86a91a0a0bbc63b9234822714244fb8a130d0e526a080c667009e11c400b800d145e228c0cb81930712027c1a240ff8cce00340fa80030ac2020c37e839881f321cc07ac0eb0011039e07580f501f218b4073822316862c1c5ad8a6703620eb207cc5af01eb03d42fa80f901ea020c65881f1010103d6a25926f06ae020ca7c834d09824c643c240f38c4a0372074c44101d103c612d835a81d7000c0918e0881d324d41fe40dd8d46051c31c40d18d02034206bc4cd06d5))) (q (ReplayFast.packedGroup 6 0x123c26180750eee1d4401a8dcf0002370c6de8dd10086029c21482fb065e50043688e2c806b0bbc6f0810f1b6100c60188e0b05de3702018c00302ba11c41ff803100023d54404821b147100c617790b31d9a42c47f485530d7e1d9c25c842b010642d2014c04f0855008e07a94ff0025003e07a800d09e6020400780f5001a13cc03e400f8006011c07a8023001e00a407a800d09e6002c1bb80410cea00c401a89a101ea003427989f7147203d4171800d0016127c05184a506ee086c46b81c10fa2068c3a78539065e00f419a8066806b00c44878a39006a291a020c0f5006221cc0208a39043604440138da68083243c51d8a4d006b09dc46b40319486023c51c402d8d0a268451c8087037900a607a800b001a13cc0298a830d8600a407a8053001a13cc33a800b0d862a0c24f80a306b21b7c12e400f81ea0034279800b093e014c0078a830d8600b433a805d132e091c1ac825c805b03d4005800d0d8613cc0298a8300530d64370401381ea169c302400f8026003a011c5a72135004e758800a801f002c75c80f5001a13cc00584a500a6003c12f80af132e091a007c0f50b4e22ec009400b81ea00342798053098600d4011839b1da64934042800304a6057400785a7006200b400580b1247651ac3f091fb083a09e401485210082074402388bb050e029c10d82fd10863bba020c041008e27dc4eb8567139d01064e4832116e1003e02380f500a600342798041014202ec3428023006a130c04280030b4e094c0ae8a4300d2003c0ee8799012e2792007c0f5006a014c00684f3014202ec011815d001e169c039924d073603c494a841d25ca0242020c0f5001a13cc34280350046014c1cd86750b2600440348a43016e179c350895101ce4bdc02780d5083a4b9445d8058804703d401a800d0cea164c2798053004600b434280a90b4e01044d280ed0106000c42b806900be1a842f380b71485017e07a8053001a020c27980a1001f03d400684f300a6169c4d2805f0c1a003c23b405f81ea003427989f700a6169c23889a50cea164c0ad809b06b60b0c12881a50165010607a80350152169c011802d0d0a003433a859309e6014c020804700d2290c05b85e70d42013c02f92f680d303d400684f31689017e07a800d09e600d402080470152169c029957500be105445d405f81ea0034020804709e6014c91f957501aa008c20a80598172004e00989a0808303d4011802d001a13cc029806d00e1008e07a800d09e6020407a807700820034279805f0162014c0018059017e008c03480f4804703d40068047006a01dc33a804109e602c402f800300b202fcb05915f279612842d28011018a0e8c029841d117603243d695750182008a03bc0f50082003401a84f30942017c33a81750006020402c85a504b9010607a800d006a13cc06283a300a6010403b80a90b4e269403882790051010607a800d09e6020400180f5001a13cc01a80590b4e03141d184a1016219d402993cb017e094416b82d122be032c01d841d0082011c45d80c904f202d40318099212d032e07a800d09e602c402c8353017d030603180c1206d03263ac88d51e0d03061e4913e8047105c6dd80231c7a388c14589c880e302ec03840bf845e0d6a01ac0f5001a13cc7f180a90cf221cc3268035017e0d6c255929500b202c462d40bf81ea02a433c864d10e60034279805305ae0b6405f8efb00e6493c97280ef005a011c048c0bb08e222ec050809105de445205fc0f5015219e43268fe3001a13cc25580b100b224b201ac0f5001a13cc029939101ea00342798053150602a433c864d1fc600d437040adaac611c2038c0ad00e102de517802726b102ce05989e6816b38f471a8ded227a380a038c0b51cba39cc0388e64816b02d406780b7235502d68da8063238102ce4f589c3014e0a52056c047014102a604280f4814f270c10d89e6814314dc2918a36813b30cc2968c488117022c040406780060dc4033406b80d61a52026c1b3009902668cd913f2572458204bc02723090256030865681273f0c7e685051ea1006e00d94d48117025400ac04700a600542c9808b0112024c5a28a39143a029405f4093808e10fc51c40919f763ecc0388fc4811b0d6c19a8e2113ed022e2d380148113022407a80ab037102260978003011213c418894028113014c04a408791c202a40d5405181ea164c028808705e602144fe93bd0c090216053808080a3021406c808700a2112c2c9800d014e19e424f86672c2236140158007090214dc08881df02e627da043c0870b260412043c5932ab90146028808f02510146047800d09e60142042c5931f1203d2041c43925ed012e02582bb009a00bc0d9401787a6005a03dc3d1002d01d61ea801680e30ea400b4063875e005a030c5030919013e28181b68013146c004404d8a3a0022025c3f1001100f606f804e804f116400b402588964a340019207229a013401384ad08964a3400180250c561b548a680270096005c5aa8b0116920df42638f08804f13d400b8011004d00de2628236804f2c845b28b53162a0ce406b4025801a453427a84c30896004401285e716ca03345a940258cf2192c0018103010e007c008862f2c16172c5908b6516be2c5441a8b008023000c008401985d61c7a008c0f50cce004400694ed09e60202008c0f50cce) (q (ReplayFast.packedGroup 6 0x2c00f8d2d000303d400180050002077400f800d0986006c29685590f8e1e749299487014a2b72001c0070032000a002c011001200540028d61001e35c2008c01f000a3612001c0f50002077400684c3004e12cc0084001803e00140038001002e02940108d7901ea000c00684c315ba30fc00e94868043000400b8019814a001c00c8027190e00da00cc00b000a019488887a317c608040634017800e004c005801f1a59000600f800b000234b400380010027002c0028d3101ea009c005800d098608dc2ef8bbe8003007c0008ae5002303d4002800d0986494c3d18ae9004229e2000c0f5000e000400f8003000a0034261964b0db21e743cf864105c21f1c622802705a6155c2968b8080031ae407a800d0986592c3d087790272001c00f80050022006432c86610cf2000401380131af1000607a8593001a130c03a806f002e008c0009030804703d4006818900023eba00bc00300164f0c6188c28802303d400684c32c961e843bc814d0046085c014801100de005c01280068023000c0048199002224b2014c0f5001a130cb2587a10ef2001c2c9807b004b03d43ce87c7001a130c25c85568047001c00f80270069006607a800d0986592c3cd87a70032001a010c681018d006607a8005001a130c23e84bf0a5a2fac10d8d70800f00140048015001634640038019003f03d400485a70002426a00ec47d003a1e6a00dc0f50006002400a800d0986002c68c8ad3186e355c31b8bd4803332046b0868100350026040800b1692006400480f50f3611f400c811b000a00342618b65003b1e9c8f3852d00d5006607a80ab16a5002607a800d0986007a003c0890016027a000c0f5000a003400381070aca002400c89a50e2211dc0b08197031a064c20f84370876008400e8fcf1bae3eec79a800300c629ec7d98fa526c6075c1568000804303d40038107001a1594004801908ee10ec23881dd08960014261807919222b6c0108139230a2b4a010c0f50016003426191851a31007607a8007020e00342b28009003211dc21b89a5032606340cb8907000603d400e80630012001c083800d0aca006423b843b083e037c4d28193031a05842388005001629ec03c8281013a00847ce8f8d1f523ca49b182a703b2000614c800080430bec17c8f2b1f0e3c8a00ec0f5000e041c00685650012006423b843b086e26940c9818d000a3cb47de800314f63e7c34782fb1891006607a800b001a13e40cb8022801303d40068007001615940ee844b0986007400494bd0a5a156c3e3879d0032007e9299487014a297a00ccaf90bc62d1a004cc7f14ba0b8c012400781ea001c004862b06b60cd400c8023089600a407a800d0986002c00e836b1a3231fc6fe899b14b900760028a69164e0b8c010400981ea001c00c80230012112c002800d09863f8c33c864d0c960074585802f005a34dc20893530042009423280d10a92007c0158bb70e12144a017c0f50a9a02ac088402d81ea19e4325864d1fc6001400684c316160084012807f06d623c4a7a87b708360f5ca5f804b0bb20ce4289402581ea0034261800b005a3462010c0f5001a130c0058131096a2d2a00ec0f5000a002c0408a5314b6295453480ab0672052c569401981ea001c002802505b2169ca7f862f10060d6a004c0f5000e002c7b589610012009416c85a729fe549c9b8862e8013002c003838908d20ddc2258005004604f2003c0f5000e02ac045400781ea112c002800b08e20074209840f000629ec1ad80490c1a02f406f809b00120064acb816100164f0c7b58c3102be2584123800500160084003809301860bbc5498a9701ca2484548402183823aec0c3963b05f21c5c3a58032803303d4005800d0cea03dc9e18f6b00c2006200ec471003a040c23b80df197d007600e80050076034c084813e803b03d423880050016003486a80fd015a486406f80bd0012000c02a93530136551400f801d00420d6c12382eb0786098c2be867501290046005801f005e0522002c0050022002c0188d2d006b000c1ef80f5001a130c25a8d6d0027086c5f3400581ea001443980270b2600d400985db190d00d63438c850d0e0014005800f18d900c607a800510e6164c01a80270062003c54f86870026177c53b403580222b7407a800b00222b0c00684c3014a494c3d087d711ae29f2018c00b007e2a6c2ed868701ea00144398593004e004e07a8667001a130c009400581ea00140058c7f0d0e34640088031006a02946a9403581ea32040058d1902720cb4006403181ea0014569402d9bfa12d2014c0ab0101005607a80ab0029004e9ac958b26e5003e2ed80a504a9002e07a800f00164fd402b938101f60d6c00680d309e60e6c24f800301021b841a886750b4a028c12e400f81ea003400584a5093e0ddc2798053001e4ef49078003008e020400989a501b200a402281b3009a274c0168a42805303d400684f3008e002c029800f01024ef4001801313ee057423883ff01b2269490780510896129401880350072505435f86c10ece4c2401e82ef26fa49847718eb300523b8201ec0f5001a002c252800f089613cc9de8051241e014c04080030026036423883ff02ba011c4fb89a5006200d45a2800110120bb401e8f3b011a012405e403d85163de201ac0f5001a13cc02382e310fa000c00584a506ee) (ReplayFast.packedGroup 0 0x1ea000400480150016016a000c00b001200540008d190026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39631 : (runProg 6 (evenMask 217) (s39631,get4 s39631 0) p39631).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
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
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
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
  have Z5999 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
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
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h43 h46 h51 h64 h79 h94 h96 h100 h107 h114 h115
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s39631 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3833,Z7210,(R u1 Z4 1)⟩,⟨(R u1 Z830 1),(R (R Z4843 u100 100) u114 114),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1925,(R (R (R Z5426 u51 51) u93 93) u115 115),Z1925,Z1925⟩,⟨Z2866,Z6773,Z2866,Z2866⟩⟩,⟨⟨Z184,(R (R Z4100 u78 78) u114 114),Z7349,Z184⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R Z4936 u78 78) u86 86),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z5570 u93 93),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6885,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4404 u51 51) u93 93) u115 115),Z7541,(R u71 Z366 71)⟩,⟨Z1352,(R (R (R (R Z5068 u20 20) u51 51) u86 86) u115 115),Z1352,Z1352⟩,⟨(R Z2294 u100 100),(R Z5741 u114 114),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3458,Z6990,Z3458,Z3458⟩⟩,⟨⟨(R u28 Z565 28),(R (R Z4698 u51 51) u115 115),Z7719,(R u28 Z565 28)⟩,⟨Z1734,(R Z5221 u86 86),Z1734,Z1734⟩,⟨Z2564,(R (R Z5865 u51 51) u115 115),Z2564,Z2564⟩,⟨Z3665,Z7100,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3876,Z7244,(R u65 Z23 65)⟩,⟨(R (R Z911 u86 86) u90 90),Z4866,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u7 Z1981 7),Z5466,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2902 u64 64),Z6800,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z261,(R (R Z4168 u20 20) u114 114),Z7389,Z261⟩,⟨(R u7 Z1139 7),(R (R Z4977 u78 78) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2166,(R Z5661 u100 100),Z2166,Z2166⟩,⟨(R (R Z3258 u125 125) u128 128),Z6902,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4492 u100 100) u114 114),Z7572,(R u65 Z422 65)⟩,⟨(R u28 (R u26 Z1397 26) 28),(R (R (R (R Z5110 u20 20) u51 51) u93 93) u115 115),(R u28 (R u26 Z1397 26) 28),(R u28 (R u26 Z1397 26) 28)⟩,⟨Z2401,(R (R (R Z5774 u51 51) u114 114) u115 115),Z2401,Z2401⟩,⟨Z3521,Z7039,Z3521,Z3521⟩⟩,⟨⟨(R Z598 u92 92),(R (R (R Z4746 u51 51) u78 78) u115 115),Z7789,(R Z598 u92 92)⟩,⟨(R (R Z1814 u100 100) u115 115),(R (R Z5254 u86 86) u100 100),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R (R Z2690 u20 20) u51 51),Z6471,(R (R Z2690 u20 20) u51 51),(R (R Z2690 u20 20) u51 51)⟩,⟨Z3712,Z7139,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3984 u86 86),Z7287,(R u1 Z40 1)⟩,⟨(R Z966 u115 115),(R (R Z4894 u51 51) u115 115),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R u71 Z2019 71),(R Z5498 u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2944 57),Z6831,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4228 u86 86),Z7455,(R u7 Z305 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5016 u51 51) u78 78) u115 115),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u43 Z2213 43),(R Z5686 u100 100),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3352,Z6926,Z3352,Z3352⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4541,Z7615,(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1576 u32 32),(R Z5145 u20 20),(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨Z2441,(R (R (R Z5823 u51 51) u114 114) u115 115),Z2441,Z2441⟩,⟨Z3570,Z7057,Z3570,Z3570⟩⟩,⟨⟨Z663,(R Z4767 u20 20),Z7824,Z663⟩,⟨Z1831,(R Z5273 u86 86),Z1831,Z1831⟩,⟨Z2757,Z6733,Z2757,Z2757⟩,⟨Z3754,Z7159,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4044,Z7313,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1019,(R (R (R (R Z4916 u20 20) u51 51) u78 78) u115 115),Z1019,Z1019⟩,⟨Z2055,(R Z5532 u93 93),Z2055,Z2055⟩,⟨(R u57 (R u43 Z3030 43) 57),Z6864,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4346 u114 114),Z7498,(R (R u71 Z333 71) u79 79)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5046 u78 78) u114 114),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2257,(R Z5703 u100 100),Z2257,Z2257⟩,⟨Z3413,Z6952,Z3413,Z3413⟩⟩,⟨⟨Z546,Z4646,Z7668,Z546⟩,⟨(R u1 Z1666 1),(R (R (R Z5184 u20 20) u51 51) u115 115),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2487,(R (R Z5846 u51 51) u115 115),Z2487,Z2487⟩,⟨Z3610,Z7075,Z3610,Z3610⟩⟩,⟨⟨Z769,Z4802,Z769,Z769⟩,⟨Z1894,(R (R Z5301 u86 86) u114 114),Z1894,Z1894⟩,⟨(R u62 Z2789 62),Z6750,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3799,Z7182,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3854,Z7221,(R u1 Z9 1)⟩,⟨(R u65 Z847 65),(R Z4848 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1945 u46 46),(R Z5443 u100 100),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2875,Z6777,Z2875,Z2875⟩⟩,⟨⟨(R Z191 u100 100),(R Z4116 u78 78),Z7367,(R Z191 u100 100)⟩,⟨Z1080,(R Z4956 u78 78),Z1080,Z1080⟩,⟨(R u121 Z2126 121),(R (R Z5574 u93 93) u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 Z3181 62),Z6889,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4416 u93 93),Z7547,(R u71 Z370 71)⟩,⟨Z1378,(R (R Z5072 u20 20) u86 86),Z1378,Z1378⟩,⟨(R Z2316 u46 46),(R (R Z5746 u51 51) u115 115),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3472,Z7012,Z3472,Z3472⟩⟩,⟨⟨Z576,(R (R Z4708 u51 51) u115 115),Z7724,Z576⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z5228 u86 86) u93 93),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R Z2581 u58 58),Z5869,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3672,Z7106,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3880,Z7262,(R u65 Z28 65)⟩,⟨(R (R (R Z915 u86 86) u90 90) u114 114),(R (R Z4878 u51 51) u115 115),(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨(R u7 Z1990 7),Z5471,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2914,Z6804,Z2914,Z2914⟩⟩,⟨⟨Z267,(R Z4177 u20 20),Z7396,Z267⟩,⟨(R u7 Z1146 7),(R (R Z4995 u78 78) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R Z5666 u100 100) u114 114),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R Z3263 u125 125),Z6909,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4504 u100 100),Z7582,(R u65 Z430 65)⟩,⟨Z1461,(R (R Z5127 u20 20) u100 100),Z1461,Z1461⟩,⟨Z2405,(R Z5778 u114 114),Z2405,Z2405⟩,⟨Z3534,Z7044,Z3534,Z3534⟩⟩,⟨⟨Z615,(R (R Z4751 u20 20) u86 86),Z7799,Z615⟩,⟨Z1819,(R Z5258 u86 86),Z1819,Z1819⟩,⟨(R (R (R Z2713 u100 100) u114 114) u115 115),Z6695,(R (R (R Z2713 u100 100) u114 114) u115 115),(R (R (R Z2713 u100 100) u114 114) u115 115)⟩,⟨Z3718,Z7144,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4002 u100 100),Z7295,(R u1 Z45 1)⟩,⟨Z997,Z4899,Z997,Z997⟩,⟨Z2024,(R (R Z5502 u51 51) u115 115),Z2024,Z2024⟩,⟨(R (R u57 Z2948 57) u58 58),Z6836,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4236 u51 51) u86 86) u115 115),Z7466,(R u7 Z315 7)⟩,⟨(R (R Z1204 u20 20) u32 32),(R (R (R Z5031 u51 51) u78 78) u115 115),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨(R u43 Z2245 43),(R Z5691 u100 100),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3359,Z6930,Z3359,Z3359⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4566 u114 114),Z7624,(R (R Z491 u78 78) u90 90)⟩,⟨(R u96 Z1584 96),(R (R (R Z5152 u20 20) u51 51) u115 115),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R Z2452 u79 79) u107 107),(R (R Z5830 u51 51) u115 115),(R (R Z2452 u79 79) u107 107),(R (R Z2452 u79 79) u107 107)⟩,⟨Z3583,Z7062,Z3583,Z3583⟩⟩,⟨⟨(R u7 Z707 7),(R Z4773 u86 86),Z7830,(R u7 Z707 7)⟩,⟨Z1835,(R Z5285 u86 86),Z1835,Z1835⟩,⟨(R (R Z2766 u118 118) u125 125),Z6737,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3760,Z7167,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4053 u78 78) u86 86),Z7320,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,(R (R Z4920 u20 20) u78 78),Z1023,Z1023⟩,⟨Z2070,(R Z5544 u93 93),Z2070,Z2070⟩,⟨(R u121 Z3048 121),Z6869,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4352 u51 51) u115 115),Z7506,(R u7 Z337 7)⟩,⟨(R u121 Z1277 121),(R (R (R Z5050 u51 51) u78 78) u115 115),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2261,(R Z5707 u100 100),Z2261,Z2261⟩,⟨Z3425,Z6957,Z3425,Z3425⟩⟩,⟨⟨Z551,(R (R Z4656 u51 51) u115 115),Z7675,Z551⟩,⟨(R u65 Z1694 65),(R Z5190 u20 20),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2503 u110 110) u128 128),Z5852,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3632,Z7079,Z3632,Z3632⟩⟩,⟨⟨Z780,(R (R Z4808 u51 51) u115 115),Z780,Z780⟩,⟨Z1899,(R (R (R Z5305 u51 51) u86 86) u115 115),Z1899,Z1899⟩,⟨Z2827,Z6757,Z2827,Z2827⟩,⟨Z3805,Z7188,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3861,Z7225,(R u1 Z15 1)⟩,⟨(R u65 Z854 65),(R (R Z4854 u51 51) u115 115),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1954,(R (R Z5448 u100 100) u114 114),Z1954,Z1954⟩,⟨Z2881,Z6787,Z2881,Z2881⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4130 u20 20),Z7374,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,(R Z4962 u78 78),Z1088,Z1088⟩,⟨Z2145,(R Z5583 u93 93),Z2145,Z2145⟩,⟨(R Z3232 u64 64),Z6894,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4474 u100 100),Z7552,(R u1 Z392 1)⟩,⟨Z1385,(R Z5095 u20 20),Z1385,Z1385⟩,⟨Z2334,(R (R Z5763 u51 51) u115 115),Z2334,Z2334⟩,⟨Z3498,Z7022,Z3498,Z3498⟩⟩,⟨⟨Z583,(R (R Z4733 u20 20) u78 78),Z7732,Z583⟩,⟨(R (R Z1764 u100 100) u114 114),(R (R Z5233 u86 86) u93 93),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R Z2586 u58 58),Z6007,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3689,Z7112,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3885,Z7267,(R u65 Z32 65)⟩,⟨(R (R Z940 u20 20) u51 51),Z4885,(R (R Z940 u20 20) u51 51),(R (R Z940 u20 20) u51 51)⟩,⟨(R u7 Z1996 7),(R Z5488 u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2927 u118 118),Z6811,(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨Z271,(R Z4183 u20 20),Z7404,Z271⟩,⟨(R u71 Z1161 71),(R (R Z4999 u78 78) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u43 Z2194 43),(R Z5670 u100 100),(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3321,Z6916,Z3321,Z3321⟩⟩,⟨⟨(R u26 Z446 26),Z4516,Z7602,(R u26 Z446 26)⟩,⟨(R Z1471 u30 30),(R (R (R Z5132 u20 20) u100 100) u114 114),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2409,(R (R Z5782 u51 51) u115 115),Z2409,Z2409⟩,⟨Z3548,Z7048,Z3548,Z3548⟩⟩,⟨⟨Z625,(R Z4757 u20 20),Z7804,Z625⟩,⟨Z1823,(R (R (R Z5263 u51 51) u86 86) u115 115),Z1823,Z1823⟩,⟨(R (R Z2717 u100 100) u115 115),Z6717,(R (R Z2717 u100 100) u115 115),(R (R Z2717 u100 100) u115 115)⟩,⟨Z3729,Z7148,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4012,Z7301,(R u65 Z65 65)⟩,⟨Z1003,(R (R (R Z4904 u20 20) u78 78) u86 86),Z1003,Z1003⟩,⟨Z2038,(R (R Z5524 u93 93) u100 100),Z2038,Z2038⟩,⟨(R u121 Z2961 121),Z6851,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4252 u86 86),Z7474,(R u71 Z319 71)⟩,⟨(R u96 Z1213 96),(R (R Z5036 u78 78) u114 114),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u43 Z2249 43),(R (R Z5695 u100 100) u114 114),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3376,Z6934,Z3376,Z3376⟩⟩,⟨⟨(R u43 Z503 43),Z4588,Z7632,(R u43 Z503 43)⟩,⟨(R (R Z1605 u79 79) u93 93),(R (R Z5172 u20 20) u114 114),(R (R Z1605 u79 79) u93 93),(R (R Z1605 u79 79) u93 93)⟩,⟨Z2461,Z5837,Z2461,Z2461⟩,⟨Z3591,Z7066,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4778 u86 86) u114 114),Z7843,(R u7 Z716 7)⟩,⟨Z1839,(R (R Z5292 u86 86) u114 114),Z1839,Z1839⟩,⟨(R Z2771 u125 125),Z6742,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3775,Z7173,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4064 u78 78),Z7329,(R Z162 u20 20)⟩,⟨Z1032,(R (R Z4926 u78 78) u86 86),Z1032,Z1032⟩,⟨(R Z2077 u100 100),(R Z5549 u93 93),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u28 Z3091 28),Z6874,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u7 Z342 7),Z4364,Z7514,(R u7 Z342 7)⟩,⟨(R (R (R u26 Z1313 26) u30 30) u58 58),(R (R Z5058 u20 20) u86 86),(R (R (R u26 Z1313 26) u30 30) u58 58),(R (R (R u26 Z1313 26) u30 30) u58 58)⟩,⟨Z2281,Z5715,Z2281,Z2281⟩,⟨Z3443,Z6967,Z3443,Z3443⟩⟩,⟨⟨Z555,(R (R (R Z4674 u51 51) u114 114) u115 115),Z7699,Z555⟩,⟨(R u65 Z1701 65),(R Z5211 u86 86),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2507,(R (R (R Z5856 u51 51) u114 114) u115 115),Z2507,Z2507⟩,⟨Z3647,Z7084,Z3647,Z3647⟩⟩,⟨⟨(R u96 Z801 96),(R Z4818 u93 93),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1905,(R Z5309 u86 86),Z1905,Z1905⟩,⟨(R Z2850 u51 51),Z6761,(R Z2850 u51 51),(R Z2850 u51 51)⟩,⟨Z3823,Z7196,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,Z7232,(R u65 Z19 65)⟩,⟨(R u26 Z873 26),Z4861,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5453 u100 100),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2890,Z6794,Z2890,Z2890⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4152 u20 20),Z7380,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1129,(R (R (R Z4967 u78 78) u93 93) u100 100),Z1129,Z1129⟩,⟨(R Z2160 u58 58),(R Z5656 u100 100),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3254,Z6898,Z3254,Z3254⟩⟩,⟨⟨(R u1 Z405 1),(R Z4486 u100 100),Z7562,(R u1 Z405 1)⟩,⟨(R Z1389 u92 92),(R Z5099 u20 20),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z5769 u51 51) u115 115),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3505,Z7031,Z3505,Z3505⟩⟩,⟨⟨(R Z593 u92 92),(R (R Z4739 u78 78) u100 100),Z7776,(R Z593 u92 92)⟩,⟨(R u43 Z1770 43),(R (R Z5250 u86 86) u100 100),(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨Z2680,Z6155,Z2680,Z2680⟩,⟨Z3696,Z7124,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3976 u78 78),Z7275,(R u1 Z36 1)⟩,⟨Z944,(R (R (R Z4889 u51 51) u114 114) u115 115),Z944,Z944⟩,⟨(R u71 Z2012 71),Z5492,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2939 57),Z6818,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z4208 u86 86) u100 100),Z7420,(R (R Z297 u78 78) u86 86)⟩,⟨(R u71 Z1169 71),(R (R Z5006 u78 78) u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u43 Z2207 43),(R (R (R Z5682 u51 51) u100 100) u115 115),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3328,Z6921,Z3328,Z3328⟩⟩,⟨⟨(R u26 Z459 26),(R Z4532 u114 114),Z7607,(R u26 Z459 26)⟩,⟨Z1566,(R (R Z5137 u20 20) u100 100),Z1566,Z1566⟩,⟨Z2425,(R Z5817 u114 114),Z2425,Z2425⟩,⟨Z3564,Z7052,Z3564,Z3564⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R (R (R Z4763 u20 20) u51 51) u115 115),Z7813,(R (R Z651 u79 79) u93 93)⟩,⟨Z1827,(R Z5267 u86 86),Z1827,Z1827⟩,⟨Z2738,Z6725,Z2738,Z2738⟩,⟨Z3737,Z7154,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4030 u51 51) u115 115),Z7305,(R u65 Z69 65)⟩,⟨Z1012,(R (R Z4910 u20 20) u78 78),Z1012,Z1012⟩,⟨Z2047,(R (R Z5528 u93 93) u100 100),Z2047,Z2047⟩,⟨Z3018,Z6858,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z326 71),Z4332,Z7483,(R u71 Z326 71)⟩,⟨(R u96 Z1226 96),(R (R (R (R Z5042 u51 51) u78 78) u114 114) u115 115),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2253,(R (R (R Z5699 u51 51) u100 100) u115 115),Z2253,Z2253⟩,⟨Z3385,Z6940,Z3385,Z3385⟩⟩,⟨⟨(R (R Z541 u79 79) u107 107),Z4640,Z7654,(R (R Z541 u79 79) u107 107)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R (R Z5180 u20 20) u114 114),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5841 u114 114),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3596,Z7070,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z723 7),(R Z4782 u86 86),Z7849,(R u7 Z723 7)⟩,⟨Z1873,(R Z5297 u86 86),Z1873,Z1873⟩,⟨(R u62 Z2781 62),Z6746,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3782,Z7177,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4082 u78 78),Z7339,(R Z166 u20 20)⟩,⟨Z1047,(R (R (R (R Z4932 u51 51) u78 78) u86 86) u115 115),Z1047,Z1047⟩,⟨(R Z2082 u100 100),(R Z5564 u93 93),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z6879,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4392 u93 93),Z7518,(R u71 Z362 71)⟩,⟨(R u28 Z1346 28),(R (R Z5063 u20 20) u86 86),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R Z2290 u100 100) u107 107),Z5737,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3451,Z6980,Z3451,Z3451⟩⟩,⟨⟨(R u28 Z560 28),(R Z4684 u114 114),Z7708,(R u28 Z560 28)⟩,⟨Z1723,(R (R Z5216 u86 86) u114 114),Z1723,Z1723⟩,⟨(R u121 Z2550 121),(R Z5861 u114 114),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3656,Z7089,Z3656,Z3656⟩⟩,⟨⟨Z811,(R Z4824 u93 93),Z811,Z811⟩,⟨Z1921,(R (R Z5419 u93 93) u100 100),Z1921,Z1921⟩,⟨Z2855,Z6767,Z2855,Z2855⟩,⟨Z3827,Z7203,Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3835,Z7212,(R u1 Z5 1)⟩,⟨(R u65 Z840 65),(R (R (R Z4844 u51 51) u100 100) u115 115),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1928,(R Z5427 u93 93),Z1928,Z1928⟩,⟨(R Z2872 u115 115),Z6774,(R Z2872 u115 115),(R Z2872 u115 115)⟩⟩,⟨⟨Z188,(R Z4108 u78 78),Z7363,Z188⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R Z4952 u78 78) u93 93),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u121 Z2115 121),(R Z5571 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6886,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4408 u93 93),Z7542,(R u71 Z367 71)⟩,⟨Z1358,(R (R Z5069 u20 20) u86 86),Z1358,Z1358⟩,⟨Z2295,(R Z5742 u114 114),Z2295,Z2295⟩,⟨Z3469,Z7003,Z3469,Z3469⟩⟩,⟨⟨(R u28 Z566 28),(R (R Z4702 u51 51) u115 115),Z7720,(R u28 Z566 28)⟩,⟨Z1735,(R (R (R Z5223 u86 86) u93 93) u100 100),Z1735,Z1735⟩,⟨Z2567,(R (R Z5866 u51 51) u115 115),Z2567,Z2567⟩,⟨Z3666,Z7101,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3877,Z7245,(R u65 Z25 65)⟩,⟨(R (R (R Z912 u86 86) u90 90) u114 114),Z4867,(R (R (R Z912 u86 86) u90 90) u114 114),(R (R (R Z912 u86 86) u90 90) u114 114)⟩,⟨(R u7 Z1984 7),(R Z5467 u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2904 u64 64),Z6801,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z263,(R (R (R Z4170 u20 20) u51 51) u115 115),Z7390,Z263⟩,⟨(R u7 Z1141 7),(R (R Z4991 u78 78) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2171,(R Z5662 u100 100),Z2171,Z2171⟩,⟨(R (R Z3259 u125 125) u128 128),Z6903,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4494 u51 51) u100 100) u115 115),Z7575,(R u65 Z424 65)⟩,⟨(R u28 (R u26 Z1398 26) 28),(R (R Z5111 u20 20) u93 93),(R u28 (R u26 Z1398 26) 28),(R u28 (R u26 Z1398 26) 28)⟩,⟨(R u43 Z2402 43),(R Z5775 u114 114),(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3522,Z7040,Z3522,Z3522⟩⟩,⟨⟨Z599,(R Z4748 u78 78),Z7791,Z599⟩,⟨(R (R (R Z1815 u100 100) u107 107) u115 115),(R (R Z5255 u86 86) u100 100),(R (R (R Z1815 u100 100) u107 107) u115 115),(R (R (R Z1815 u100 100) u107 107) u115 115)⟩,⟨(R (R Z2691 u20 20) u51 51),Z6603,(R (R Z2691 u20 20) u51 51),(R (R Z2691 u20 20) u51 51)⟩,⟨Z3713,Z7141,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3990,Z7291,(R u1 Z41 1)⟩,⟨(R Z967 u115 115),(R (R Z4895 u51 51) u115 115),(R Z967 u115 115),(R Z967 u115 115)⟩,⟨(R u71 Z2021 71),(R (R Z5499 u51 51) u115 115),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2945 57),Z6832,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4232 u86 86) u114 114),Z7458,(R u7 Z306 7)⟩,⟨Z1182,(R Z5018 u78 78),Z1182,Z1182⟩,⟨Z2242,(R (R Z5687 u100 100) u114 114),Z2242,Z2242⟩,⟨Z3353,Z6927,Z3353,Z3353⟩⟩,⟨⟨(R Z488 u78 78),Z4544,Z7618,(R Z488 u78 78)⟩,⟨(R Z1577 u32 32),(R Z5146 u20 20),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R (R Z2449 u79 79) u107 107),(R Z5825 u114 114),(R (R Z2449 u79 79) u107 107),(R (R Z2449 u79 79) u107 107)⟩,⟨Z3572,Z7059,Z3572,Z3572⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4769 u86 86),Z7825,(R (R Z675 u30 30) u46 46)⟩,⟨Z1832,(R Z5274 u86 86),Z1832,Z1832⟩,⟨Z2758,Z6734,Z2758,Z2758⟩,⟨Z3756,Z7161,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4046,Z7314,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1020 u92 92),(R (R Z4917 u20 20) u78 78),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2058,(R (R Z5536 u93 93) u114 114),Z2058,Z2058⟩,⟨(R u57 Z3031 57),Z6865,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z334,(R Z4348 u114 114),Z7499,Z334⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R (R Z5047 u51 51) u78 78) u115 115),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2258,(R Z5704 u100 100),Z2258,Z2258⟩,⟨Z3415,Z6953,Z3415,Z3415⟩⟩,⟨⟨Z547,Z4648,Z7672,Z547⟩,⟨(R u1 Z1672 1),(R (R (R Z5185 u20 20) u51 51) u115 115),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2489,Z5848,Z2489,Z2489⟩,⟨Z3611,Z7076,Z3611,Z3611⟩⟩,⟨⟨Z771,Z4803,Z771,Z771⟩,⟨Z1895,(R (R Z5302 u86 86) u114 114),Z1895,Z1895⟩,⟨(R u62 Z2790 62),Z6752,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3800,Z7183,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3858,Z7222,(R u1 Z12 1)⟩,⟨(R u65 Z849 65),Z4849,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1949 u46 46),(R Z5444 u100 100),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2876 u115 115),Z6779,(R Z2876 u115 115),(R Z2876 u115 115)⟩⟩,⟨⟨(R Z192 u100 100),(R Z4118 u78 78),Z7368,(R Z192 u100 100)⟩,⟨Z1082,(R Z4958 u78 78),Z1082,Z1082⟩,⟨(R u121 Z2128 121),(R (R Z5576 u93 93) u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z6890,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨Z386,(R Z4418 u93 93),Z7548,Z386⟩,⟨Z1379,(R (R Z5088 u20 20) u93 93),Z1379,Z1379⟩,⟨(R Z2318 u46 46),Z5750,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3473,Z7014,Z3473,Z3473⟩⟩,⟨⟨Z577,Z4712,Z7727,Z577⟩,⟨(R Z1760 u100 100),(R (R (R Z5229 u86 86) u93 93) u114 114),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2582 u58 58),Z5871,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3674,Z7107,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3881,Z7263,(R u65 Z29 65)⟩,⟨(R (R (R Z916 u86 86) u90 90) u114 114),Z4882,(R (R (R Z916 u86 86) u90 90) u114 114),(R (R (R Z916 u86 86) u90 90) u114 114)⟩,⟨(R u7 Z1992 7),Z5472,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2923,Z6807,Z2923,Z2923⟩⟩,⟨⟨Z268,(R Z4179 u20 20),Z7398,Z268⟩,⟨(R u7 Z1148 7),(R (R (R Z4996 u78 78) u100 100) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R (R Z5667 u51 51) u100 100) u115 115),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3317,Z6911,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z431 65),(R Z4506 u100 100),Z7585,(R u65 Z431 65)⟩,⟨Z1464,(R (R Z5128 u20 20) u100 100),Z1464,Z1464⟩,⟨(R u43 Z2406 43),(R (R Z5779 u51 51) u115 115),(R u43 Z2406 43),(R u43 Z2406 43)⟩,⟨Z3545,Z7045,Z3545,Z3545⟩⟩,⟨⟨Z620,(R Z4753 u20 20),Z7800,Z620⟩,⟨Z1820,(R Z5260 u86 86),Z1820,Z1820⟩,⟨(R (R Z2714 u114 114) u115 115),Z6713,(R (R Z2714 u114 114) u115 115),(R (R Z2714 u114 114) u115 115)⟩,⟨Z3719,Z7145,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4004 u100 100),Z7298,(R u65 Z62 65)⟩,⟨Z999,Z4901,Z999,Z999⟩,⟨Z2030,Z5503,Z2030,Z2030⟩,⟨(R u121 Z2955 121),Z6848,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4240 u86 86),Z7468,(R u7 Z316 7)⟩,⟨(R Z1205 u20 20),(R Z5032 u78 78),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u43 Z2246 43),(R Z5692 u100 100),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3372,Z6931,Z3372,Z3372⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4568 u114 114),Z7625,(R (R Z492 u78 78) u90 90)⟩,⟨(R u96 Z1586 96),(R Z5156 u20 20),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R (R Z2453 u79 79) u107 107),(R (R Z5831 u51 51) u115 115),(R (R Z2453 u79 79) u107 107),(R (R Z2453 u79 79) u107 107)⟩,⟨Z3585,Z7063,Z3585,Z3585⟩⟩,⟨⟨(R u7 Z710 7),(R Z4774 u86 86),Z7832,(R u7 Z710 7)⟩,⟨Z1836,(R (R (R Z5287 u51 51) u86 86) u115 115),Z1836,Z1836⟩,⟨(R (R Z2767 u118 118) u125 125),Z6739,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3761,Z7168,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4055 u78 78) u86 86),Z7325,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1024,(R (R Z4922 u78 78) u86 86),Z1024,Z1024⟩,⟨Z2071,(R (R Z5545 u93 93) u114 114),Z2071,Z2071⟩,⟨(R u121 Z3057 121),Z6870,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4356,Z7507,(R u7 Z339 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5052 u78 78),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2262,(R Z5711 u114 114),Z2262,Z2262⟩,⟨Z3427,Z6963,Z3427,Z3427⟩⟩,⟨⟨(R u28 Z552 28),Z4660,Z7679,(R u28 Z552 28)⟩,⟨(R u65 Z1695 65),(R Z5192 u20 20),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2504 u110 110) u128 128),(R (R (R Z5853 u51 51) u114 114) u115 115),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3635,Z7081,Z3635,Z3635⟩⟩,⟨⟨(R Z782 u32 32),Z4809,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1900,(R (R (R Z5306 u51 51) u86 86) u115 115),Z1900,Z1900⟩,⟨Z2833,Z6758,Z2833,Z2833⟩,⟨Z3806,Z7190,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3862,Z7226,(R u1 Z16 1)⟩,⟨(R u65 Z856 65),Z4856,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1963,(R (R (R Z5449 u51 51) u100 100) u115 115),Z1963,Z1963⟩,⟨Z2884,Z6788,Z2884,Z2884⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4136 u20 20) u93 93),Z7375,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1092,(R Z4963 u78 78),Z1092,Z1092⟩,⟨Z2151,(R Z5584 u93 93),Z2151,Z2151⟩,⟨(R Z3233 u64 64),Z6895,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4476 u100 100),Z7557,(R u1 Z398 1)⟩,⟨Z1386,(R (R Z5096 u20 20) u114 114),Z1386,Z1386⟩,⟨Z2336,Z5764,Z2336,Z2336⟩,⟨Z3500,Z7023,Z3500,Z3500⟩⟩,⟨⟨Z585,(R (R Z4734 u78 78) u86 86),Z7769,Z585⟩,⟨Z1765,(R (R Z5234 u86 86) u93 93),Z1765,Z1765⟩,⟨Z2666,Z6031,Z2666,Z2666⟩,⟨Z3690,Z7114,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3927 u100 100),Z7269,(R u65 Z33 65)⟩,⟨(R (R Z941 u20 20) u51 51),Z4886,(R (R Z941 u20 20) u51 51),(R (R Z941 u20 20) u51 51)⟩,⟨(R u7 Z1997 7),(R (R Z5489 u51 51) u115 115),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2928 u118 118) u128 128),Z6812,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z286,(R Z4184 u20 20),Z7405,Z286⟩,⟨(R u71 Z1163 71),(R (R Z5000 u78 78) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u43 Z2196 43),(R Z5671 u100 100),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3322,Z6918,Z3322,Z3322⟩⟩,⟨⟨(R u26 Z452 26),Z4524,Z7603,(R u26 Z452 26)⟩,⟨(R Z1472 u30 30),(R (R (R (R Z5133 u20 20) u51 51) u100 100) u115 115),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2411,Z5784,Z2411,Z2411⟩,⟨Z3550,Z7049,Z3550,Z3550⟩⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),(R Z4758 u20 20),Z7808,(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨Z1824,(R Z5264 u86 86),Z1824,Z1824⟩,⟨(R (R Z2718 u100 100) u114 114),Z6719,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,⟨Z3730,Z7149,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4018,Z7302,(R u65 Z66 65)⟩,⟨Z1006,(R (R Z4906 u20 20) u78 78),Z1006,Z1006⟩,⟨Z2041,(R (R Z5525 u93 93) u100 100),Z2041,Z2041⟩,⟨(R u121 Z2962 121),Z6853,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4322 u100 100),Z7475,(R u71 Z321 71)⟩,⟨Z1215,(R (R (R Z5037 u51 51) u78 78) u115 115),Z1215,Z1215⟩,⟨(R u43 Z2250 43),(R (R Z5696 u100 100) u114 114),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3378,Z6937,Z3378,Z3378⟩⟩,⟨⟨Z514,Z4624,Z7637,Z514⟩,⟨(R u96 (R u94 Z1634 94) 96),(R (R (R Z5173 u20 20) u51 51) u115 115),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2463,(R (R (R Z5838 u51 51) u114 114) u115 115),Z2463,Z2463⟩,⟨Z3593,Z7067,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4779 u51 51) u86 86) u115 115),Z7844,(R u7 Z719 7)⟩,⟨Z1840,(R (R (R Z5293 u51 51) u86 86) u115 115),Z1840,Z1840⟩,⟨(R u62 Z2774 62),Z6743,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3776,Z7174,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4074 u78 78) u100 100),Z7334,Z163⟩,⟨Z1038,(R (R Z4927 u78 78) u86 86),Z1038,Z1038⟩,⟨(R Z2078 u100 100),(R Z5550 u93 93),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6875,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z4366,Z7515,(R u7 Z343 7)⟩,⟨Z1341,(R (R (R Z5059 u20 20) u86 86) u93 93),Z1341,Z1341⟩,⟨Z2284,Z5716,Z2284,Z2284⟩,⟨Z3445,Z6968,Z3445,Z3445⟩⟩,⟨⟨(R u28 Z556 28),(R (R (R Z4675 u51 51) u114 114) u115 115),Z7705,(R u28 Z556 28)⟩,⟨(R u65 Z1703 65),(R Z5212 u86 86),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2512 57),(R Z5857 u114 114),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3649,Z7086,Z3649,Z3649⟩⟩,⟨⟨(R u96 Z803 96),(R Z4819 u93 93),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1911,(R Z5310 u86 86),Z1911,Z1911⟩,⟨(R Z2851 u51 51),Z6764,(R Z2851 u51 51),(R Z2851 u51 51)⟩,⟨Z3824,Z7197,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3873,Z7235,(R u65 Z20 65)⟩,⟨(R u26 Z882 26),(R Z4862 u114 114),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5454,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2897,Z6795,Z2897,Z2897⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4160 u20 20),Z7383,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z4969 u78 78) u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5657 u100 100) u114 114),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3255,Z6899,Z3255,Z3255⟩⟩,⟨⟨(R u65 Z415 65),(R Z4487 u100 100),Z7564,(R u65 Z415 65)⟩,⟨(R Z1390 u92 92),(R Z5100 u20 20),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5771,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3506,Z7034,Z3506,Z3506⟩⟩,⟨⟨(R Z595 u92 92),(R Z4741 u78 78),Z7777,(R Z595 u92 92)⟩,⟨(R u43 Z1776 43),(R (R Z5251 u86 86) u100 100),(R u43 Z1776 43),(R u43 Z1776 43)⟩,⟨Z2683,Z6271,Z2683,Z2683⟩,⟨Z3707,Z7125,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3978 u20 20),Z7278,(R u1 Z37 1)⟩,⟨Z945,(R Z4891 u114 114),Z945,Z945⟩,⟨(R u71 Z2013 71),(R (R (R Z5494 u51 51) u114 114) u115 115),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2940 57),Z6823,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4212 u86 86),Z7428,(R (R Z298 u78 78) u86 86)⟩,⟨(R u71 Z1171 71),(R (R (R Z5007 u51 51) u78 78) u115 115),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u43 Z2209 43),(R Z5683 u100 100),(R u43 Z2209 43),(R u43 Z2209 43)⟩,⟨Z3335,Z6923,Z3335,Z3335⟩⟩,⟨⟨Z462,(R (R Z4534 u51 51) u115 115),Z7609,Z462⟩,⟨Z1568,(R Z5138 u20 20),Z1568,Z1568⟩,⟨Z2429,(R (R Z5818 u51 51) u115 115),Z2429,Z2429⟩,⟨Z3566,Z7054,Z3566,Z3566⟩⟩,⟨⟨Z653,(R Z4764 u20 20),Z7818,Z653⟩,⟨Z1828,(R Z5270 u86 86),Z1828,Z1828⟩,⟨Z2740,Z6726,Z2740,Z2740⟩,⟨Z3738,Z7155,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4032 u51 51) u115 115),Z7308,(R u65 Z70 65)⟩,⟨Z1015,(R (R Z4911 u20 20) u78 78),Z1015,Z1015⟩,⟨Z2052,(R (R Z5529 u93 93) u100 100),Z2052,Z2052⟩,⟨(R u57 Z3019 57),Z6859,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4338,Z7489,(R u71 Z328 71)⟩,⟨Z1227,(R (R Z5043 u78 78) u114 114),Z1227,Z1227⟩,⟨Z2254,(R (R (R Z5700 u51 51) u100 100) u115 115),Z2254,Z2254⟩,⟨Z3386,Z6941,Z3386,Z3386⟩⟩,⟨⟨(R Z543 u107 107),Z4642,Z7661,(R Z543 u107 107)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R Z5181 u20 20) u114 114),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨(R Z2479 u64 64),(R Z5842 u114 114),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3606,Z7071,Z3606,Z3606⟩⟩,⟨⟨(R u7 Z725 7),(R Z4783 u86 86),Z7852,(R u7 Z725 7)⟩,⟨Z1876,(R (R (R (R Z5298 u51 51) u86 86) u114 114) u115 115),Z1876,Z1876⟩,⟨(R u62 Z2783 62),Z6747,(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3783,Z7179,Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z178,(R Z4084 u78 78),Z7340,Z178⟩,⟨Z1049,(R (R Z4933 u78 78) u86 86),Z1049,Z1049⟩,⟨Z2083,(R Z5565 u93 93),Z2083,Z2083⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z6881,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4396 u93 93),Z7520,(R u71 Z363 71)⟩,⟨(R u28 Z1347 28),(R (R Z5065 u20 20) u86 86),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R Z2291 u107 107),(R (R (R Z5738 u51 51) u114 114) u115 115),(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3452,Z6986,Z3452,Z3452⟩⟩,⟨⟨(R u28 Z562 28),(R Z4688 u114 114),Z7712,(R u28 Z562 28)⟩,⟨Z1724,(R (R (R Z5217 u51 51) u86 86) u115 115),Z1724,Z1724⟩,⟨(R u121 Z2551 121),(R Z5862 u114 114),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3658,Z7090,Z3658,Z3658⟩⟩,⟨⟨(R u1 Z814 1),(R Z4838 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1922,(R Z5421 u93 93),Z1922,Z1922⟩,⟨Z2859,Z6768,Z2859,Z2859⟩,⟨Z3828,Z7204,Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3837,Z7214,(R u1 Z6 1)⟩,⟨(R u65 Z843 65),(R Z4846 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1931,(R Z5428 u93 93),Z1931,Z1931⟩,⟨(R Z2873 u115 115),Z6775,(R Z2873 u115 115),(R Z2873 u115 115)⟩⟩,⟨⟨(R Z189 u100 100),(R Z4112 u78 78),Z7364,(R Z189 u100 100)⟩,⟨Z1077,(R (R Z4954 u78 78) u100 100),Z1077,Z1077⟩,⟨(R u121 Z2117 121),(R (R (R (R Z5572 u51 51) u93 93) u114 114) u115 115),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6887,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4412 u93 93),Z7543,(R u71 Z368 71)⟩,⟨Z1359,(R (R Z5070 u20 20) u86 86),Z1359,Z1359⟩,⟨Z2310,(R (R Z5744 u51 51) u115 115),Z2310,Z2310⟩,⟨Z3470,Z7010,Z3470,Z3470⟩⟩,⟨⟨Z573,(R (R Z4704 u51 51) u115 115),Z7721,Z573⟩,⟨Z1743,(R (R Z5225 u86 86) u93 93),Z1743,Z1743⟩,⟨Z2570,(R (R Z5867 u51 51) u115 115),Z2570,Z2570⟩,⟨Z3670,Z7103,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3878,Z7259,(R u65 Z26 65)⟩,⟨(R (R Z913 u86 86) u114 114),Z4876,(R (R Z913 u86 86) u114 114),(R (R Z913 u86 86) u114 114)⟩,⟨(R u7 Z1986 7),(R (R Z5468 u51 51) u115 115),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2910,Z6802,Z2910,Z2910⟩⟩,⟨⟨Z264,(R (R (R Z4172 u20 20) u51 51) u115 115),Z7392,Z264⟩,⟨(R u7 Z1143 7),(R (R Z4992 u78 78) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2177,(R Z5664 u100 100),Z2177,Z2177⟩,⟨(R (R Z3260 u125 125) u128 128),Z6905,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4496 u51 51) u100 100) u115 115),Z7580,(R u65 Z427 65)⟩,⟨(R u28 (R u26 Z1410 26) 28),(R (R Z5113 u20 20) u93 93),(R u28 (R u26 Z1410 26) 28),(R u28 (R u26 Z1410 26) 28)⟩,⟨Z2403,(R Z5776 u114 114),Z2403,Z2403⟩,⟨Z3524,Z7041,Z3524,Z3524⟩⟩,⟨⟨Z605,(R Z4749 u78 78),Z7793,Z605⟩,⟨(R (R (R Z1816 u100 100) u107 107) u115 115),(R (R Z5256 u86 86) u100 100),(R (R (R Z1816 u100 100) u107 107) u115 115),(R (R (R Z1816 u100 100) u107 107) u115 115)⟩,⟨(R Z2692 u20 20),Z6611,(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨Z3715,Z7142,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3992,Z7293,(R u1 Z42 1)⟩,⟨(R Z968 u115 115),(R (R Z4896 u51 51) u115 115),(R Z968 u115 115),(R Z968 u115 115)⟩,⟨(R u71 Z2022 71),(R (R Z5500 u51 51) u115 115),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2946 57),Z6833,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4234 u51 51) u86 86) u115 115),Z7461,(R u7 Z308 7)⟩,⟨Z1198,(R Z5019 u78 78),Z1198,Z1198⟩,⟨(R u43 Z2243 43),(R (R (R Z5688 u51 51) u100 100) u115 115),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3355,Z6928,Z3355,Z3355⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4560,Z7619,(R (R Z489 u78 78) u90 90)⟩,⟨(R Z1578 u32 32),(R Z5150 u20 20),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R (R Z2450 u79 79) u107 107),(R Z5827 u114 114),(R (R Z2450 u79 79) u107 107),(R (R Z2450 u79 79) u107 107)⟩,⟨Z3581,Z7060,Z3581,Z3581⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4770 u86 86) u93 93),Z7827,(R (R Z677 u30 30) u46 46)⟩,⟨Z1833,(R Z5275 u86 86),Z1833,Z1833⟩,⟨Z2761,Z6735,Z2761,Z2761⟩,⟨Z3758,Z7164,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4048,Z7316,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1021 u92 92),(R (R Z4918 u20 20) u78 78),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z2059,(R Z5541 u93 93),Z2059,Z2059⟩,⟨(R u57 (R u43 Z3034 43) 57),Z6866,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4349 u51 51) u115 115),Z7504,(R u7 Z335 7)⟩,⟨(R u57 Z1248 57),(R (R (R Z5048 u51 51) u78 78) u115 115),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2259,(R Z5705 u100 100),Z2259,Z2259⟩,⟨Z3422,Z6954,Z3422,Z3422⟩⟩,⟨⟨Z548,(R Z4652 u114 114),Z7673,Z548⟩,⟨(R u65 Z1689 65),(R (R (R Z5186 u20 20) u51 51) u115 115),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2498,Z5850,Z2498,Z2498⟩,⟨Z3613,Z7077,Z3613,Z3613⟩⟩,⟨⟨Z773,Z4806,Z773,Z773⟩,⟨Z1897,(R (R (R Z5303 u51 51) u86 86) u115 115),Z1897,Z1897⟩,⟨(R u62 Z2792 62),Z6753,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3801,Z7184,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3859,Z7223,(R u1 Z13 1)⟩,⟨(R u65 Z851 65),Z4852,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1950 u46 46),(R Z5446 u100 100),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2877 u115 115),Z6785,(R Z2877 u115 115),(R Z2877 u115 115)⟩⟩,⟨⟨Z194,(R Z4120 u78 78),Z7371,Z194⟩,⟨Z1083,(R (R Z4960 u78 78) u114 114),Z1083,Z1083⟩,⟨(R Z2131 u107 107),(R (R (R Z5579 u51 51) u93 93) u115 115),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3211,Z6892,Z3211,Z3211⟩⟩,⟨⟨Z387,(R Z4470 u100 100),Z7549,Z387⟩,⟨Z1381,(R (R Z5090 u20 20) u100 100),Z1381,Z1381⟩,⟨(R Z2320 u46 46),Z5751,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3475,Z7016,Z3475,Z3475⟩⟩,⟨⟨Z579,Z4720,Z7730,Z579⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R (R (R Z5230 u51 51) u86 86) u93 93) u115 115),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R Z2584 u58 58),Z5872,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3675,Z7109,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3882,Z7265,(R u65 Z30 65)⟩,⟨Z917,(R Z4883 u114 114),Z917,Z917⟩,⟨(R u7 Z1993 7),(R Z5482 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2925 u118 118) u128 128),Z6809,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨Z269,(R Z4181 u20 20),Z7399,Z269⟩,⟨(R u7 Z1149 7),(R (R (R (R Z4997 u51 51) u78 78) u100 100) u115 115),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z5668 u100 100),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3318,Z6912,Z3318,Z3318⟩⟩,⟨⟨Z436,(R Z4510 u100 100),Z7599,Z436⟩,⟨(R Z1469 u30 30),(R (R Z5130 u20 20) u100 100),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u43 Z2407 43),(R (R Z5780 u51 51) u115 115),(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3546,Z7046,Z3546,Z3546⟩⟩,⟨⟨Z621,(R (R Z4754 u20 20) u93 93),Z7801,Z621⟩,⟨Z1821,(R Z5261 u86 86),Z1821,Z1821⟩,⟨(R (R (R Z2715 u100 100) u114 114) u115 115),Z6715,(R (R (R Z2715 u100 100) u114 114) u115 115),(R (R (R Z2715 u100 100) u114 114) u115 115)⟩,⟨Z3722,Z7146,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4008,Z7299,(R u65 Z63 65)⟩,⟨Z1000,Z4902,Z1000,Z1000⟩,⟨Z2033,Z5507,Z2033,Z2033⟩,⟨(R u121 Z2956 121),Z6849,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4244 u86 86),Z7469,(R u7 Z317 7)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z5033 u78 78),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u43 Z2247 43),(R (R (R (R Z5693 u51 51) u100 100) u114 114) u115 115),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3373,Z6932,Z3373,Z3373⟩⟩,⟨⟨Z493,(R (R Z4570 u51 51) u115 115),Z7627,Z493⟩,⟨(R u96 Z1588 96),(R (R Z5166 u20 20) u114 114),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2454,Z5833,Z2454,Z2454⟩,⟨Z3586,Z7064,Z3586,Z3586⟩⟩,⟨⟨(R u7 Z713 7),(R Z4776 u86 86),Z7833,(R u7 Z713 7)⟩,⟨Z1837,(R Z5289 u86 86),Z1837,Z1837⟩,⟨(R (R Z2769 u118 118) u125 125),Z6740,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3762,Z7170,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4056 u78 78) u86 86),Z7326,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1025,(R (R (R Z4923 u78 78) u86 86) u93 93),Z1025,Z1025⟩,⟨Z2072,(R (R (R Z5546 u51 51) u93 93) u115 115),Z2072,Z2072⟩,⟨(R (R Z3069 u107 107) u115 115),Z6871,(R (R Z3069 u107 107) u115 115),(R (R Z3069 u107 107) u115 115)⟩⟩,⟨⟨(R u7 Z340 7),Z4358,Z7508,(R u7 Z340 7)⟩,⟨(R u28 (R u26 Z1291 26) 28),(R Z5054 u78 78),(R u28 (R u26 Z1291 26) 28),(R u28 (R u26 Z1291 26) 28)⟩,⟨Z2268,(R (R Z5712 u51 51) u115 115),Z2268,Z2268⟩,⟨Z3428,Z6965,Z3428,Z3428⟩⟩,⟨⟨Z553,Z4670,Z7680,Z553⟩,⟨(R u65 Z1698 65),(R (R Z5208 u86 86) u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2505 u128 128),(R (R (R Z5854 u51 51) u114 114) u115 115),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3642,Z7082,Z3642,Z3642⟩⟩,⟨⟨(R Z783 u32 32),Z4812,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1902,(R Z5307 u86 86),Z1902,Z1902⟩,⟨(R Z2846 u51 51),Z6759,(R Z2846 u51 51),(R Z2846 u51 51)⟩,⟨Z3818,Z7194,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3863,Z7227,(R u1 Z17 1)⟩,⟨Z859,Z4857,Z859,Z859⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5451 u100 100),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2885,Z6789,Z2885,Z2885⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4144 u20 20) u100 100),Z7377,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1098 u30 30),(R Z4964 u78 78),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5586 u93 93),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R Z3234 u64 64),Z6896,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4484 u100 100),Z7558,(R u1 Z401 1)⟩,⟨Z1387,(R (R (R Z5097 u20 20) u51 51) u115 115),Z1387,Z1387⟩,⟨Z2339,Z5765,Z2339,Z2339⟩,⟨Z3501,Z7025,Z3501,Z3501⟩⟩,⟨⟨Z587,(R Z4736 u78 78),Z7770,Z587⟩,⟨Z1766,(R (R Z5247 u86 86) u100 100),Z1766,Z1766⟩,⟨Z2677,Z6047,Z2677,Z2677⟩,⟨Z3691,Z7115,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3942,Z7272,(R u65 Z34 65)⟩,⟨(R (R Z942 u20 20) u51 51),Z4887,(R (R Z942 u20 20) u51 51),(R (R Z942 u20 20) u51 51)⟩,⟨(R u71 Z2007 71),Z5490,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2930 u118 118) u128 128),Z6813,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4196 u86 86),Z7408,(R (R Z294 u78 78) u86 86)⟩,⟨(R u71 Z1165 71),(R (R Z5001 u78 78) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u43 Z2198 43),(R Z5680 u100 100),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3325,Z6919,Z3325,Z3325⟩⟩,⟨⟨Z453,Z4528,Z7605,Z453⟩,⟨Z1553,(R (R Z5134 u20 20) u100 100),Z1553,Z1553⟩,⟨(R u43 Z2412 43),Z5786,(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z3551,Z7050,Z3551,Z3551⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4760 u20 20),Z7809,(R (R Z647 u78 78) u79 79)⟩,⟨Z1825,(R Z5265 u86 86),Z1825,Z1825⟩,⟨Z2719,Z6720,Z2719,Z2719⟩,⟨Z3733,Z7152,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4020,Z7303,(R u65 Z67 65)⟩,⟨Z1008,(R (R (R Z4907 u20 20) u78 78) u93 93),Z1008,Z1008⟩,⟨Z2042,(R (R (R Z5526 u93 93) u100 100) u114 114),Z2042,Z2042⟩,⟨(R u121 Z2963 121),Z6856,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4328,Z7476,(R u71 Z322 71)⟩,⟨(R u96 Z1217 96),(R Z5038 u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u43 Z2251 43),(R (R Z5697 u100 100) u114 114),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3382,Z6938,Z3382,Z3382⟩⟩,⟨⟨Z522,(R Z4626 u114 114),Z7639,Z522⟩,⟨(R u96 (R u94 Z1635 94) 96),(R (R (R (R Z5178 u20 20) u51 51) u114 114) u115 115),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2472,(R Z5839 u114 114),Z2472,Z2472⟩,⟨Z3594,Z7068,Z3594,Z3594⟩⟩,⟨⟨(R u7 Z720 7),(R Z4780 u86 86),Z7846,(R u7 Z720 7)⟩,⟨Z1844,(R Z5295 u86 86),Z1844,Z1844⟩,⟨(R u62 Z2777 62),Z6744,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3778,Z7175,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4076 u78 78) u100 100),Z7336,(R Z164 u20 20)⟩,⟨Z1044,(R (R Z4930 u78 78) u86 86),Z1044,Z1044⟩,⟨(R Z2079 u100 100),(R (R Z5560 u93 93) u114 114),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3105,Z6876,Z3105,Z3105⟩⟩,⟨⟨(R u7 Z344 7),Z4368,Z7516,(R u7 Z344 7)⟩,⟨(R u28 Z1343 28),(R (R (R Z5061 u20 20) u86 86) u100 100),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2287,(R Z5732 u114 114),Z2287,Z2287⟩,⟨Z3446,Z6976,Z3446,Z3446⟩⟩,⟨⟨Z557,(R (R (R Z4676 u51 51) u114 114) u115 115),Z7706,Z557⟩,⟨(R u65 Z1704 65),(R Z5214 u86 86),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2515 57),(R Z5858 u114 114),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3651,Z7087,Z3651,Z3651⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4820 u93 93) u114 114),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1919,(R Z5311 u86 86),Z1919,Z1919⟩,⟨Z2853,Z6765,Z2853,Z2853⟩,⟨Z3825,Z7198,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,Z7241,(R u65 Z21 65)⟩,⟨(R u26 Z884 26),(R (R Z4863 u51 51) u115 115),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5458 u114 114),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R Z2899 u64 64),Z6798,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4164 u20 20),Z7384,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z4972 u78 78) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R (R Z5658 u51 51) u100 100) u115 115),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3256,Z6900,Z3256,Z3256⟩⟩,⟨⟨(R u65 Z418 65),(R Z4488 u100 100),Z7565,(R u65 Z418 65)⟩,⟨(R Z1391 u92 92),(R (R (R Z5103 u20 20) u93 93) u100 100),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5772,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3517,Z7037,Z3517,Z3517⟩⟩,⟨⟨(R Z596 u92 92),(R Z4743 u78 78),Z7782,(R Z596 u92 92)⟩,⟨(R Z1788 u51 51),(R (R (R Z5252 u86 86) u100 100) u114 114),(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨(R (R Z2688 u20 20) u51 51),Z6395,(R (R Z2688 u20 20) u51 51),(R (R Z2688 u20 20) u51 51)⟩,⟨Z3708,Z7137,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3980 u20 20),Z7279,(R u1 Z38 1)⟩,⟨Z948,(R Z4892 u114 114),Z948,Z948⟩,⟨(R u71 Z2016 71),(R Z5495 u114 114),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2942 57),Z6824,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4216 u86 86),Z7431,(R u7 Z302 7)⟩,⟨(R u71 Z1172 71),(R Z5013 u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u43 Z2210 43),(R Z5684 u100 100),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3337,Z6924,Z3337,Z3337⟩⟩,⟨⟨Z470,(R (R Z4536 u51 51) u115 115),Z7612,Z470⟩,⟨Z1572,(R (R Z5142 u20 20) u114 114),Z1572,Z1572⟩,⟨Z2430,Z5820,Z2430,Z2430⟩,⟨Z3568,Z7055,Z3568,Z3568⟩⟩,⟨⟨Z654,(R Z4765 u20 20),Z7819,Z654⟩,⟨Z1829,(R (R Z5271 u86 86) u114 114),Z1829,Z1829⟩,⟨Z2741,Z6731,Z2741,Z2741⟩,⟨Z3739,Z7157,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4036,Z7309,(R u65 Z71 65)⟩,⟨(R Z1017 u92 92),(R (R Z4914 u20 20) u78 78),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2053,(R (R Z5530 u93 93) u100 100),Z2053,Z2053⟩,⟨(R u57 (R u43 Z3021 43) 57),Z6860,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4340,Z7495,(R u71 Z329 71)⟩,⟨(R u96 Z1228 96),(R (R Z5044 u78 78) u114 114),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2255,(R (R (R Z5701 u51 51) u100 100) u115 115),Z2255,Z2255⟩,⟨Z3388,Z6942,Z3388,Z3388⟩⟩,⟨⟨(R (R Z544 u79 79) u107 107),Z4644,Z7662,(R (R Z544 u79 79) u107 107)⟩,⟨Z1659,(R (R Z5182 u20 20) u114 114),Z1659,Z1659⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z5844 u51 51) u115 115),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3608,Z7073,Z3608,Z3608⟩⟩,⟨⟨Z758,(R Z4799 u93 93),Z758,Z758⟩,⟨Z1879,(R (R Z5299 u86 86) u114 114),Z1879,Z1879⟩,⟨(R u62 Z2786 62),Z6748,(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3793,Z7180,Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z179,(R Z4092 u78 78),Z7346,Z179⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z4934 u78 78) u86 86),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R (R Z5566 u93 93) u114 114),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R (R Z3121 u92 92) u122 122),Z6882,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4402 u51 51) u93 93) u115 115),Z7533,(R u71 Z364 71)⟩,⟨(R u28 Z1349 28),(R (R Z5066 u20 20) u86 86),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2292 u100 100) u107 107),(R Z5739 u114 114),(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3454,Z6987,Z3454,Z3454⟩⟩,⟨⟨(R u28 Z563 28),(R (R Z4694 u51 51) u115 115),Z7713,(R u28 Z563 28)⟩,⟨Z1726,(R Z5218 u86 86),Z1726,Z1726⟩,⟨(R (R Z2556 u114 114) u115 115),(R (R Z5863 u51 51) u115 115),(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,⟨Z3661,Z7092,Z3661,Z3661⟩⟩,⟨⟨(R u1 Z817 1),(R Z4839 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1923,(R Z5423 u93 93),Z1923,Z1923⟩,⟨Z2860,Z6770,Z2860,Z2860⟩,⟨Z3829,Z7208,Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3840,Z7220,(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R Z4847 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1937,(R Z5430 u93 93),Z1937,Z1937⟩,⟨(R Z2874 u115 115),Z6776,(R Z2874 u115 115),(R Z2874 u115 115)⟩⟩,⟨⟨(R Z190 u100 100),(R Z4114 u78 78),Z7366,(R Z190 u100 100)⟩,⟨Z1079,(R Z4955 u78 78),Z1079,Z1079⟩,⟨(R u121 Z2119 121),(R (R Z5573 u93 93) u114 114),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6888,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4414 u93 93),Z7544,(R u71 Z369 71)⟩,⟨Z1367,(R (R Z5071 u20 20) u86 86),Z1367,Z1367⟩,⟨Z2313,(R (R Z5745 u51 51) u115 115),Z2313,Z2313⟩,⟨Z3471,Z7011,Z3471,Z3471⟩⟩,⟨⟨Z574,(R (R Z4706 u51 51) u115 115),Z7722,Z574⟩,⟨Z1756,(R (R Z5227 u86 86) u93 93),Z1756,Z1756⟩,⟨Z2576,(R (R Z5868 u51 51) u115 115),Z2576,Z2576⟩,⟨Z3671,Z7105,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3879,Z7260,(R u65 Z27 65)⟩,⟨(R (R Z914 u90 90) u114 114),(R Z4877 u114 114),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨(R u7 Z1987 7),Z5470,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2911,Z6803,Z2911,Z2911⟩⟩,⟨⟨Z266,(R Z4176 u20 20),Z7393,Z266⟩,⟨(R u7 Z1145 7),(R (R Z4994 u78 78) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z5665 u100 100),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R (R Z3261 u125 125) u128 128),Z6906,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4500 u100 100),Z7581,(R u65 Z428 65)⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R Z5114 u20 20) u93 93),(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨Z2404,(R Z5777 u114 114),Z2404,Z2404⟩,⟨Z3531,Z7042,Z3531,Z3531⟩⟩,⟨⟨Z609,(R Z4750 u78 78),Z7798,Z609⟩,⟨(R (R Z1817 u107 107) u115 115),(R (R Z5257 u86 86) u100 100),(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨Z2710,Z6683,Z2710,Z2710⟩,⟨Z3716,Z7143,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3996 u93 93),Z7294,(R u1 Z44 1)⟩,⟨(R Z969 u115 115),(R (R Z4897 u51 51) u115 115),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u71 Z2023 71),(R (R Z5501 u51 51) u115 115),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2947 57),Z6834,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4235 u51 51) u86 86) u115 115),Z7462,(R u7 Z314 7)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5020 u78 78),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u43 Z2244 43),(R Z5690 u100 100),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3357,Z6929,Z3357,Z3357⟩⟩,⟨⟨(R Z490 u90 90),Z4564,Z7620,(R Z490 u90 90)⟩,⟨Z1579,(R (R Z5151 u20 20) u114 114),Z1579,Z1579⟩,⟨(R Z2451 u79 79),(R (R Z5829 u51 51) u115 115),(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3582,Z7061,Z3582,Z3582⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4772 u86 86) u100 100),Z7828,(R (R Z678 u30 30) u46 46)⟩,⟨Z1834,(R Z5276 u86 86),Z1834,Z1834⟩,⟨Z2764,Z6736,Z2764,Z2764⟩,⟨Z3759,Z7166,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4052 u20 20) u78 78),Z7317,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1022 u92 92),(R (R Z4919 u20 20) u78 78),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z2064,(R Z5543 u93 93),Z2064,Z2064⟩,⟨(R u121 Z3045 121),Z6867,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4350 u51 51) u115 115),Z7505,(R u7 Z336 7)⟩,⟨(R u121 Z1276 121),(R (R (R Z5049 u51 51) u78 78) u115 115),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2260,(R Z5706 u100 100),Z2260,Z2260⟩,⟨Z3424,Z6955,Z3424,Z3424⟩⟩,⟨⟨(R u28 Z549 28),(R (R Z4654 u51 51) u115 115),Z7674,(R u28 Z549 28)⟩,⟨(R u65 Z1692 65),(R Z5188 u20 20),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2501 u110 110) u128 128),Z5851,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3620,Z7078,Z3620,Z3620⟩⟩,⟨⟨(R Z779 u32 32),(R Z4807 u114 114),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1898,(R (R (R Z5304 u51 51) u86 86) u115 115),Z1898,Z1898⟩,⟨Z2825,Z6756,Z2825,Z2825⟩,⟨Z3803,Z7185,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3860,Z7224,(R u1 Z14 1)⟩,⟨(R u65 Z853 65),(R Z4853 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1951,(R Z5447 u100 100),Z1951,Z1951⟩,⟨Z2878,Z6786,Z2878,Z2878⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4124 u20 20) u86 86),Z7372,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1086,(R (R (R Z4961 u51 51) u78 78) u115 115),Z1086,Z1086⟩,⟨Z2136,(R Z5582 u93 93),Z2136,Z2136⟩,⟨Z3231,Z6893,Z3231,Z3231⟩⟩,⟨⟨(R u1 Z389 1),(R Z4472 u100 100),Z7550,(R u1 Z389 1)⟩,⟨Z1384,(R Z5092 u20 20),Z1384,Z1384⟩,⟨Z2332,Z5752,Z2332,Z2332⟩,⟨Z3491,Z7017,Z3491,Z3491⟩⟩,⟨⟨Z581,Z4730,Z7731,Z581⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5232 u86 86) u93 93),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R Z2585 u58 58),Z5999,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3677,Z7111,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3883,Z7266,(R u65 Z31 65)⟩,⟨(R Z938 u20 20),(R (R Z4884 u51 51) u115 115),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1995 7),(R (R Z5483 u51 51) u115 115),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2926 u118 118) u128 128),Z6810,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨Z270,(R Z4182 u20 20),Z7400,Z270⟩,⟨(R u71 Z1158 71),(R (R Z4998 u78 78) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u43 Z2193 43),(R Z5669 u100 100),(R u43 Z2193 43),(R u43 Z2193 43)⟩,⟨Z3319,Z6914,Z3319,Z3319⟩⟩,⟨⟨Z440,Z4514,Z7600,Z440⟩,⟨(R Z1470 u30 30),(R (R Z5131 u20 20) u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u43 Z2408 43),(R (R Z5781 u51 51) u115 115),(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3547,Z7047,Z3547,Z3547⟩⟩,⟨⟨Z623,(R (R Z4756 u20 20) u100 100),Z7803,Z623⟩,⟨Z1822,(R (R Z5262 u86 86) u114 114),Z1822,Z1822⟩,⟨(R (R (R Z2716 u100 100) u114 114) u115 115),Z6716,(R (R (R Z2716 u100 100) u114 114) u115 115),(R (R (R Z2716 u100 100) u114 114) u115 115)⟩,⟨Z3727,Z7147,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4010,Z7300,(R u65 Z64 65)⟩,⟨Z1002,Z4903,Z1002,Z1002⟩,⟨Z2036,(R (R Z5522 u93 93) u100 100),Z2036,Z2036⟩,⟨(R u121 Z2957 121),Z6850,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4248 u86 86),Z7472,(R u71 Z318 71)⟩,⟨(R (R Z1208 u20 20) u32 32),(R Z5035 u78 78),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R u43 Z2248 43),(R (R Z5694 u100 100) u114 114),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3375,Z6933,Z3375,Z3375⟩⟩,⟨⟨(R u43 Z500 43),Z4576,Z7630,(R u43 Z500 43)⟩,⟨Z1597,(R (R (R Z5167 u20 20) u51 51) u115 115),Z1597,Z1597⟩,⟨Z2459,Z5836,Z2459,Z2459⟩,⟨Z3589,Z7065,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z714 7),(R Z4777 u86 86),Z7842,(R u7 Z714 7)⟩,⟨Z1838,(R Z5290 u86 86),Z1838,Z1838⟩,⟨(R (R Z2770 u118 118) u125 125),Z6741,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3763,Z7171,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z141,(R Z4062 u78 78),Z7328,Z141⟩,⟨Z1028,(R (R (R Z4925 u78 78) u86 86) u100 100),Z1028,Z1028⟩,⟨Z2076,(R Z5547 u93 93),Z2076,Z2076⟩,⟨Z3071,Z6873,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z341 7),Z4362,Z7510,(R u7 Z341 7)⟩,⟨(R u28 (R u26 Z1302 26) 28),(R Z5056 u78 78),(R u28 (R u26 Z1302 26) 28),(R u28 (R u26 Z1302 26) 28)⟩,⟨Z2280,Z5714,Z2280,Z2280⟩,⟨Z3441,Z6966,Z3441,Z3441⟩⟩,⟨⟨(R u28 Z554 28),Z4672,Z7682,(R u28 Z554 28)⟩,⟨(R u65 Z1700 65),(R (R Z5210 u86 86) u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2506 u110 110) u128 128),(R (R (R Z5855 u51 51) u114 114) u115 115),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3645,Z7083,Z3645,Z3645⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4814 u93 93) u100 100),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1903,(R Z5308 u86 86),Z1903,Z1903⟩,⟨(R Z2848 u51 51),Z6760,(R Z2848 u51 51),(R Z2848 u51 51)⟩,⟨Z3822,Z7195,Z3822,Z3822⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,Z7229,(R u1 Z18 1)⟩,⟨Z864,Z4860,Z864,Z864⟩,⟨(R Z1973 u118 118),(R Z5452 u100 100),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2888,Z6790,Z2888,Z2888⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4148 u20 20),Z7378,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1101 u30 30),(R Z4965 u78 78),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5653 u100 100),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3237,Z6897,Z3237,Z3237⟩⟩,⟨⟨(R u1 Z404 1),(R Z4485 u100 100),Z7559,(R u1 Z404 1)⟩,⟨(R Z1388 u92 92),(R Z5098 u20 20),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5768 u114 114),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3503,Z7028,Z3503,Z3503⟩⟩,⟨⟨Z590,(R (R Z4737 u78 78) u93 93),Z7771,Z590⟩,⟨(R u43 Z1767 43),(R (R Z5248 u86 86) u100 100),(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨Z2678,Z6095,Z2678,Z2678⟩,⟨Z3694,Z7122,Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z35,(R Z3974 u78 78),Z7273,Z35⟩,⟨(R Z943 u51 51),Z4888,(R Z943 u51 51),(R Z943 u51 51)⟩,⟨(R u71 Z2010 71),Z5491,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2938 57),Z6815,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4200 u86 86) u93 93),Z7417,(R Z295 u78 78)⟩,⟨(R u71 Z1167 71),(R Z5002 u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u43 Z2204 43),(R (R Z5681 u100 100) u114 114),(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨Z3326,Z6920,Z3326,Z3326⟩⟩,⟨⟨(R u26 Z456 26),(R Z4530 u114 114),Z7606,(R u26 Z456 26)⟩,⟨Z1564,(R (R Z5136 u20 20) u100 100),Z1564,Z1564⟩,⟨(R u43 Z2413 43),Z5788,(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3563,Z7051,Z3563,Z3563⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u93 93),(R (R Z4762 u20 20) u114 114),Z7810,(R (R (R Z649 u78 78) u79 79) u93 93)⟩,⟨Z1826,(R Z5266 u86 86),Z1826,Z1826⟩,⟨Z2735,Z6723,Z2735,Z2735⟩,⟨Z3735,Z7153,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4024,Z7304,(R u65 Z68 65)⟩,⟨Z1009,(R (R (R Z4909 u20 20) u78 78) u100 100),Z1009,Z1009⟩,⟨Z2044,(R (R (R (R Z5527 u51 51) u93 93) u100 100) u115 115),Z2044,Z2044⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6857,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),Z4330,Z7480,(R u71 Z325 71)⟩,⟨(R u96 Z1225 96),(R Z5040 u78 78),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u43 Z2252 43),(R (R (R Z5698 u51 51) u100 100) u115 115),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3384,Z6939,Z3384,Z3384⟩⟩,⟨⟨(R Z540 u79 79),Z4636,Z7641,(R Z540 u79 79)⟩,⟨(R u96 Z1640 96),(R (R Z5179 u20 20) u114 114),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5840 u114 114),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3595,Z7069,Z3595,Z3595⟩⟩,⟨⟨(R u7 Z722 7),(R Z4781 u86 86),Z7848,(R u7 Z722 7)⟩,⟨Z1871,(R Z5296 u86 86),Z1871,Z1871⟩,⟨(R u62 Z2780 62),Z6745,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3780,Z7176,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4080 u78 78),Z7337,(R Z165 u20 20)⟩,⟨Z1046,(R (R (R Z4931 u78 78) u86 86) u114 114),Z1046,Z1046⟩,⟨(R Z2081 u100 100),(R Z5562 u93 93),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R Z3118 u122 122) u128 128),Z6878,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4376 u93 93) u100 100),Z7517,(R u71 Z361 71)⟩,⟨(R u28 Z1344 28),(R (R Z5062 u20 20) u86 86),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R (R Z2289 u100 100) u107 107),Z5736,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3447,Z6978,Z3447,Z3447⟩⟩,⟨⟨(R u28 Z558 28),(R Z4680 u114 114),Z7707,(R u28 Z558 28)⟩,⟨Z1712,(R Z5215 u86 86),Z1712,Z1712⟩,⟨(R u57 Z2516 57),(R Z5860 u114 114),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3653,Z7088,Z3653,Z3653⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R (R Z4821 u51 51) u93 93) u115 115),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1920,(R Z5312 u86 86),Z1920,Z1920⟩,⟨Z2854,Z6766,Z2854,Z2854⟩,⟨Z3826,Z7199,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,Z7242,(R u65 Z22 65)⟩,⟨(R Z887 u20 20),Z4865,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1977,(R (R Z5459 u51 51) u115 115),Z1977,Z1977⟩,⟨(R Z2900 u64 64),Z6799,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z247,(R (R Z4166 u20 20) u114 114),Z7387,Z247⟩,⟨(R u7 Z1137 7),(R (R (R Z4973 u78 78) u93 93) u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2164,(R Z5660 u100 100),Z2164,Z2164⟩,⟨Z3257,Z6901,Z3257,Z3257⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4490 u100 100) u114 114),Z7569,(R u65 Z421 65)⟩,⟨(R Z1392 u92 92),(R (R (R Z5109 u20 20) u93 93) u114 114),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2347 u125 125),Z5773,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3519,Z7038,Z3519,Z3519⟩⟩,⟨⟨(R Z597 u92 92),(R (R Z4745 u78 78) u114 114),Z7783,(R Z597 u92 92)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R (R (R Z5253 u51 51) u86 86) u100 100) u115 115),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R (R Z2689 u20 20) u51 51),Z6427,(R (R Z2689 u20 20) u51 51),(R (R Z2689 u20 20) u51 51)⟩,⟨Z3710,Z7138,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3982 u86 86),Z7284,(R u1 Z39 1)⟩,⟨Z964,(R Z4893 u114 114),Z964,Z964⟩,⟨(R u71 Z2018 71),(R Z5496 u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2943 57),Z6826,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4224 u86 86),Z7438,(R u7 Z304 7)⟩,⟨(R u71 Z1174 71),(R (R Z5015 u78 78) u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u43 Z2212 43),(R Z5685 u100 100),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3351,Z6925,Z3351,Z3351⟩⟩,⟨⟨Z481,Z4540,Z7613,Z481⟩,⟨(R Z1574 u32 32),(R (R (R Z5143 u20 20) u51 51) u115 115),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2435,Z5821,Z2435,Z2435⟩,⟨Z3569,Z7056,Z3569,Z3569⟩⟩,⟨⟨Z657,(R Z4766 u20 20),Z7823,Z657⟩,⟨Z1830,(R (R (R Z5272 u51 51) u86 86) u115 115),Z1830,Z1830⟩,⟨Z2744,Z6732,Z2744,Z2744⟩,⟨Z3741,Z7158,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4042,Z7311,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1018 u92 92),(R (R (R Z4915 u20 20) u78 78) u114 114),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z2054,(R (R Z5531 u93 93) u100 100),Z2054,Z2054⟩,⟨(R u57 Z3022 57),Z6861,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4344,Z7496,(R u71 Z332 71)⟩,⟨(R Z1231 u86 86),(R (R Z5045 u78 78) u114 114),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2256,(R Z5702 u100 100),Z2256,Z2256⟩,⟨Z3390,Z6951,Z3390,Z3390⟩⟩,⟨⟨(R (R Z545 u79 79) u107 107),Z4645,Z7667,(R (R Z545 u79 79) u107 107)⟩,⟨(R u1 Z1663 1),(R (R (R Z5183 u20 20) u51 51) u115 115),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2485,(R (R Z5845 u51 51) u115 115),Z2485,Z2485⟩,⟨Z3609,Z7074,Z3609,Z3609⟩⟩,⟨⟨Z762,(R Z4801 u100 100),Z762,Z762⟩,⟨Z1893,(R (R Z5300 u86 86) u114 114),Z1893,Z1893⟩,⟨(R u62 Z2787 62),Z6749,(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3795,Z7181,Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z181,(R Z4096 u78 78),Z7347,Z181⟩,⟨(R Z1072 u86 86),(R (R Z4935 u78 78) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u57 Z2089 57),(R (R (R Z5567 u51 51) u93 93) u115 115),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z6884,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4403 u51 51) u93 93) u115 115),Z7539,(R u71 Z365 71)⟩,⟨(R u28 Z1351 28),(R (R (R Z5067 u20 20) u86 86) u114 114),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨(R (R Z2293 u100 100) u107 107),(R Z5740 u114 114),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3456,Z6988,Z3456,Z3456⟩⟩,⟨⟨Z564,(R (R Z4696 u51 51) u115 115),Z7718,Z564⟩,⟨Z1729,(R Z5219 u86 86),Z1729,Z1729⟩,⟨Z2563,(R (R Z5864 u51 51) u115 115),Z2563,Z2563⟩,⟨Z3663,Z7094,Z3663,Z3663⟩⟩,⟨⟨(R u1 Z823 1),(R Z4842 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1924,(R (R Z5425 u93 93) u114 114),Z1924,Z1924⟩,⟨Z2865,Z6772,Z2865,Z2865⟩,⟨Z3830,Z7209,Z3830,Z3830⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39631 ok39631)
