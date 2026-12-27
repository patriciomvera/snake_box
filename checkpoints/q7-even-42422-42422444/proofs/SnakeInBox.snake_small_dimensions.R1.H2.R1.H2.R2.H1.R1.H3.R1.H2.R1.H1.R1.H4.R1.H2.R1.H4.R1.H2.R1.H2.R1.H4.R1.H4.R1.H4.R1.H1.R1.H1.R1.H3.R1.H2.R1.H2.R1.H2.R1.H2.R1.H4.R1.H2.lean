import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s43296 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260715) (lf 7453376411968333201450) (lf 90117)) (node (lf 29140078338053) (lf 1144030862041055243) (lf 29140078338053) (lf 29140078338053)) (node (lf 140200551833759) (lf 7822284280641524072506) (lf 140200551833759) (lf 140200551833759)) (node (lf 15504007363) (lf 7010501415318493364236) (lf 15504007363) (lf 15504007363))) (node (node (lf 9887652990688889487364) (lf 3490139) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11745452195) (lf 1144014369366392856) (lf 11745452195) (lf 11745452195)) (node (lf 56629748359235) (lf 1035951066443415624) (lf 56629748359235) (lf 56629748359235)) (node (lf 66528037642341) (lf 7305658332095684329492) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 12013707411) (lf 116557292929048) (lf 12013707411) (lf 12013707411)) (node (lf 3691421747) (lf 9371783753541599313964) (lf 3691421747) (lf 3691421747)) (node (lf 53331750412361) (lf 1103496267310956556) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023603) (lf 999900282413105174) (lf 2023603) (lf 2023603))) (node (node (lf 103364831690900) (lf 1008906378532012043) (lf 103364831690900) (lf 103364831690900)) (node (lf 136902151184565) (lf 1035926877187407924) (lf 136902151184565) (lf 136902151184565)) (node (lf 1558297154224209946) (lf 134703731900490) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 17248821441) (lf 1044936279357980704) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1138823) (lf 3359035) (lf 8781695110963702595632) (lf 1138823)) (node (lf 15369412773) (lf 1035951066443415563) (lf 15369412773) (lf 15369412773)) (node (lf 106115691389105) (lf 1008908578629353530) (lf 106115691389105) (lf 106115691389105)) (node (lf 125909316706469) (lf 8560081960708442816524) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 647179) (lf 3424615) (lf 647179) (lf 647179)) (node (lf 97318390243469) (lf 981901273039798296) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729796874309) (lf 8486529211176512684116) (lf 57729796874309) (lf 57729796874309)) (node (lf 15973761194) (lf 1044936278552674324) (lf 15973761194) (lf 15973761194))) (node (node (lf 14295408787) (lf 837764092583575563) (lf 14295408787) (lf 14295408787)) (node (lf 29140480991253) (lf 8043735273822407524396) (lf 29140480991253) (lf 29140480991253)) (node (lf 6107586579) (lf 1103489670912180246) (lf 6107586579) (lf 6107586579)) (node (lf 17114800375) (lf 8191291199919214952470) (lf 17114800375) (lf 17114800375))) (node (node (lf 10805829783) (lf 1026922976333217803) (lf 10805829783) (lf 10805829783)) (node (lf 105015911276699) (lf 9371972909123995729972) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825364451407) (lf 1103509465343000646) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178761) (lf 8560226086891635212320) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409392645) (lf 3178821) (lf 1044946176573243466) (lf 1409392645)) (node (lf 12282290339) (lf 1117019160485757030) (lf 12282290339) (lf 12282290339)) (node (lf 9445602264933595480224) (lf 9150539929242110165056) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 65427854647335) (lf 5903633724897170210836) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1433759) (lf 3375481) (lf 1433759) (lf 1433759)) (node (lf 7449468967) (lf 139646433361944) (lf 7449468967) (lf 7449468967)) (node (lf 14027415749) (lf 9371972930014716657754) (lf 14027415749) (lf 14027415749)) (node (lf 110621361578709332299202606) (lf 8560289130689348747284) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 819742003734659206) (lf 1144008871808172043) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 30239992635415) (lf 8486529189186280128556) (lf 30239992635415) (lf 30239992635415)) (node (lf 14295916741) (lf 134702523777060) (lf 14295916741) (lf 14295916741)) (node (lf 16712130745) (lf 8191120065332397817882) (lf 16712130745) (lf 16712130745))) (node (node (lf 10625612834976808763408) (lf 1035933474257109003) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1548469) (lf 864791191529979958) (lf 1548469) (lf 1548469)) (node (lf 140202699612367) (lf 828743704692031500) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326223) (lf 7674701308757696561188) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4899151889) (lf 3342667) (lf 8191246189211708604484) (lf 4899151889)) (node (lf 15637881009) (lf 1008900880973791256) (lf 15637881009) (lf 15637881009)) (node (lf 8338874188302428700867) (lf 1035933474928508992) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805726941351) (lf 6493974571253223391252) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 11879456909) (lf 9059893259) (lf 11879456909) (lf 11879456909)) (node (lf 62126769446957) (lf 8043600165833586163756) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449731147) (lf 9371981942711529554020) (lf 7449731147) (lf 7449731147)) (node (lf 7584161873) (lf 6272631657866327261206) (lf 7584161873) (lf 7584161873))) (node (node (lf 14698111123) (lf 1035926879402246196) (lf 14698111123) (lf 14698111123)) (node (lf 105015642742935) (lf 819754095744565300) (lf 105015642742935) (lf 105015642742935)) (node (lf 16577716423) (lf 1103512761730449446) (lf 16577716423) (lf 16577716423)) (node (lf 141304358953151) (lf 7674584212968361459744) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 2886000675) (lf 7516782603) (lf 2886000675) (lf 2886000675)) (node (lf 96114251522628260181950494) (lf 981884781841825846) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 141302345490593) (lf 7674521151578461880332) (lf 141302345490593) (lf 141302345490593)) (node (lf 3211553) (lf 1044936279760633894) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 155659) (lf 3244337) (lf 882806693846089776) (lf 155659)) (node (lf 10773348923200854310916) (lf 1035947770123173978) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 9371810785588751483038) (lf 1026922976333332538) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1876069) (lf 828753600296828940) (lf 1876069) (lf 1876069))) (node (node (lf 1187981) (lf 3277151) (lf 1187981) (lf 1187981)) (node (lf 1417261) (lf 1144016568389681176) (lf 1417261) (lf 1417261)) (node (lf 1468229558448218178) (lf 1117018059967332424) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 13282160193960349040712) (lf 6494019607249497178132) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 14161207443) (lf 123151744958475) (lf 14161207443) (lf 14161207443)) (node (lf 3959840787) (lf 8412580083304722071596) (lf 3959840787) (lf 3959840787)) (node (lf 12396644407632502259728) (lf 1103472078591655956) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1108019663920054450) (lf 7674701301061115166742) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1302559) (lf 100064618741814) (lf 1302559) (lf 1302559)) (node (lf 1531963) (lf 8412670159695316156468) (lf 1531963) (lf 1531963)) (node (lf 122610245001371) (lf 134706147819630) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195139) (lf 8560145022098342395936) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1204363) (lf 3522875) (lf 891820490707484740) (lf 1204363)) (node (lf 125905692565637) (lf 1117015861950873696) (lf 125905692565637) (lf 125905692565637)) (node (lf 141300197744817) (lf 1035930176393625658) (lf 141300197744817) (lf 141300197744817)) (node (lf 9003056068993060733092) (lf 936849886958714892) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 9961593105864873607178) (lf 3162479) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 846773498580123788) (lf 1008926169741606936) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12101532530700077023300) (lf 1035944470044786772) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 925797) (lf 7674728321559367811092) (lf 925797) (lf 925797))) (node (node (lf 14295670933) (lf 954857684640038923) (lf 14295670933) (lf 14295670933)) (node (lf 169328347742228) (lf 9150539918246993887276) (lf 169328347742228) (lf 169328347742228)) (node (lf 14295916691) (lf 1103509462121775126) (lf 14295916691) (lf 14295916691)) (node (lf 17114783975) (lf 6272613645666841002010) (lf 17114783975) (lf 17114783975))) (node (node (lf 12819095707) (lf 102263910432826) (lf 12819095707) (lf 12819095707)) (node (lf 855787295844221082) (lf 1116991671688364084) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12913288357382577569822) (lf 1103512764146368586) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3293449) (lf 7305658340891777351716) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630683653) (lf 3162439) (lf 1071984267011932264) (lf 4630683653)) (node (lf 15503646887) (lf 136348502524016) (lf 15503646887) (lf 15503646887)) (node (lf 4765294659) (lf 8486484164185122619456) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777123) (lf 828744804740546580) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1187857) (lf 3473785) (lf 1187857) (lf 1187857)) (node (lf 12819243183) (lf 7822230229749414133804) (lf 12819243183) (lf 12819243183)) (node (lf 13960298692) (lf 1117012562409291866) (lf 13960298692) (lf 13960298692)) (node (lf 16040911023) (lf 7674539171474529533974) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214797333) (lf 837768490630152203) (lf 2214797333) (lf 2214797333)) (node (lf 105015777091763) (lf 1035922479812231212) (lf 105015777091763) (lf 105015777091763)) (node (lf 1098995421161226388) (lf 1103492970386636836) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9445854497302812360888) (lf 891813891624452122) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10625756967207516176400) (lf 1144019866924613643) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 35738356244527) (lf 1035927976699035702) (lf 35738356244527) (lf 35738356244527)) (node (lf 1843297) (lf 7453151215494289850380) (lf 1843297) (lf 1843297)) (node (lf 3211543) (lf 8191246171619522560036) (lf 3211543) (lf 3211543)))) (node (node (node (lf 145140366901252) (lf 3244369) (lf 8191291225207982391364) (lf 145140366901252)) (node (lf 127555698213028) (lf 1144008871808172056) (lf 127555698213028) (lf 127555698213028)) (node (lf 11953868501719538221060) (lf 9372062987713613070400) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9076870068535266394278) (lf 7674566191972782178324) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14027202705) (lf 126452897726475) (lf 14027202705) (lf 14027202705)) (node (lf 11216124826914795126800) (lf 819749697698054188) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 100949364644900102929465414) (lf 1117019159479058534) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 974931) (lf 8191093041535610290198) (lf 974931) (lf 974931))) (node (node (lf 8043618172539877081226) (lf 98965375549492) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9076653869361651925158) (lf 7822257255745224917044) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568218308758) (lf 1103503965905731626) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 140204310388959) (lf 7674593220167616217120) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 11476967587) (lf 139647037456456) (lf 11476967587) (lf 11476967587)) (node (lf 140200686117051) (lf 9371954895824997842998) (lf 140200686117051) (lf 140200686117051)) (node (lf 141302345375905) (lf 828747003226963980) (lf 141302345375905) (lf 141302345375905)) (node (lf 3178789) (lf 7674728331454972461094) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 548883) (lf 3391797) (lf 1044936280431722544) (lf 548883)) (node (lf 15369281699) (lf 119854284357643) (lf 15369281699) (lf 15369281699)) (node (lf 35738356162593) (lf 1144016568389795898) (lf 35738356162593) (lf 35738356162593)) (node (lf 6778806309) (lf 828755799320117260) (lf 6778806309) (lf 6778806309))) (node (node (lf 11610988677) (lf 3408225) (lf 11610988677) (lf 11610988677)) (node (lf 24741897609229) (lf 1026926274868150296) (lf 24741897609229) (lf 24741897609229)) (node (lf 15503777987) (lf 1144040757645852744) (lf 15503777987) (lf 15503777987)) (node (lf 16712016103) (lf 7453277320681902964756) (lf 16712016103) (lf 16712016103))) (node (node (lf 1220629) (lf 9060614168) (lf 1220629) (lf 1220629)) (node (lf 12148170899) (lf 9371810775139363586092) (lf 12148170899) (lf 12148170899)) (node (lf 15101206735) (lf 1103496267847827476) (lf 15101206735) (lf 15101206735)) (node (lf 2007221) (lf 8191237156723686408214) (lf 2007221) (lf 2007221))) (node (node (lf 6375612447) (lf 1144014369970962486) (lf 6375612447) (lf 6375612447)) (node (lf 1414164371814563866) (lf 981883682330198068) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 122060489179290) (lf 1103490773510832196) (lf 122060489179290) (lf 122060489179290)) (node (lf 3260675) (lf 8560172043696106668064) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597587) (lf 3326271) (lf 1044942878038360132) (lf 1597587)) (node (lf 56628540137507) (lf 125353654616164) (lf 56628540137507) (lf 56628540137507)) (node (lf 106115557105825) (lf 9372062984415078187066) (lf 106115557105825) (lf 106115557105825)) (node (lf 61029942616135) (lf 7674728317161321299980) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1433745) (lf 3309935) (lf 1433745) (lf 1433745)) (node (lf 3288719403) (lf 1144034160575987736) (lf 3288719403) (lf 3288719403)) (node (lf 12175256455500754599946) (lf 9372062998708729348180) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 69826572574823) (lf 8191246162823429537812) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 30238650343447) (lf 1026915279751708683) (lf 30238650343447) (lf 30238650343447)) (node (lf 103916265447573) (lf 8486484153190006341676) (lf 103916265447573) (lf 103916265447573)) (node (lf 14698569923) (lf 1103478676466827296) (lf 14698569923) (lf 14698569923)) (node (lf 16577781943) (lf 6272640667264605274138) (lf 16577781943) (lf 16577781943))) (node (node (lf 14966841503) (lf 105562176553024) (lf 14966841503) (lf 14966841503)) (node (lf 12953559227) (lf 8043618185729653817398) (lf 12953559227) (lf 12953559227)) (node (lf 15101321423) (lf 1103512766159634536) (lf 15101321423) (lf 15101321423)) (node (lf 3244301) (lf 828759099465662500) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074183301) (lf 3293511) (lf 7453376422963449479230) (lf 11074183301)) (node (lf 12416508069) (lf 1144050653854679160) (lf 12416508069) (lf 12416508069)) (node (lf 13356277955) (lf 8412724209487914467392) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777095) (lf 8191029990041315360788) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5435957261) (lf 3219847) (lf 5435957261) (lf 5435957261)) (node (lf 16040452267) (lf 8486313016404165951532) (lf 16040452267) (lf 16040452267)) (node (lf 13960249484) (lf 9150612004428334268512) (lf 13960249484) (lf 13960249484)) (node (lf 140203773452463) (lf 6493974572352735019030) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 50031738707987) (lf 98965375221812) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015777091735) (lf 1144008871808729132) (lf 105015777091735) (lf 105015777091735)) (node (lf 1827015) (lf 1103512761596231716) (lf 1827015) (lf 1827015)) (node (lf 17181868220) (lf 7674701303260138422298) (lf 17181868220) (lf 17181868220))) (node (node (lf 12953329809) (lf 123154362794056) (lf 12953329809) (lf 12953329809)) (node (lf 69823350956087) (lf 8412670160794827784246) (lf 69823350956087) (lf 69823350956087)) (node (lf 193520556818464) (lf 8781316788803793485836) (lf 193520556818464) (lf 193520556818464)) (node (lf 3326231) (lf 828759099599880230) (lf 3326231) (lf 3326231)))) (node (node (node (lf 221195) (lf 3391829) (lf 8191264204709729747014) (lf 221195)) (node (lf 90067113590792198824411146) (lf 98963563118616) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15369543875) (lf 1117009263874179144) (lf 15369543875) (lf 15369543875)) (node (lf 9076870067985174806694) (lf 6272631656766815633428) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1812111379) (lf 94560952975371) (lf 1812111379) (lf 1812111379)) (node (lf 106114751783085) (lf 837764093523214380) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040730831) (lf 1103463281961631756) (lf 16040730831) (lf 16040730831)) (node (lf 679987) (lf 8191102048734865047574) (lf 679987) (lf 679987))) (node (node (lf 10403094669) (lf 837769595309211702) (lf 10403094669) (lf 10403094669)) (node (lf 9076653868811560468630) (lf 864790089333997620) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711950549) (lf 1103490772168654896) (lf 16711950549) (lf 16711950549)) (node (lf 1153061708850118846) (lf 7231916398394055458848) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 12013854883) (lf 1026937269984591883) (lf 12013854883) (lf 12013854883)) (node (lf 140200686117039) (lf 9371972910223507357750) (lf 140200686117039) (lf 140200686117039)) (node (lf 6778806339) (lf 8191048000041778364428) (lf 6778806339) (lf 6778806339)) (node (lf 3211559) (lf 8560181054193896308774) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138821) (lf 3359031) (lf 7453376415266868084784) (lf 1138821)) (node (lf 12148121765) (lf 1144034160575987723) (lf 12148121765) (lf 12148121765)) (node (lf 175926222913568) (lf 8412697184591615311930) (lf 175926222913568) (lf 175926222913568)) (node (lf 6778560549) (lf 8781415867995595816972) (lf 6778560549) (lf 6778560549))) (node (node (lf 385041) (lf 3539297) (lf 385041) (lf 385041)) (node (lf 97318390292645) (lf 125351037042712) (lf 97318390292645) (lf 97318390292645)) (node (lf 4899528773) (lf 981901274516242516) (lf 4899528773) (lf 4899528773)) (node (lf 16040878251) (lf 891813891221798932) (lf 16040878251) (lf 16040878251))) (node (node (lf 46732801122309) (lf 139647037456408) (lf 46732801122309) (lf 46732801122309)) (node (lf 12550824099) (lf 1035922479140896812) (lf 12550824099) (lf 12550824099)) (node (lf 6107603027) (lf 1103472078725873686) (lf 6107603027) (lf 6107603027)) (node (lf 8121147447) (lf 8191246163922941165590) (lf 8121147447) (lf 8121147447))) (node (node (lf 4228112407) (lf 954865384644313146) (lf 4228112407) (lf 4228112407)) (node (lf 105016045559979) (lf 1008905280094470196) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332690034767) (lf 1103512763743715396) (lf 53332690034767) (lf 53332690034767)) (node (lf 3449251) (lf 8560181050895361425440) (lf 3449251) (lf 3449251)))) (node (node (node (lf 106501) (lf 3440961) (lf 999907981276201030) (lf 106501)) (node (lf 1324114369164140578) (lf 1144039658134208523) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 141300197630113) (lf 1116998268757803072) (lf 141300197630113) (lf 141300197630113)) (node (lf 61029808365607) (lf 8191264172823892541452) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1695883) (lf 3391859) (lf 1695883) (lf 1695883)) (node (lf 3154468903) (lf 1117018059967332376) (lf 3154468903) (lf 3154468903)) (node (lf 1663171) (lf 9371954915616207143002) (lf 1663171) (lf 1663171)) (node (lf 69826438291503) (lf 8560199058696801173524) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1252030385236410391) (lf 94567329038380) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 9002857884217955877012) (lf 8412724198492798189612) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 186922681647124) (lf 1103503965234642976) (lf 186922681647124) (lf 186922681647124)) (node (lf 206716307161192) (lf 828755800259641370) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 53330676293663) (lf 981890277923356683) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953559221) (lf 9371783759039157452854) (lf 12953559221) (lf 12953559221)) (node (lf 140202833862815) (lf 6051198665889813790732) (lf 140202833862815) (lf 140202833862815)) (node (lf 3211535) (lf 891813892295540772) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1237127) (lf 3162443) (lf 8560226103384309628990) (lf 1237127)) (node (lf 15637880999) (lf 864785690750451736) (lf 15637880999) (lf 15637880999)) (node (lf 13624729795) (lf 8486529200181396406336) (lf 13624729795) (lf 13624729795)) (node (lf 131407143526599) (lf 7674539170375017906196) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 3288604689) (lf 3408255) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 6863008545114027376684) (lf 1450033) (lf 1450033)) (node (lf 6376005711) (lf 1117015860944175200) (lf 6376005711) (lf 6376005711)) (node (lf 7584210993) (lf 7305631311597431685142) (lf 7584210993) (lf 7584210993))) (node (node (lf 10671579283) (lf 981883680853491723) (lf 10671579283) (lf 10671579283)) (node (lf 135802102669463) (lf 819754093060210740) (lf 135802102669463) (lf 135802102669463)) (node (lf 1630359) (lf 1103490771497566246) (lf 1630359) (lf 1630359)) (node (lf 1720444884563640382) (lf 7453376403172240179226) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1008911880453079184) (lf 126452897726536) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 69823216672815) (lf 9371900852629469298742) (lf 69823216672815) (lf 69823216672815)) (node (lf 17248821471) (lf 6493929530858903093260) (lf 17248821471) (lf 17248821471)) (node (lf 3244315) (lf 891813892429758502) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1269899) (lf 3539285) (lf 8560289158177139441734) (lf 1269899)) (node (lf 11745468587) (lf 981884780365135896) (lf 11745468587) (lf 11745468587)) (node (lf 15369543813) (lf 119854284357704) (lf 15369543813) (lf 15369543813)) (node (lf 57731273498697) (lf 8191093040436098662420) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 3422740499) (lf 102258473893899) (lf 3422740499) (lf 3422740499)) (node (lf 106114751766673) (lf 8412553061706957799468) (lf 106114751766673) (lf 106114751766673)) (node (lf 14966972615) (lf 1103478675124649996) (lf 14966972615) (lf 14966972615)) (node (lf 2007251) (lf 7674638250666331865110) (lf 2007251) (lf 2007251))) (node (node (lf 12684894357) (lf 954863185621057590) (lf 12684894357) (lf 12684894357)) (node (lf 12953526455) (lf 864790092018352180) (lf 12953526455) (lf 12953526455)) (node (lf 52232909905947) (lf 1103512762401538096) (lf 52232909905947) (lf 52232909905947)) (node (lf 17249067233) (lf 891813892027105312) (lf 17249067233) (lf 17249067233))) (node (node (lf 8338730055520019054755) (lf 116557293158484) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 140200551866551) (lf 1116992771199991862) (lf 140200551866551) (lf 140200551866551)) (node (lf 1876195) (lf 7305631306099873546252) (lf 1876195) (lf 1876195)) (node (lf 3326247) (lf 891813892698193962) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 155653) (lf 3309867) (lf 7674737340853250474026) (lf 155653)) (node (lf 55528894341157) (lf 1008926169741606923) (lf 55528894341157) (lf 55528894341157)) (node (lf 7084410014100092207262) (lf 8412580091001303466042) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15504007331) (lf 7453223273088327909388) (lf 15504007331) (lf 15504007331))) (node (node (lf 1206973497100812292) (lf 3539291) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12550791339) (lf 864793387331960856) (lf 12550791339) (lf 12550791339)) (node (lf 56630151028807) (lf 123152819290184) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129454227529) (lf 7674593213570546450452) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 14161191059) (lf 119855827861528) (lf 14161191059) (lf 14161191059)) (node (lf 3959857203) (lf 864785691287486508) (lf 3959857203) (lf 3959857203)) (node (lf 62128917192783) (lf 1103503963892465676) (lf 62128917192783) (lf 62128917192783)) (node (lf 1859795) (lf 1044936278686892054) (lf 1859795) (lf 1859795))) (node (node (lf 103364831690892) (lf 1026920777309929483) (lf 103364831690892) (lf 103364831690892)) (node (lf 16711622837) (lf 98963563282484) (lf 16711622837) (lf 16711622837)) (node (lf 1558295504352788506) (lf 134704134553680) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1157564758855778496) (lf 1071957877122252832) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 1204359) (lf 3391803) (lf 891817192172601406) (lf 1204359)) (node (lf 15369281669) (lf 123154362925152) (lf 15369281669) (lf 15369281669)) (node (lf 106115691389089) (lf 1026922977138868282) (lf 106115691389089) (lf 106115691389089)) (node (lf 128108474179749) (lf 882806691430170636) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 385055) (lf 3457383) (lf 385055) (lf 385055)) (node (lf 103915460010125) (lf 1026937269984591896) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436416069) (lf 1026937270790029396) (lf 5436416069) (lf 5436416069)) (node (lf 15973564586) (lf 7305766418486741418004) (lf 15973564586) (lf 15973564586))) (node (node (lf 117110136283283) (lf 864785690750451723) (lf 117110136283283) (lf 117110136283283)) (node (lf 169328347856932) (lf 8265096202707324796972) (lf 169328347856932) (lf 169328347856932)) (node (lf 1745107) (lf 1103490770423824406) (lf 1745107) (lf 1745107)) (node (lf 16712130791) (lf 8560226081394077073430) (lf 16712130791) (lf 16712130791))) (node (node (lf 12819112095) (lf 1035930175722176523) (lf 12819112095) (lf 12819112095)) (node (lf 105015911211163) (lf 1035926877858742324) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825364451359) (lf 1103512763877933126) (lf 69825364451359) (lf 69825364451359)) (node (lf 3211529) (lf 8560289137286418513952) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483134469) (lf 3195205) (lf 999913478834339920) (lf 2483134469)) (node (lf 15503515811) (lf 1117019159478976523) (lf 15503515811) (lf 15503515811)) (node (lf 9445602264933327044768) (lf 9371900858127027437632) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 108203214782563847118798918) (lf 6051207677487115059220) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1695903) (lf 3408249) (lf 1695903) (lf 1695903)) (node (lf 7449600047) (lf 6715425585324827770924) (lf 7449600047) (lf 7449600047)) (node (lf 14027415693) (lf 1035947768579670106) (lf 14027415693) (lf 14027415693)) (node (lf 13503584176538181550126) (lf 8781695095570539806740) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 18143619768341) (lf 819754097288069172) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638307581975) (lf 1026915280557473836) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295916693) (lf 1103486373316771876) (lf 14295916693) (lf 14295916693)) (node (lf 17249018089) (lf 7305703371390492999706) (lf 17249018089) (lf 17249018089))) (node (node (lf 10625756950164884619280) (lf 105560632983563) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1548461) (lf 9150449851752004452406) (lf 1548461) (lf 1548461)) (node (lf 17114587343) (lf 7010429357724455305228) (lf 17114587343) (lf 17114587343)) (node (lf 3195157) (lf 7674728330355460833316) (lf 3195157) (lf 3195157)))) (node (node (node (lf 145137145610244) (lf 3490127) (lf 8560181070686570725444) (lf 145137145610244)) (node (lf 101166882275492) (lf 1026915279751708696) (lf 101166882275492) (lf 101166882275492)) (node (lf 1613893) (lf 9150620994035402981440) (lf 1613893) (lf 1613893)) (node (lf 131407143297191) (lf 828750302298767380) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14026940557) (lf 100064618266635) (lf 14026940557) (lf 14026940557)) (node (lf 62126769446929) (lf 8264961094718503436332) (lf 62126769446929) (lf 62126769446929)) (node (lf 6375989319) (lf 1117018059967430756) (lf 6375989319) (lf 6375989319)) (node (lf 7584161841) (lf 6493992586751244533782) (lf 7584161841) (lf 7584161841))) (node (node (lf 14698373275) (lf 1035926877187244043) (lf 14698373275) (lf 14698373275)) (node (lf 135802505322663) (lf 9371765743541136310324) (lf 135802505322663) (lf 135802505322663)) (node (lf 14966907031) (lf 134702523826218) (lf 14966907031) (lf 14966907031)) (node (lf 141304358887647) (lf 828753601639006240) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 3422871587) (lf 9329049672) (lf 3422871587) (lf 3422871587)) (node (lf 106115691405495) (lf 9371927874227233570870) (lf 106115691405495) (lf 106115691405495)) (node (lf 17248821457) (lf 6051225687487578062860) (lf 17248821457) (lf 17248821457)) (node (lf 3244321) (lf 1071957877524906022) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 286731) (lf 3260721) (lf 891813893100847152) (lf 286731)) (node (lf 10773348927598900822020) (lf 1035947767908483083) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 9371810785588483047582) (lf 1035930175722291258) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7047258211) (lf 7010510422517748121612) (lf 7047258211) (lf 7047258211))) (node (node (lf 11611021453) (lf 3318163) (lf 11611021453) (lf 11611021453)) (node (lf 26941055131685) (lf 954868679756480536) (lf 26941055131685) (lf 26941055131685)) (node (lf 1468229558850879559) (lf 1144039658134208584) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 13282196226605860044872) (lf 828755799856988180) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 12013756563) (lf 125353386082328) (lf 12013756563) (lf 12013756563)) (node (lf 12282405043) (lf 8486367059599694495788) (lf 12282405043) (lf 12282405043)) (node (lf 12396716465226540187664) (lf 1103478675661520916) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2040053) (lf 8191210135125922136086) (lf 2040053) (lf 2040053))) (node (node (lf 2214846491) (lf 100063074762763) (lf 2214846491) (lf 2214846491)) (node (lf 34638576050203) (lf 954862084565925940) (lf 34638576050203) (lf 34638576050203)) (node (lf 120410684874907) (lf 1103489673596534846) (lf 120410684874907) (lf 120410684874907)) (node (lf 3219847) (lf 7305793446681575456800) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335435) (lf 3162431) (lf 909834889216999492) (lf 1335435)) (node (lf 125906229436549) (lf 1035953265466703883) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197744801) (lf 9150620990736868098106) (lf 141300197744801) (lf 141300197744801)) (node (lf 1099004218327990436) (lf 1044936278015803404) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1187979) (lf 3244399) (lf 1187979) (lf 1187979)) (node (lf 846771849111306380) (lf 1026940568519524376) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1663051) (lf 9150621005030519259220) (lf 1663051) (lf 1663051)) (node (lf 925741) (lf 8191237155624174780436) (lf 925741) (lf 925741))) (node (node (lf 117110136283269) (lf 981879282806915083) (lf 117110136283269) (lf 117110136283269)) (node (lf 101716973740197) (lf 9371900847131911159852) (lf 101716973740197) (lf 101716973740197)) (node (lf 1794259) (lf 134702523695130) (lf 1794259) (lf 1794259)) (node (lf 2089207) (lf 828750302701420570) (lf 2089207) (lf 2089207))) (node (node (lf 14966579355) (lf 1116994971229945914) (lf 14966579355) (lf 14966579355)) (node (lf 855787295844155546) (lf 1144013269855240244) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15101321435) (lf 1103509466014089296) (lf 15101321435) (lf 15101321435)) (node (lf 3326217) (lf 828755800930730020) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000375941) (lf 3211591) (lf 7305793463174249873470) (lf 10000375941)) (node (lf 127005875298467) (lf 136347495825419) (lf 127005875298467) (lf 127005875298467)) (node (lf 5033730115) (lf 981890279399964736) (lf 5033730115) (lf 5033730115)) (node (lf 128108608643271) (lf 7231799298206673846292) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 139277) (lf 3506553) (lf 139277) (lf 139277)) (node (lf 16040468655) (lf 8043591158634331406380) (lf 16040468655) (lf 16040468655)) (node (lf 114362766885004) (lf 1144034160576168026) (lf 114362766885004) (lf 114362766885004)) (node (lf 17114718415) (lf 8191048005539336503318) (lf 17114718415) (lf 17114718415))) (node (node (lf 1261025489527685140) (lf 864790088797028363) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 101717107957927) (lf 9150620983040286703660) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827027) (lf 1103496268921569316) (lf 1827027) (lf 1827027)) (node (lf 2105589) (lf 909828290133966874) (lf 2105589) (lf 2105589))) (node (node (lf 12953329823) (lf 116557292929096) (lf 12953329823) (lf 12953329823)) (node (lf 69823350956091) (lf 100063074910262) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332689952801) (lf 7674512144379207122956) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227927) (lf 8560181053094384680996) (lf 3227927) (lf 3227927)))) (node (node (node (lf 145140366901264) (lf 3293521) (lf 8560226106682844512324) (lf 145140366901264)) (node (lf 127555698294950) (lf 954862082686615576) (lf 127555698294950) (lf 127555698294950)) (node (lf 11953940559313576148996) (lf 1026937269984591944) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8781695141208057757862) (lf 8191075026037589147668) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 936845490254913676) (lf 136348502523915) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 11216124835161333678096) (lf 9150404810258172526636) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14027448523) (lf 1144040757645934694) (lf 14027448523) (lf 14027448523)) (node (lf 974899) (lf 828753600967917590) (lf 974899) (lf 974899))) (node (node (lf 10805797013) (lf 1116991672695062580) (lf 10805797013) (lf 10805797013)) (node (lf 9076653869361651925142) (lf 8412553066105004310580) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843413) (lf 1103509463463952426) (lf 1843413) (lf 1843413)) (node (lf 140204310388927) (lf 8560036935707285307424) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12013838499) (lf 981901276059746388) (lf 12013838499) (lf 12013838499)) (node (lf 106115691372719) (lf 8486529194683838267446) (lf 106115691372719) (lf 106115691372719)) (node (lf 1153045214564843680) (lf 7010456379322219577356) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3195173) (lf 7453376409769309945894) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548899) (lf 3424565) (lf 7305766433879904206896) (lf 548899)) (node (lf 99517413499043) (lf 119856096477274) (lf 99517413499043) (lf 99517413499043)) (node (lf 175926223028272) (lf 8412670162993851039802) (lf 175926223028272) (lf 175926223028272)) (node (lf 7047258181) (lf 7453250294686092181516) (lf 7047258181) (lf 7047258181))) (node (node (lf 1417357) (lf 3440993) (lf 1417357) (lf 1417357)) (node (lf 3020251173) (lf 105560632983576) (lf 3020251173) (lf 3020251173)) (node (lf 15503843527) (lf 136347495825480) (lf 15503843527) (lf 15503843527)) (node (lf 16712016101) (lf 7674638249566820237332) (lf 16712016101) (lf 16712016101))) (node (node (lf 46732801122323) (lf 7516389387) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550856883) (lf 954857684640268332) (lf 12550856883) (lf 12550856883)) (node (lf 15101206673) (lf 1103503964429336596) (lf 15101206673) (lf 15101206673)) (node (lf 2023543) (lf 8560172038198548529174) (lf 2023543) (lf 2023543))) (node (node (lf 2080595991) (lf 1144014369366392843) (lf 2080595991) (lf 2080595991)) (node (lf 1414162721943142426) (lf 9371927873127721943092) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 120410617757850) (lf 1103496271069052996) (lf 120410617757850) (lf 120410617757850)) (node (lf 3293443) (lf 7453376406470775062560) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597603) (lf 3350935) (lf 1071964475802632260) (lf 1597603)) (node (lf 56628540203047) (lf 1117018060974129252) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115288670369) (lf 1026926274868215872) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029942616103) (lf 7453376395475658784780) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1695889) (lf 3342703) (lf 1695889) (lf 1695889)) (node (lf 3288719399) (lf 123152819290136) (lf 3288719399) (lf 3288719399)) (node (lf 14698537163) (lf 8412724223781565628506) (lf 14698537163) (lf 14698537163)) (node (lf 62129856897103) (lf 8560181044298291658772) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10256632915856673923090) (lf 1026915282369413164) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 101716973625493) (lf 981879284283686956) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698569875) (lf 134702523744288) (lf 14698569875) (lf 14698569875)) (node (lf 2023607) (lf 828753601236353050) (lf 2023607) (lf 2023607))) (node (node (lf 8191210140627843104918) (lf 105557948629003) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12685107381) (lf 8412553067204515938358) (lf 12685107381) (lf 12685107381)) (node (lf 17114603743) (lf 5534689831825006821388) (lf 17114603743) (lf 17114603743)) (node (lf 3260685) (lf 7010555471708161441828) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221666949) (lf 3342663) (lf 7674737351848366751806) (lf 13221666949)) (node (lf 15637733541) (lf 810742494416699416) (lf 15637733541) (lf 15637733541)) (node (lf 13624713411) (lf 8486511185782886891584) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777063) (lf 8559964871516177481748) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 270353) (lf 3416479) (lf 270353) (lf 270353)) (node (lf 12819226791) (lf 810742498443296812) (lf 12819226791) (lf 12819226791)) (node (lf 1695823) (lf 9371972933313251541088) (lf 1695823) (lf 1695823)) (node (lf 1144045712428351662) (lf 828750302432985110) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10404224882845061103626) (lf 954862086109429812) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 135802505339063) (lf 9372062976718496792620) (lf 135802505339063) (lf 135802505339063)) (node (lf 2023647) (lf 1103478676869480486) (lf 2023647) (lf 2023647)) (node (lf 2089087) (lf 7305793443383040573466) (lf 2089087) (lf 2089087))) (node (node (lf 15100813457) (lf 125353386082376) (lf 15100813457) (lf 15100813457)) (node (lf 69823216705591) (lf 8486457137089800208438) (lf 69823216705591) (lf 69823216705591)) (node (lf 1585320401457250336) (lf 5903633720499123699724) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3408153) (lf 7305703377987562766374) (lf 3408153) (lf 3408153)))) (node (node (node (lf 352267) (lf 3424597) (lf 8560199086184591867974) (lf 352267)) (node (lf 10994466657705893576714) (lf 837769590141796376) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 125908377182403) (lf 1144030862041055304) (lf 125908377182403) (lf 125908377182403)) (node (lf 1908841) (lf 6493992585651732906004) (lf 1908841) (lf 1908841))) (node (node (lf 3422724115) (lf 98965106622488) (lf 3422724115) (lf 3422724115)) (node (lf 12953460911) (lf 7822257251347178405932) (lf 12953460911) (lf 12953460911)) (node (lf 13893198023) (lf 1103464381473275916) (lf 13893198023) (lf 13893198023)) (node (lf 1666396739890462770) (lf 6494019608349008805910) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12684845205) (lf 837769590141796363) (lf 12684845205) (lf 12684845205)) (node (lf 106115288719541) (lf 8043645206227906461748) (lf 106115288719541) (lf 106115288719541)) (node (lf 16644833492) (lf 1103496269726875696) (lf 16644833492) (lf 16644833492)) (node (lf 1153061708849987774) (lf 7305703374689027883040) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 15235080355) (lf 1026937272601968724) (lf 15235080355) (lf 15235080355)) (node (lf 140200686117023) (lf 1035927977370370102) (lf 140200686117023) (lf 140200686117023)) (node (lf 6913024067) (lf 8781343810401557757964) (lf 6913024067) (lf 6913024067)) (node (lf 3227943) (lf 8560226090190170095654) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204357) (lf 3408183) (lf 7674737344151785357360) (lf 1204357)) (node (lf 11611185285) (lf 1144034161448697946) (lf 11611185285) (lf 11611185285)) (node (lf 106115691421881) (lf 981886980865081402) (lf 106115691421881) (lf 106115691421881)) (node (lf 13134550210374361710628) (lf 828759097855049740) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 647185) (lf 3391845) (lf 647185) (lf 647185)) (node (lf 97318390292621) (lf 126450682888216) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729796874311) (lf 9371927890719907987540) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040681643) (lf 909828289731313684) (lf 16040681643) (lf 16040681643))) (node (node (lf 10182836929063844724740) (lf 810742494416699403) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12550824083) (lf 94565516771372) (lf 12550824083) (lf 12550824083)) (node (lf 5704933443) (lf 1103473178237517846) (lf 5704933443) (lf 5704933443)) (node (lf 8523800679) (lf 8560181045397803286550) (lf 8523800679) (lf 8523800679))) (node (node (lf 6375596055) (lf 954865381221548043) (lf 6375596055) (lf 6375596055)) (node (lf 105016045559963) (lf 8486529193584326639668) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825498701915) (lf 1103492972668338246) (lf 69825498701915) (lf 69825498701915)) (node (lf 3514795) (lf 7674755349754201849888) (lf 3514795) (lf 3514795)))) (node (node (node (lf 172037) (lf 3506497) (lf 1044943977549987910) (lf 172037)) (node (lf 1324114369164197927) (lf 126452897808486) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 7121298999747529801888) (lf 1144019866924679232) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 56631493189671) (lf 8560199054298754662412) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1302663) (lf 3424627) (lf 1302663) (lf 1302663)) (node (lf 4228243499) (lf 1144039658134208536) (lf 4228243499) (lf 4228243499)) (node (lf 1794251) (lf 8486529214475047567450) (lf 1794251) (lf 1794251)) (node (lf 13503584177088541540398) (lf 8191291198819703324692) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 1252030385236402194) (lf 1116987274648551468) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 9002857885867424645268) (lf 1008900882047959084) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1531270608053633044) (lf 1103509462792863776) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 25233924214) (lf 7010528444612839030810) (lf 25233924214) (lf 25233924214))) (node (node (lf 35736342700049) (lf 1008911876090232843) (lf 35736342700049) (lf 35736342700049)) (node (lf 12953559213) (lf 864791188845625398) (lf 12953559213) (lf 12953559213)) (node (lf 14967070927) (lf 6124985642184786214924) (lf 14967070927) (lf 14967070927)) (node (lf 3244303) (lf 936849888569327652) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1368199) (lf 3195211) (lf 8781587032269226901566) (lf 1368199)) (node (lf 12416589989) (lf 94562832187416) (lf 12416589989) (lf 12416589989)) (node (lf 14161600707) (lf 1026926275673751616) (lf 14161600707) (lf 14161600707)) (node (lf 131407143526567) (lf 8191048004439824875540) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 5436088337) (lf 3441023) (lf 5436088337) (lf 5436088337)) (node (lf 35737416622125) (lf 7084369473998944649260) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449747535) (lf 1144037459111051360) (lf 7449747535) (lf 7449747535)) (node (lf 62129856913489) (lf 7674566193072293806102) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12550660251) (lf 981883684142137396) (lf 12550660251) (lf 12550660251)) (node (lf 105015642841255) (lf 7822239241346715402292) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023575) (lf 1103496269055787046) (lf 2023575) (lf 2023575)) (node (lf 1720444884563509310) (lf 8560199061995336056858) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1335331) (lf 126450682888203) (lf 1335331) (lf 1335331)) (node (lf 69823216672799) (lf 8265123229802647207990) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101321377) (lf 828744804203675660) (lf 15101321377) (lf 15101321377)) (node (lf 3277083) (lf 909828290939273254) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1400971) (lf 3359067) (lf 8191291228506517274698) (lf 1400971)) (node (lf 102815948431523) (lf 1008906378532012056) (lf 102815948431523) (lf 102815948431523)) (node (lf 125908377182341) (lf 1117012562409111624) (lf 125908377182341) (lf 125908377182341)) (node (lf 66528037642343) (lf 6494001592850987663380) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5570224147) (lf 105562176487448) (lf 5570224147) (lf 5570224147)) (node (lf 12953460881) (lf 8486340038001930223660) (lf 12953460881) (lf 12953460881)) (node (lf 16040714439) (lf 134702523580428) (lf 16040714439) (lf 16040714439)) (node (lf 2007219) (lf 882806692101259286) (lf 2007219) (lf 2007219))) (node (node (lf 12684894349) (lf 954863182198259723) (lf 12684894349) (lf 12684894349)) (node (lf 136902151184567) (lf 9371810779537410097204) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232909840411) (lf 134702926594110) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249067201) (lf 909828290536620064) (lf 17249067201) (lf 17249067201))) (node (node (lf 1351717) (lf 116555749425163) (lf 1351717) (lf 1351717)) (node (lf 140200551866543) (lf 1144014369366868022) (lf 140200551866543) (lf 140200551866543)) (node (lf 15369789635) (lf 7674566187574735667212) (lf 15369789635) (lf 15369789635)) (node (lf 3162411) (lf 909828291207708714) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 286725) (lf 3178801) (lf 8560181056392919564330) (lf 286725)) (node (lf 55528894275589) (lf 1026940568519524363) (lf 55528894275589) (lf 55528894275589)) (node (lf 9371810785588751548590) (lf 864793390553235514) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1859779) (lf 8560027917512914272268) (lf 1859779) (lf 1859779))) (node (node (lf 9887652990688889487364) (lf 3162463) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12550758563) (lf 1026922976333217816) (lf 12550758563) (lf 12550758563)) (node (lf 1468216364308684866) (lf 1035953265466703944) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 66527500738633) (lf 8191102047635353419796) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10403111059) (lf 119852807421963) (lf 10403111059) (lf 10403111059)) (node (lf 3959873587) (lf 7822284272944942678060) (lf 3959873587) (lf 3959873587)) (node (lf 62128917192777) (lf 1103509461450686476) (lf 62128917192777) (lf 62128917192777)) (node (lf 1859763) (lf 1071957876451164182) (lf 1859763) (lf 1859763))) (node (node (lf 103364428988556) (lf 1035927978913873974) (lf 103364428988556) (lf 103364428988556)) (node (lf 16711688377) (lf 1116991671688036404) (lf 16711688377) (lf 16711688377)) (node (lf 12765570287405265141786) (lf 134705074077790) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3162371) (lf 7305766425083811184672) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335431) (lf 3440955) (lf 909831590682116158) (lf 1335431)) (node (lf 99517413499013) (lf 123152819290123) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197744825) (lf 9150611983537613340730) (lf 141300197744825) (lf 141300197744825)) (node (lf 1099005867797004484) (lf 891813890684928012) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 647199) (lf 3228009) (lf 647199) (lf 647199)) (node (lf 846773498580123812) (lf 116555749425176) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 7047028805) (lf 9150611997831264501844) (lf 7047028805) (lf 7047028805)) (node (lf 15168258218) (lf 7674701299961603538964) (lf 15168258218) (lf 15168258218))) (node (node (lf 12147925125) (lf 94567060275244) (lf 12147925125) (lf 12147925125)) (node (lf 169328347856916) (lf 8412670155297269645356) (lf 169328347856916) (lf 169328347856916)) (node (lf 14698586323) (lf 1103496267982045206) (lf 14698586323) (lf 14698586323)) (node (lf 2040055) (lf 8560289131788860375062) (lf 2040055) (lf 2040055))) (node (node (lf 14966595743) (lf 102263641997370) (lf 14966595743) (lf 14966595743)) (node (lf 102816351084699) (lf 9150620987438333214772) (lf 102816351084699) (lf 102816351084699)) (node (lf 12913153249393756454942) (lf 1103496271471706186) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3227913) (lf 8781695102167609573408) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630618117) (lf 3227973) (lf 1044949475108126800) (lf 4630618117)) (node (lf 12282355879) (lf 1117019160754192486) (lf 12282355879) (lf 12282355879)) (node (lf 9445602263833815416992) (lf 8265123235300205346880) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 108203214782563847118798886) (lf 6124994653782087483412) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1695919) (lf 3424633) (lf 1695919) (lf 1695919)) (node (lf 11879702699) (lf 7084360466799689891884) (lf 11879702699) (lf 11879702699)) (node (lf 13624713357) (lf 9150621008329054142554) (lf 13624713357) (lf 13624713357)) (node (lf 17114718439) (lf 6272586621870053474326) (lf 17114718439) (lf 17114718439))) (node (node (lf 1677910037) (lf 819754091852234763) (lf 1677910037) (lf 1677910037)) (node (lf 11437512784544503578662) (lf 9150611975841031946284) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 117112149942421) (lf 1103489671851704356) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249018041) (lf 7453277323980437848090) (lf 17249018041) (lf 17249018041))) (node (node (lf 10625756967207516225552) (lf 105562445316160) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1564735) (lf 9371810780636921724982) (lf 1564735) (lf 1564735)) (node (lf 17114587295) (lf 7231790286609372577804) (lf 17114587295) (lf 17114587295)) (node (lf 3227925) (lf 7453376408669798318116) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1188989885655154692) (lf 3178833) (lf 7674755369545411149892) (lf 1188989885655154692)) (node (lf 1044936280432230564) (lf 94565516541976) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 46734143692867) (lf 1116998268758130752) (lf 46734143692867) (lf 46734143692867)) (node (lf 135805189808295) (lf 7231844334202947633172) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11879587985) (lf 116557292929035) (lf 11879587985) (lf 11879587985)) (node (lf 11215908654132681342992) (lf 8412535047308448284716) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449731143) (lf 1144039658134306916) (lf 7449731143) (lf 7449731143)) (node (lf 7583965233) (lf 7305649325995941199894) (lf 7583965233) (lf 7583965233))) (node (node (lf 120409073901723) (lf 98965107114036) (lf 120409073901723) (lf 120409073901723)) (node (lf 135802505322647) (lf 7084387492795500675124) (lf 135802505322647) (lf 135802505322647)) (node (lf 16577716375) (lf 1103489672254357546) (lf 16577716375) (lf 16577716375)) (node (lf 141304358887615) (lf 7231871362397781671968) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 6644097059) (lf 136348502523976) (lf 6644097059) (lf 6644097059)) (node (lf 106115691405487) (lf 8412724203990356328502) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101206689) (lf 6125012663782550487052) (lf 15101206689) (lf 15101206689)) (node (lf 3277089) (lf 7305766428382346068006) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 548875) (lf 3309873) (lf 909828291610361904) (lf 548875)) (node (lf 11611185315) (lf 1035947770391609434) (lf 11611185315) (lf 11611185315)) (node (lf 9371806279240076607646) (lf 102262098165818) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 57731139264549) (lf 7305658327697637818380) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 11610988677) (lf 3342687) (lf 11610988677) (lf 11610988677)) (node (lf 26941055131661) (lf 981890277923356696) (lf 26941055131661) (lf 26941055131661)) (node (lf 1468229558850871362) (lf 126451354222664) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 136904835916005) (lf 7453250299084138692628) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14161240211) (lf 126452897726488) (lf 14161240211) (lf 14161240211)) (node (lf 12550840499) (lf 864785693971841068) (lf 12550840499) (lf 12550840499)) (node (lf 12396716473473078771728) (lf 1103489670777962516) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2007269) (lf 7305793441184017317910) (lf 2007269) (lf 2007269))) (node (node (lf 2214846487) (lf 100064887177270) (lf 2214846487) (lf 2214846487)) (node (lf 1414164371814629418) (lf 9371900851529957670964) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122060489244874) (lf 1103490773108179006) (lf 122060489244874) (lf 122060489244874)) (node (lf 3227907) (lf 7674728328156437577760) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597579) (lf 3244351) (lf 936856486981271620) (lf 1597579)) (node (lf 8412526040113556504708) (lf 1035953267949748324) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115557171377) (lf 1116994970223247418) (lf 106115557171377) (lf 106115557171377)) (node (lf 1099005867796758692) (lf 1071957875780075532) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 1187975) (lf 3260783) (lf 1187975) (lf 1187975)) (node (lf 846773498580074636) (lf 1035947767908483096) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1486230763019452426) (lf 1117009263874408532) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 827437) (lf 7453376399873705295892) (lf 827437) (lf 827437))) (node (node (lf 954862087049461892) (lf 981879286095626284) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101716973740181) (lf 8265123224305089069100) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728707) (lf 1103472079396962336) (lf 1728707) (lf 1728707)) (node (lf 17114783927) (lf 7453205266386399789082) (lf 17114783927) (lf 17114783927))) (node (node (lf 12819095703) (lf 1144016568994218042) (lf 12819095703) (lf 12819095703)) (node (lf 846779546229620890) (lf 837769591081353270) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123710025195727) (lf 1103512764549021776) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178765) (lf 7453250307880231714852) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074117765) (lf 3227975) (lf 7674728344649111994430) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 136348770959472) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5033746499) (lf 9150566950839874437184) (lf 5033746499) (lf 5033746499)) (node (lf 128108608643239) (lf 7305586274501646270484) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 2214731789) (lf 3539321) (lf 2214731789) (lf 2214731789)) (node (lf 11745452199) (lf 8264952087519248678956) (lf 11745452199) (lf 11745452199)) (node (lf 13960298636) (lf 9372063002007264231514) (lf 13960298636) (lf 13960298636)) (node (lf 17114718383) (lf 6051252714582900473878) (lf 17114718383) (lf 17114718383))) (node (node (lf 1269787) (lf 864790093830291508) (lf 1269787) (lf 1269787)) (node (lf 101717107957911) (lf 9371981911925203976236) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728711) (lf 1103503965503078436) (lf 1728711) (lf 1728711)) (node (lf 2105533) (lf 936849887898239002) (lf 2105533) (lf 2105533))) (node (node (lf 15100813471) (lf 119855827861576) (lf 15100813471) (lf 15100813471)) (node (lf 35738356211759) (lf 1116992771199664182) (lf 35738356211759) (lf 35738356211759)) (node (lf 193520556818512) (lf 8191020978444014092300) (lf 193520556818512) (lf 193520556818512)) (node (lf 3277079) (lf 8191291207615796346916) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1138699) (lf 3342673) (lf 8560289157077627813956) (lf 1138699)) (node (lf 127555698294948) (lf 1026919677798285336) (lf 127555698294948) (lf 127555698294948)) (node (lf 11953940565910847266820) (lf 1035944469373550664) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 9076843046387410583718) (lf 8560009907512451268628) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1204243) (lf 139647037456395) (lf 1204243) (lf 1204243)) (node (lf 11216124835161333661712) (lf 9371765739143089799212) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14027448519) (lf 9372063008604333998182) (lf 14027448519) (lf 14027448519)) (node (lf 811091) (lf 7305658333195195957270) (lf 811091) (lf 811091))) (node (node (lf 10805797005) (lf 1144013270459334708) (lf 10805797005) (lf 10805797005)) (node (lf 9076626847213796245654) (lf 837768494254080052) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2040021) (lf 134702523875376) (lf 2040021) (lf 2040021)) (node (lf 140203773386943) (lf 828755800662294560) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 15235063971) (lf 981901273039798283) (lf 15235063971) (lf 15235063971)) (node (lf 106115691372703) (lf 1026920778115612726) (lf 106115691372703) (lf 106115691372703)) (node (lf 1859683) (lf 7305604284502109274124) (lf 1859683) (lf 1859683)) (node (lf 3227941) (lf 7674737338654227218470) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 9518817198302440800260) (lf 3506485) (lf 7674728336952530599984) (lf 9518817198302440800260)) (node (lf 125905692565667) (lf 1117012563415990362) (lf 125905692565667) (lf 125905692565667)) (node (lf 175926223028256) (lf 954865383100809274) (lf 175926223028256) (lf 175926223028256)) (node (lf 7047258149) (lf 7674611223571009454092) (lf 7047258149) (lf 7047258149))) (node (node (lf 139275) (lf 3490145) (lf 139275) (lf 139275)) (node (lf 26941055082509) (lf 1144019866924613656) (lf 26941055082509) (lf 26941055082509)) (node (lf 1035941177349128326) (lf 139646433361992) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136355080093924) (lf 8560081965106489327636) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 46730922074117) (lf 9329049624) (lf 46730922074117) (lf 46730922074117)) (node (lf 12282388643) (lf 981879282807144492) (lf 12282388643) (lf 12282388643)) (node (lf 123159329751184) (lf 1103509461987557396) (lf 123159329751184) (lf 123159329751184)) (node (lf 8523817079) (lf 7453376400973216923670) (lf 8523817079) (lf 8523817079))) (node (node (lf 4228112411) (lf 864793387331960843) (lf 4228112411) (lf 4228112411)) (node (lf 11584834533905444192282) (lf 8412724202890844700724) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 999919527894007962) (lf 1103503967650562116) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3318163) (lf 7674737335355692335136) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7158066364012550996100) (lf 3375425) (lf 909835988728627270) (lf 7158066364012550996100)) (node (lf 1324087980348203042) (lf 1117018059967332363) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 141300197695665) (lf 1035933474257174592) (lf 141300197695665) (lf 141300197695665)) (node (lf 57731273252903) (lf 7674737324360576057356) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1302667) (lf 3482023) (lf 1302667) (lf 1302667)) (node (lf 4228259887) (lf 1035953265466703896) (lf 4228259887) (lf 4228259887)) (node (lf 1695947) (lf 8486511200076538052698) (lf 1695947) (lf 1695947)) (node (lf 69826572574767) (lf 7674755343157132083220) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1252017190694215698) (lf 1035922479140667403) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 9002857885867424759972) (lf 9150566939844758159404) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1744981) (lf 1103490771094913056) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 7453232287984164061210) (lf 2039929) (lf 2039929))) (node (node (lf 1318945) (lf 954868683179196480) (lf 1318945) (lf 1318945)) (node (lf 12685107373) (lf 837769593765707830) (lf 12685107373) (lf 12685107373)) (node (lf 15101321375) (lf 5682263784414951669772) (lf 15101321375) (lf 15101321375)) (node (lf 3293453) (lf 8560081973902582349860) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221798021) (lf 3424585) (lf 8560181067388035842110) (lf 13221798021)) (node (lf 12416589991) (lf 819749693805658136) (lf 12416589991) (lf 12416589991)) (node (lf 14161584323) (lf 1008911877164236864) (lf 14161584323) (lf 14161584323)) (node (lf 135805324288199) (lf 828747003763834900) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 401425) (lf 3359103) (lf 401425) (lf 401425)) (node (lf 16040452263) (lf 9150395803058917769260) (lf 16040452263) (lf 16040452263)) (node (lf 5436465227) (lf 1035951067114553440) (lf 5436465227) (lf 5436465227)) (node (lf 7584211049) (lf 7010483406417541988374) (lf 7584211049) (lf 7584211049))) (node (node (lf 10404368998033136959498) (lf 954862082686615563) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 101717107859607) (lf 6863008549512073887796) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826967) (lf 134702523793446) (lf 1826967) (lf 1826967)) (node (lf 69826438225983) (lf 7674728324857902694426) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 15101075617) (lf 125351037042699) (lf 15101075617) (lf 15101075617)) (node (lf 69823216705583) (lf 954863184077553718) (lf 69823216705583) (lf 69823216705583)) (node (lf 193520556703776) (lf 6051207673089068548108) (lf 193520556703776) (lf 193520556703776)) (node (lf 3162395) (lf 855785095410728998) (lf 3162395) (lf 3162395)))) (node (node (node (lf 614411) (lf 3473749) (lf 8191291226307494019142) (lf 614411)) (node (lf 10994520702000933650442) (lf 864791188308672536) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 15369674949) (lf 1026940568519524424) (lf 15369674949) (lf 15369674949)) (node (lf 62129454243941) (lf 7305649324896429572116) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5570207763) (lf 100064618266648) (lf 5570207763) (lf 5570207763)) (node (lf 12953460909) (lf 8043618180232095678508) (lf 12953460909) (lf 12953460909)) (node (lf 14966972619) (lf 1103472078054785036) (lf 14966972619) (lf 14966972619)) (node (lf 2023669) (lf 7305676347593705472022) (lf 2023669) (lf 2023669))) (node (node (lf 12684845197) (lf 864791188308672523) (lf 12684845197) (lf 12684845197)) (node (lf 12416639157) (lf 8412580087702768582708) (lf 12416639157) (lf 12416639157)) (node (lf 1794139) (lf 1103503966308384816) (lf 1794139) (lf 1794139)) (node (lf 1148553160883421374) (lf 7674638256163890004000) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 12013887651) (lf 1035944471588290644) (lf 12013887651) (lf 12013887651)) (node (lf 105015911309487) (lf 9150620988537844842550) (lf 105015911309487) (lf 105015911309487)) (node (lf 6913024035) (lf 6272613637970259607564) (lf 6913024035) (lf 6913024035)) (node (lf 3260711) (lf 828759099868315690) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 8191246178216592326704) (lf 1335429)) (node (lf 15369347237) (lf 1026943869403299936) (lf 15369347237) (lf 15369347237)) (node (lf 106115691421873) (lf 9371927876426256826426) (lf 106115691421873) (lf 106115691421873)) (node (lf 128108474425541) (lf 7010555458514021908492) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 253963) (lf 3457381) (lf 253963) (lf 253963)) (node (lf 103915460059301) (lf 7516782616) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436416071) (lf 8412724220483030745172) (lf 5436416071) (lf 5436416071)) (node (lf 15235375275) (lf 936849887495585812) (lf 15235375275) (lf 15235375275))) (node (node (lf 10182981044251920580612) (lf 810742500255236140) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 6863008549520194945170) (lf 1116987273641525292) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5704933395) (lf 1103478675795738646) (lf 5704933395) (lf 5704933395)) (node (lf 8523800631) (lf 7674755344256643710998) (lf 8523800631) (lf 8523800631))) (node (node (lf 6375858207) (lf 981886979388424203) (lf 6375858207) (lf 6375858207)) (node (lf 103916399648939) (lf 1026919678603984948) (lf 103916399648939) (lf 103916399648939)) (node (lf 69825498701903) (lf 1103496271203270726) (lf 69825498701903) (lf 69825498701903)) (node (lf 3547567) (lf 8560199065293870940192) (lf 3547567) (lf 3547567)))) (node (node (node (lf 303109) (lf 3522881) (lf 1071965575314260038) (lf 303109)) (node (lf 10847144912193109418018) (lf 126451354222603) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 9445602264933595545776) (lf 8412670166292385923136) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 65428391780423) (lf 8781559983183671934988) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1433735) (lf 3506547) (lf 1433735) (lf 1433735)) (node (lf 7449468971) (lf 126451354222616) (lf 7449468971) (lf 7449468971)) (node (lf 14698537163) (lf 1026940569324912730) (lf 14698537163) (lf 14698537163)) (node (lf 13503521126143398363182) (lf 8560226080294565445652) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 12282159251) (lf 1116987273641295883) (lf 12282159251) (lf 12282159251)) (node (lf 1499191) (lf 9150593961442522431532) (lf 1499191) (lf 1499191)) (node (lf 1531270608053633044) (lf 1103473179177041956) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 25233924200) (lf 7453250302382673575962) (lf 25233924200) (lf 25233924200))) (node (node (lf 53330676293657) (lf 1026926274868150283) (lf 53330676293657) (lf 53330676293657)) (node (lf 1581245) (lf 7822284278442500816950) (lf 1581245) (lf 1581245)) (node (lf 17114587355) (lf 6272559594774731063308) (lf 17114587355) (lf 17114587355)) (node (lf 3260687) (lf 1044936279626416164) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1630343) (lf 3244363) (lf 7453376426261984362564) (lf 1630343)) (node (lf 15637815461) (lf 954857684640038936) (lf 15637815461) (lf 15637815461)) (node (lf 15235342531) (lf 9150611986836148224064) (lf 15235342531) (lf 15235342531)) (node (lf 127008828350631) (lf 6051252713483388846100) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 5436219409) (lf 3506559) (lf 5436219409) (lf 5436219409)) (node (lf 62126769446959) (lf 819749695013699628) (lf 62126769446959) (lf 62126769446959)) (node (lf 5302214727) (lf 1035953266137808996) (lf 5302214727) (lf 5302214727)) (node (lf 62129856913457) (lf 8191075027137100775446) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14698143899) (lf 1026919677798285323) (lf 14698143899) (lf 14698143899)) (node (lf 105015642841239) (lf 8412535051706494795828) (lf 105015642841239) (lf 105015642841239)) (node (lf 14967005383) (lf 1103503965637296166) (lf 14967005383) (lf 14967005383)) (node (lf 1720444884026638398) (lf 8560226083593100328986) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 2617548835) (lf 126453166161992) (lf 2617548835) (lf 2617548835)) (node (lf 96111964126363120197550110) (lf 8412697182392592056374) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 141302345490641) (lf 7305586270103599759372) (lf 141302345490641) (lf 141302345490641)) (node (lf 3326235) (lf 936849888703545382) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1663115) (lf 3391835) (lf 8560226109981379395658) (lf 1663115)) (node (lf 11611234467) (lf 1026920777309929496) (lf 11611234467) (lf 11611234467)) (node (lf 1026937276495052932) (lf 1144034160575987784) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 62129454243913) (lf 828753600833699860) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10134659219) (lf 105557411430411) (lf 10134659219) (lf 10134659219)) (node (lf 864788446912544912) (lf 837764096207568940) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16040845519) (lf 1103489670241091596) (lf 16040845519) (lf 16040845519)) (node (lf 2023651) (lf 891813891356016662) (lf 2023651) (lf 2023651))) (node (node (lf 12684796045) (lf 981884780365135883) (lf 12684796045) (lf 12684796045)) (node (lf 16711622839) (lf 981883680853655604) (lf 16711622839) (lf 16711622839)) (node (lf 1558297154224275530) (lf 134703329247300) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 17249018081) (lf 936849888300892192) (lf 17249018081) (lf 17249018081))) (node (node (lf 29140078338083) (lf 1117009264881107028) (lf 29140078338083) (lf 29140078338083)) (node (lf 140200551866527) (lf 9372062982216054931510) (lf 140200551866527) (lf 140200551866527)) (node (lf 15369789603) (lf 6272631652368769122316) (lf 15369789603) (lf 15369789603)) (node (lf 3195179) (lf 936849888971980842) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 548869) (lf 3211569) (lf 8781695107665167712298) (lf 548869)) (node (lf 10773132750418740527108) (lf 1026940571136852058) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 9371810785588751548574) (lf 9150449853951027707962) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1859747) (lf 8781388846397831544844) (lf 1859747) (lf 1859747))) (node (node (lf 11611021453) (lf 3211615) (lf 11611021453) (lf 11611021453)) (node (lf 6862972516324592599178) (lf 102262098051096) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12027736546106405347394) (lf 125351842578504) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 66528037642313) (lf 8560036929110215540756) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 12013723795) (lf 123154362794008) (lf 12013723795) (lf 12013723795)) (node (lf 3959840803) (lf 8043645201829859950636) (lf 3959840803) (lf 3959840803)) (node (lf 53331750363153) (lf 1103512759985618956) (lf 53331750363153) (lf 53331750363153)) (node (lf 1728691) (lf 7305766419586253045782) (lf 1728691) (lf 1728691))) (node (node (lf 103364831641740) (lf 1035927976698888203) (lf 103364831641740) (lf 103364831641740)) (node (lf 1116998273120780468) (lf 1144013269854912564) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 122610245066907) (lf 134705745166440) (lf 122610245066907) (lf 122610245066907)) (node (lf 3187075) (lf 7674701306558673305632) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597575) (lf 3506491) (lf 1044939579503476798) (lf 1597575)) (node (lf 125906229502117) (lf 123154631360608) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115691323553) (lf 9371972912422530613306) (lf 106115691323553) (lf 106115691323553)) (node (lf 1099005867797004452) (lf 909828289194442764) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 647215) (lf 3309929) (lf 647215) (lf 647215)) (node (lf 792728653582860428) (lf 1144030862041055256) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7047094345) (lf 9371972926716181774420) (lf 7047094345) (lf 7047094345)) (node (lf 130857051963562) (lf 7305793440084505690132) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 14295408773) (lf 94567328710700) (lf 14295408773) (lf 14295408773)) (node (lf 1387137825643986964) (lf 954857686519414828) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14295916739) (lf 1103503964563554326) (lf 14295916739) (lf 14295916739)) (node (lf 16712130743) (lf 8781695096670051434518) (lf 16712130743) (lf 16712130743))) (node (node (lf 10671579287) (lf 102262098051083) (lf 10671579287) (lf 10671579287)) (node (lf 855787295844221098) (lf 9371981916323250487348) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 12913288357932668928030) (lf 1103509465611436106) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3260681) (lf 828753601907441700) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2483200005) (lf 3293509) (lf 1044957171689521246) (lf 2483200005)) (node (lf 15503581351) (lf 1144040757645852683) (lf 15503581351) (lf 15503581351)) (node (lf 1597507) (lf 8412697187890150195264) (lf 1597507) (lf 1597507)) (node (lf 108203214755541699262988326) (lf 6493929535256949604372) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 7600842271574581133446) (lf 3449251) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702695) (lf 810742495758942252) (lf 11879702695) (lf 11879702695)) (node (lf 14027366541) (lf 9371981937213971415130) (lf 14027366541) (lf 14027366541)) (node (lf 16040911055) (lf 7305604289999667413014) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214797335) (lf 837768495797583924) (lf 2214797335) (lf 2214797335)) (node (lf 11437512784544503578646) (lf 9371972904725949218860) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14295802005) (lf 1103490771363348516) (lf 14295802005) (lf 14295802005)) (node (lf 16712016057) (lf 882806692369694746) (lf 16712016057) (lf 16712016057))) (node (node (lf 87046201075363972919787536) (lf 1116998269764829248) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 35738356244535) (lf 1026920777310076982) (lf 35738356244535) (lf 35738356244535)) (node (lf 9371954918371161129118) (lf 7305577262904345001996) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3162391) (lf 7674737337554715590692) (lf 3162391) (lf 3162391)))) (node (node (node (lf 145140366835716) (lf 3211601) (lf 8560199085085080240196) (lf 145140366835716)) (node (lf 127555161342116) (lf 1116987273641295896) (lf 127555161342116) (lf 127555161342116)) (node (lf 55531042054213) (lf 1144019866925006912) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870068535266394310) (lf 7305631310497920057364) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14027071633) (lf 119855827861515) (lf 14027071633) (lf 14027071633)) (node (lf 11216124835161333678124) (lf 8486322023603420708908) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 7449862223) (lf 9372063007504822370404) (lf 7449862223) (lf 7449862223)) (node (lf 62129454063665) (lf 7674584207470803320854) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 120409073868947) (lf 98963563118603) (lf 120409073868947) (lf 120409073868947)) (node (lf 7010591510958326464662) (lf 837768491569725492) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577519767) (lf 1103490771766001706) (lf 16577519767) (lf 16577519767)) (node (lf 141304358756543) (lf 7305658338692754096160) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 11208532131) (lf 136348770959432) (lf 11208532131) (lf 11208532131)) (node (lf 106115691405471) (lf 1008906379606097974) (lf 106115691405471) (lf 106115691405471)) (node (lf 17248821409) (lf 6272586616372495335436) (lf 17248821409) (lf 17248821409)) (node (lf 3326241) (lf 7305793449980110340134) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 286739) (lf 3375413) (lf 936849889374634032) (lf 286739)) (node (lf 12148056227) (lf 119855828041818) (lf 12148056227) (lf 12148056227)) (node (lf 1581121) (lf 1116994970222919738) (lf 1581121) (lf 1581121)) (node (lf 6778806341) (lf 7453232280287582666764) (lf 6778806341) (lf 6778806341))) (node (node (lf 1155205) (lf 3375457) (lf 1155205) (lf 1155205)) (node (lf 3288703019) (lf 1008911876090232856) (lf 3288703019) (lf 3288703019)) (node (lf 13893165251) (lf 1117019159478976584) (lf 13893165251) (lf 13893165251)) (node (lf 15638257893) (lf 7305703368091958116372) (lf 15638257893) (lf 15638257893))) (node (node (lf 7748434236364146507923) (lf 126450682494987) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170915) (lf 9150449846254446313516) (lf 12148170915) (lf 12148170915)) (node (lf 101553901350691461298454544) (lf 1103490770289606676) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007253) (lf 7674728322658879438870) (lf 2007253) (lf 2007253))) (node (node (lf 4228128799) (lf 1116992772206690358) (lf 4228128799) (lf 4228128799)) (node (lf 1414164371814629402) (lf 8412697181293080428596) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122060489244826) (lf 1103509464806129726) (lf 122060489244826) (lf 122060489244826)) (node (lf 3252619) (lf 8191237162221244547104) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335443) (lf 3309887) (lf 999906881764573252) (lf 1335443)) (node (lf 1368103) (lf 125351842578443) (lf 1368103) (lf 1368103)) (node (lf 106115557171361) (lf 1144016568390123578) (lf 106115557171361) (lf 106115557171361)) (node (lf 1892455) (lf 7453340366678639755276) (lf 1892455) (lf 1892455))) (node (node (lf 1302673) (lf 3285391) (lf 1302673) (lf 1302673)) (node (lf 1433647) (lf 119854284357656) (lf 1433647) (lf 1433647)) (node (lf 1486237360290619402) (lf 1144030862041284692) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1957999) (lf 7674737328758622568468) (lf 1957999) (lf 1957999))) (node (node (lf 30238247673875) (lf 1008900880973791243) (lf 30238247673875) (lf 30238247673875)) (node (lf 103916265447589) (lf 8412697176895033917484) (lf 103916265447589) (lf 103916265447589)) (node (lf 1728659) (lf 1103473178908606496) (lf 1728659) (lf 1728659)) (node (lf 2023655) (lf 7453223280784909303834) (lf 2023655) (lf 2023655))) (node (node (lf 14966579351) (lf 1144016568389681163) (lf 14966579351) (lf 14966579351)) (node (lf 855786745484361882) (lf 7822257256844736544822) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 140202833862875) (lf 1103509466953613406) (lf 140202833862875) (lf 140202833862875)) (node (lf 3195149) (lf 8560054952304818077732) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221601413) (lf 3260743) (lf 8560172060188781084734) (lf 13221601413)) (node (lf 11879637157) (lf 139646433361931) (lf 11879637157) (lf 11879637157)) (node (lf 5570617411) (lf 9371927879724791709760) (lf 5570617411) (lf 5570617411)) (node (lf 135805726957799) (lf 7674521155976508391444) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 3288473613) (lf 3187075) (lf 3288473613) (lf 3288473613)) (node (lf 12819226795) (lf 8412526040109193527340) (lf 12819226795) (lf 12819226795)) (node (lf 13557596300) (lf 1026943867859796064) (lf 13557596300) (lf 13557596300)) (node (lf 140203773452495) (lf 6125039690877872898070) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 50031738740763) (lf 98965106786356) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015777091751) (lf 1116987273641852972) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728663) (lf 1103509463061299236) (lf 1728663) (lf 1728663)) (node (lf 2007229) (lf 7453340374375221149722) (lf 2007229) (lf 2007229))) (node (node (lf 123708011454623) (lf 119852807815179) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738356211743) (lf 1144014369366540342) (lf 35738356211743) (lf 35738356211743)) (node (lf 1585320401457250336) (lf 8559955859918876213260) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3293463) (lf 828755801064947750) (lf 3293463) (lf 3293463)))) (node (node (node (lf 106507) (lf 3375445) (lf 7674755370644922777670) (lf 106507)) (node (lf 1400875) (lf 1035926877187244056) (lf 1400875) (lf 1400875)) (node (lf 14295802051) (lf 116555749425224) (lf 14295802051) (lf 14295802051)) (node (lf 9076870068535266164902) (lf 6125057704176870785044) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1543675923) (lf 94567060045848) (lf 1543675923) (lf 1543675923)) (node (lf 11879702701) (lf 7084387488397454164012) (lf 11879702701) (lf 11879702701)) (node (lf 14966989007) (lf 1144050653250650224) (lf 14966989007) (lf 14966989007)) (node (lf 811059) (lf 7674593214670058078230) (lf 811059) (lf 811059))) (node (node (lf 12684894363) (lf 1144013269854748683) (lf 12684894363) (lf 12684894363)) (node (lf 9076653869361651826838) (lf 9371783757939645825076) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2040033) (lf 1103489672657010736) (lf 2040033) (lf 2040033)) (node (lf 1153061708850118878) (lf 7305676353091263610912) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 11476983971) (lf 1008922873824018516) (lf 11476983971) (lf 11476983971)) (node (lf 140200686117047) (lf 9150611981338590085174) (lf 140200686117047) (lf 140200686117047)) (node (lf 6913040483) (lf 7453178237092054122508) (lf 6913040483) (lf 6913040483)) (node (lf 3162407) (lf 8191246172719034187814) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1106053) (lf 3522869) (lf 8191237171017337569328) (lf 1106053)) (node (lf 125906229436579) (lf 1144034161180262490) (lf 125906229436579) (lf 125906229436579)) (node (lf 1441187619047604256) (lf 9371900854828492554298) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 57731139018789) (lf 8560054939110678544396) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 253969) (lf 3514795) (lf 253969) (lf 253969)) (node (lf 3288703013) (lf 123151745351704) (lf 3288703013) (lf 3288703013)) (node (lf 44535120453701) (lf 1144050653250650184) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040878283) (lf 882806691967041556) (lf 16040878283) (lf 16040878283))) (node (node (lf 46732801155093) (lf 136348502523928) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282388627) (lf 1026915279751938092) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 1103469879702585366) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 7674737329858134196246) (lf 8121147495) (lf 8121147495))) (node (node (lf 6375596059) (lf 102263641669690) (lf 6375596059) (lf 6375596059)) (node (lf 105016045559987) (lf 8486511179185817124916) (lf 105016045559987) (lf 105016045559987)) (node (lf 1826911) (lf 1103509465208782916) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 8191246169420499304480) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3408193) (lf 936857586492899398) (lf 1089541)) (node (lf 1324114368627269666) (lf 1117018061242564708) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 141300197695649) (lf 105560633049152) (lf 141300197695649) (lf 141300197695649)) (node (lf 61029808365639) (lf 8560181039900245147660) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1433739) (lf 3359091) (lf 1433739) (lf 1433739)) (node (lf 7449485359) (lf 125351842578456) (lf 7449485359) (lf 7449485359)) (node (lf 14698504387) (lf 1008926170815397978) (lf 14698504387) (lf 14698504387)) (node (lf 69826438291535) (lf 8191264177221939052564) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1252030384833749010) (lf 94565516541963) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 9002857885867424759956) (lf 9371927868729675431980) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 186922681647172) (lf 1103496268653133856) (lf 186922681647172) (lf 186922681647172)) (node (lf 206716307161192) (lf 6494019610548032061466) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 35736342749209) (lf 954868679756480523) (lf 35736342749209) (lf 35736342749209)) (node (lf 1548475) (lf 9150422830154240180278) (lf 1548475) (lf 1548475)) (node (lf 140202833862863) (lf 5903624713299868942348) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162383) (lf 882806693040783396) (lf 3162383) (lf 3162383)))) (node (node (node (lf 882795696851353733) (lf 3457353) (lf 8191291221909447508030) (lf 882795696851353733)) (node (lf 15637815463) (lf 837764092583575576) (lf 15637815463) (lf 15637815463)) (node (lf 15235326147) (lf 9371954901322555981888) (lf 15235326147) (lf 15235326147)) (node (lf 128108608413863) (lf 7453178241490100633620) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 663569) (lf 3383707) (lf 663569) (lf 663569)) (node (lf 16040583343) (lf 9371756731943835041836) (lf 16040583343) (lf 16040583343)) (node (lf 5436465223) (lf 9150621011627589025888) (lf 5436465223) (lf 5436465223)) (node (lf 7584211025) (lf 7231844335302459260950) (lf 7584211025) (lf 7584211025))) (node (node (lf 85232590957989897410068490) (lf 981883683873701940) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 135802102669479) (lf 7084369478396991160372) (lf 135802102669479) (lf 135802102669479)) (node (lf 2023623) (lf 1103489671985922086) (lf 2023623) (lf 2023623)) (node (lf 1720444884563640414) (lf 8560172040397571784730) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 123708011454609) (lf 125353654517832) (lf 123708011454609) (lf 123708011454609)) (node (lf 69823216705567) (lf 9150539923744552026166) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101321425) (lf 6272568601973985820684) (lf 15101321425) (lf 15101321425)) (node (lf 3195163) (lf 882806693175001126) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1155211) (lf 3490133) (lf 8560226107782356140102) (lf 1155211)) (node (lf 102816082665643) (lf 954863182198259736) (lf 102816082665643) (lf 102816082665643)) (node (lf 14295801989) (lf 1035947767908483144) (lf 14295801989) (lf 14295801989)) (node (lf 66527500755045) (lf 7674584206371291693076) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1812127763) (lf 102263641554968) (lf 1812127763) (lf 1812127763)) (node (lf 11879686289) (lf 8264979109117012951084) (lf 11879686289) (lf 11879686289)) (node (lf 16040714443) (lf 1103473177566429196) (lf 16040714443) (lf 16040714443)) (node (lf 2007267) (lf 7305703369191469744150) (lf 2007267) (lf 2007267))) (node (node (lf 10805747853) (lf 100064618414134) (lf 10805747853) (lf 10805747853)) (node (lf 136901614297269) (lf 8486367063997741006900) (lf 136901614297269) (lf 136901614297269)) (node (lf 52232909905995) (lf 1103509463866605616) (lf 52232909905995) (lf 52232909905995)) (node (lf 17249067257) (lf 882806692772347936) (lf 17249067257) (lf 17249067257))) (node (node (lf 15235113123) (lf 1035944469373550603) (lf 15235113123) (lf 15235113123)) (node (lf 105015911309471) (lf 9371981917422762115126) (lf 105015911309471) (lf 105015911309471)) (node (lf 15504023779) (lf 828750301761896460) (lf 15504023779) (lf 15504023779)) (node (lf 3309863) (lf 8560081977201117233194) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597573) (lf 3522871) (lf 8560181059691454447664) (lf 1597573)) (node (lf 12148056197) (lf 1035951068658057312) (lf 12148056197) (lf 12148056197)) (node (lf 106115691421857) (lf 8412724206189379584058) (lf 106115691421857) (lf 106115691421857)) (node (lf 128108474425509) (lf 7674638245168773726220) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 385035) (lf 3359079) (lf 385035) (lf 385035)) (node (lf 95119232770189) (lf 139646433034264) (lf 95119232770189) (lf 95119232770189)) (node (lf 7047028807) (lf 1008922872280514644) (lf 7047028807) (lf 7047028807)) (node (lf 15973761226) (lf 999900282278887444) (lf 15973761226) (lf 15973761226))) (node (node (lf 12147925139) (lf 819749693805658123) (lf 12147925139) (lf 12147925139)) (node (lf 1482805) (lf 1144008871808401452) (lf 1482805) (lf 1482805)) (node (lf 6107586627) (lf 134702523662358) (lf 6107586627) (lf 6107586627)) (node (lf 7986798647) (lf 8560199059796312801302) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805829787) (lf 981886982677020730) (lf 10805829787) (lf 10805829787)) (node (lf 105015911276715) (lf 9150611980239078457396) (lf 105015911276715) (lf 105015911276715)) (node (lf 69825498701855) (lf 1103503967784779846) (lf 69825498701855) (lf 69825498701855)) (node (lf 3383707) (lf 8191291205416773091360) (lf 3383707) (lf 3383707)))) (node (node (node (lf 565253) (lf 3547567) (lf 936859785516154954) (lf 565253)) (node (lf 11745419427) (lf 126453166243942) (lf 11745419427) (lf 11745419427)) (node (lf 9445602264933595545760) (lf 954868681635692608) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 61029808136231) (lf 8781695091172493295628) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695879) (lf 3252619) (lf 1695879) (lf 1695879)) (node (lf 4228243495) (lf 136347495825432) (lf 4228243495) (lf 4228243495)) (node (lf 14698504387) (lf 9150612001129799385178) (lf 14698504387) (lf 14698504387)) (node (lf 13503584177088541343790) (lf 8781587009179482718228) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 12282224791) (lf 1116987274916986924) (lf 12282224791) (lf 12282224791)) (node (lf 34638307680279) (lf 9371954890327439704108) (lf 34638307680279) (lf 34638307680279)) (node (lf 186922681532436) (lf 1103478676735262756) (lf 186922681532436) (lf 186922681532436)) (node (lf 16712130793) (lf 7674611231267590848538) (lf 16712130793) (lf 16712130793))) (node (node (lf 53330676293649) (lf 1035933476472012864) (lf 53330676293649) (lf 53330676293649)) (node (lf 12685058221) (lf 8412580088802280210486) (lf 12685058221) (lf 12685058221)) (node (lf 14967070879) (lf 6493920523659648335884) (lf 14967070879) (lf 14967070879)) (node (lf 3293455) (lf 7305766427282834440228) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4899151877) (lf 3260747) (lf 7674737355146901635140) (lf 4899151877)) (node (lf 15637880997) (lf 981879282806915096) (lf 15637880997) (lf 15637880997)) (node (lf 15235375299) (lf 9371972915721065496640) (lf 15235375299) (lf 15235375299)) (node (lf 135805726941383) (lf 6125039689778361270292) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 10805715085) (lf 3539327) (lf 10805715085) (lf 10805715085)) (node (lf 35737416605713) (lf 7822239236948668891180) (lf 35737416605713) (lf 35737416605713)) (node (lf 6375989323) (lf 9150621013826612281444) (lf 6375989323) (lf 6375989323)) (node (lf 62129856716849) (lf 8560009908611962896406) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12550627475) (lf 1026919680415924276) (lf 12550627475) (lf 12550627475)) (node (lf 100617327796375) (lf 8486322028001467220020) (lf 100617327796375) (lf 100617327796375)) (node (lf 14161600663) (lf 1103509463195516966) (lf 14161600663) (lf 14161600663)) (node (lf 141304358953183) (lf 7305649331493499338784) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 2885984291) (lf 9060614216) (lf 2885984291) (lf 2885984291)) (node (lf 96114251527134608588390430) (lf 8486484158687564480566) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123710025113761) (lf 7453160222693544607756) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178785) (lf 999900283486847014) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1155085) (lf 3440987) (lf 8560289163674697580624) (lf 1155085)) (node (lf 12550774955) (lf 100063074762776) (lf 12550774955) (lf 12550774955)) (node (lf 1630279) (lf 1026943867054456904) (lf 1630279) (lf 1630279)) (node (lf 66527500755017) (lf 7010510426915794632724) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10403094675) (lf 9060286488) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 9150422824656682041388) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 1103490769752735756) (lf 1712209) (lf 1712209)) (node (lf 2023635) (lf 936849887629803542) (lf 2023635) (lf 2023635))) (node (node (lf 87971266199692) (lf 1008906381149601846) (lf 87971266199692) (lf 87971266199692)) (node (lf 12953526453) (lf 1026919677798449204) (lf 12953526453) (lf 12953526453)) (node (lf 1558297154224275482) (lf 134703463465030) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 17249018049) (lf 999900283084193824) (lf 17249018049) (lf 17249018049))) (node (node (lf 55528894275619) (lf 1144030862645379156) (lf 55528894275619) (lf 55528894275619)) (node (lf 140200551833775) (lf 864793387868880954) (lf 140200551833775) (lf 140200551833775)) (node (lf 1892579) (lf 828752500785184780) (lf 1892579) (lf 1892579)) (node (lf 3244331) (lf 999900283755282474) (lf 3244331) (lf 3244331)))))))
set_option maxRecDepth 524288 in
private def p43296 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a48b0c4ef018d02168b08084a4470bcc0635221893a487e36f850aa43b01cc8b3521b90921e823cbc0750f2e47f290cc7d71095470e8e181c6a42f11342585165a2ca02a290ac2b92275484e074884ca423212c42dc8d110b5213603d82c5018d1ede05487b7119e1e84033800511a51eee05487b70f76233c45f87a1109a483e032920d800e1212903c0a90f6e1eec46788bf0f4221349038484a4170d84206520980b60b1c0635203832a01c49015207800e019a902c343228d480e07b834322cd480601c8084a3ff035426e91eaa3fb135422691fb893a121a8fcc8650a1547de06180af23d11f063e080a8a3eb1d541f051f381521edc46787a100cd47c62a38572a3df051c09a50b38b9642ca8f6d19510d147ae24f878ea38b051c8e2513d8f6e02a289ad13505d5234e89e82369173234c45c86f28f6b02043da87f6a3d3179428a51e7a32a20228f2c0d300d5478e01e8062a3c3051c06982b3228d477e01f84a500c9477620882eaa3b7172c2875147a2e2222c3fb8235001e00148a351718f521f3c8b85165a2ca08ea8ecc75507bd475e3e587d88f73005405487b90f11200e4458802a3ab031428a4845917e21128e9c1e90551474607e919e90a720cc4295161a2c202a28abc38b0152455c0a950b38152143c85987b6a39f46f420c51cda32e07028e5d1950f6109c60398270a3930f2c20951c791b2208e4698822a38b034c0c681c10266470e3e587e2900322bc40051c190061ed644587b4a37f1c542cd881ea37b231441c47958f2a21b23c9c88b0f2544be28c912e8f371e6c43b51bba1ae17428dcc7150e7146de46c887d91a621f2462c8c711891efe3df80a890e3234c43851b582860c92866c30306491fee3fd90cd05c9442e2098821a21620828d9c24f06d146c688e8322a35f0c0c19151ad835210328d5c7152353205c41f88cd0e75469e18283d3071d235646b88d522414696181838f1042235c4608738a34713c406351a189fa171a8cfc059035a0d440a05191860646428cec273233702a43dc87fca333233c3fd47f3917e1fca8cbc7e3232b22fc3d25193828e07028b3c0a922ce04ea8c8c32321ea0e3a8c7c8d710414636191918ba23a1ce28c4c7fd100e0ba28c3c03b00c5447e88f87388f5f23443d75137a26e0ba28c2c07303c245dc13991838fe2460646887fca2cb45943f9517f83aa11128b0c7b7119e1eb23f7c0cf052a0ba23cbc8530f2b02a43cb87c08f0f1fbc3fb87870f2a1e844289160a2fb1eec054478f81521edc3dd87870f1e1e844269161a2c2019a8bdc8bf109945e63fb888b10a145de0f08236a2eb1134246517381ce17940ec517180c6000c099516f81020b948b6c7af100f2344403516b80fa45a627580c6a2c7458c05447cb917e1f2a8b3c7cb22cb22fc3dd51638f7a4304099480d8f2a20328b0c007090d1f1e46787c6a2bf00f406981472267018c05491330f41457645787daa28345043f7515b832604ca8acc8cf0fdd1f5e46887d69093233c42451578fae1ee646887b8a2ab05543c5c7d70f16454e3dc80a8a2a3109c204514f8fbe070a8a6c0f7229702a43dd878f0f9604d28a4c0fd02811f363e688af0fe9451e099914580c6450e3e39141919e1e823e1c8d10f8544fe3ca87f6a27b1fdc05487950f7d05a603c8168a277078411a4169820a05a289cc2e5226f02a489ac8052267233c3db50dba11e1cda849c07902d1101e38a9092880b101c0608404903f141434390da8f3b1e7440f50f5a1ea2082898c1f103e61c22871c3bd21c544be29c912d90ee1cec3cdc79b119544ae3cf9102a2531c54890879f8f3e2352893c08909a1449638b867f0e6d448e43b83030f36205419251218e2a1d6a875d0eb1041447e192911d918620464698810a237230c39d51178e22445a3ccc8c50f3220e4209479f8f3e230439d511985b2104a88bc30b066d44560888324a2271bc419251118e2a1cea887c1ed006944360de85d0a2171e7c41a510990e614e2883c8950f3620ec20a51058a3215fa881c71d0eb544060de8414a1ff20d440cc8d7103143f62e690fb90e2234c44850f9837a298a409c813082a1e6441c50f791aa43d646b880ea1e70c0419248bb91761bca439c8c710e543c63908770a1df042c38450ed90de21ee46b887aa1d7235c46050e98f3220741a350e7918e204a872c08903a6060a871c1d10112060a870c6f72139437e1678286a1bb12ec26450db8e6e43662e690d7918a231c44946258e1a189286ac7770e91434e38e83d1068943460f581e907590a760f4829d050d433e2b1855d021d43364678804a1970ed41d6482b919e20aa864c77b218f0eec3a850c580ba1cbc24a50c3909e430645787cca17f125432586550e1142f61d9830d066942ee05c80bf006907b60f581ed0e1142e63a38572910b233c44245df8bbe42de2778514a16b039417e50b3919e2192858c2cb0da542be2f48750a15b17743a850ab89da42a602e84510929429e2768514a14b06942ef84ef0b8d428e1158217006942861e18750a13f1be484ec3bd0ea1426e0f782869137234c44d50998e0e1bfc0d381a906d5425e3319080a12b040c0868180a1271ce4848c759211f2304846c8d711a9422e38c873aa113149c2948034a10f1cec842c6eb0645420e18283c7071942060f782cd0499) (q (ReplayFast.packedGroup 6 0x105299fc1d3039a031a99ec12906714cee38690a0a6730f1420a533784fe1a82999d33314564cd63548a3ca6671c343a89331878624d43558a3ca65f0e4c4d1532d8bf2189a995c27f074d4ca61818392a64f0bd421e532590fe4c8e462873aa6430c141e98394a63f14642c151ad859e0e8c8d6531d8e561dd298dc85122f644fc8be800b046d4c6603b80df018d387e06b80cb01aa387a98bc44d093e4c562439313a436019a8b0c1a501ce4582988c8bb218604ea987c7c70f590f7615a841107b94c3601f80d5094a019a985c5ff0d3d4c2690d8064a60f041491853058b764c0e295858ca6031b6c31886bca5ff069c0a052fd8822063c8e652fb83320d0c09952f98a5616ac2c651898516077c8c452f782f2497a97ac1a303b14bce0bd8750a46b00f4033507b89de49ea838c607246941be83884d909c641ba838d07b09ae41c2978c6590cbe1c22977c7110ea14bb60bd925ea5d745dc1c592e9a5b61fc2973c2c905f94b9622e845b0e114b8e03982bb226a1f0400992e190a6121296fc0730576455a96ec3c1066944d603982bb071644d296dd18104e945068a08236886310e42188750a5b313b424a52d78a3215f296ac1dd23c6450411a52d38dfa1d22968c30b06694b3e3d092cd89b2225a965c059035a031a216c42d0ea14b2639587790b661dca963c03909464b1603292c3a396020a960c1af02814afe16582fca57b1084201514f8f8e453a95dc5f90c494abe204840b076e4aba937c2b903c201cc8be87bf0fe6200c937519b80b2466a95cc0cb0072018a95bc2bd22f94ad63bd8770a56706c420142a181c20a8417e52b1871606540a952af86260eb2956c3e7018d4aae16481b1244947fe0ef827323fe0822954c6d3254f17fc35252a588921212951c8330ff148ee0d6805924754a860e187e181061ebc3f0529fa48211f2948c4fd25214a761b2835d0e114a6e15986330dba1af294cc5f90d494a5e2ff866ca52b47b42845293a32e070a948c76d2501010e1488042a51f0c0c1c6528da35e43d41c6528b867a100a8e0c28d23814a261918811106e104a00ac13521820052151c2a30ea14a1e2128750a50b1c2c3a85283912e453a8fcc89723f14a0616b86d2a4ff00bc116527d823e083c01a527b8bae145293cc7670ea149de09a91d702a949d644586bea4bb497420152738d4a17e4303822ca4e30cf48b3526f846a09d419e926d8712100a935c38902a549a60f6822ca4cf4654033526589f642a2931c62304d54986388870b070d497e2f38750a4bb0b5c3b7525b835a452292cc6a914c5495e27d80c6a3130ac48c48272a4ab1db416b840aa4a7188c23e52518f8e456a927c389081e100a926c0052497465403152498c46491e228847c8087010c0ef91c181024704139524580e60a2c0ef87faa48720f420a524188ae11543845227832e225a910c0632286456a90bc2d70eca102a2f0c5e10ea1480e201840505ae48063bc872b0b661dba8ffc7ed0ffd47ee44a85cca3c30acc8eec0cf00860a548b751db8f5e02028d2c14722b54616399836886df48bc0ec436786ce1c041b75175832e45328aac07522a91fee15887faa2df01bc8b747b580de1ed2042c06f0109457e38c91a4a17f017485f513d81ba488246bc07523fd1e5e26e879691a306348af48cf89b2476a463c2b523b922fe03a9216917b0afc90148bb89be45d245bc05d244d22d60c691ee916706348f048b189ae47ea457c06f240122a615c918482a701c40a9427380e609ca0aac07102a9055e0388156810301bc04044ad80ea12b2257c075095d020e037808284eb01cc13a44b180ea12c2453c8c71175228646388a090ab231c42a481d918e20723c6c8bf0f19229645f88a48fdb22fc3f647c5917e1f1244bc8cf22791e16467878490b3233c454483f919e216241ec83f107920a641f8828902f20fc40b44e9912e13a244ac8971129220644b888090ef225c43b48a3916a228a42bc8b510ad227645a889c8f23235c3c8489f91ae227a419c83311652236419888c90db20cc436488b911622c2444c88b114d218e45788888fcb22bc3f2478991a21e22421c8d110851fae46887ea8de722f43794791916e1bca274c86309d100563c880148f1b1e3400a47898f1200523c2c7850029473606991cca47f0e2c0ca82bb07b9456e07b915aa46f062c91b50df80f6437a86ac70b21a90a7603d829c8bbf039c2ef46278e1a189a19cc7110671425e02d9096849b016c126428780f60a1a84dc07b2135125602e8494828301640a0462d8e1a18b2314c70d0c5118ae386862a8a931c3c2a443378e220cda19dc71106750cd638883348e931c2c3a450bd8e2242f2840c05b210148f63bc8750a4770b5c8d147fb8ff609ca8e6d1cd00c548e60d0914980b2452291bc07101e2054a91ac605006948ce3c187508f4b1e9445f880905ca1aac175518781aa461a918c05903420502917c4370ea1201e15a80d908220b923fec8070ff948b60118031092948ae0738514a277171c400c52b0b251f6e40087da905f45c4221c88b105d10ee221874d0875218641988608fab233c3ea47b58566033c89d828d0f691fde03780cf052a010c0404793802a1e4c3fb522980f206ac912519b8342031a89ad19b04e902a605486df22691ef63de80a8a44f03a427680c6a44b) (ReplayFast.packedGroup 6 0x4ede0d181d90e161c943be938f276b0edc3a85309a61212129d9c4fb0edd4ec607380df1b954eae26b849d274f4c4c245539d8aa211743b7865909290e5e21181a3067a1c049c7830d070e0e5c9ce539f8dbe46221cbc4230e024e3c1868387063648c49cf831907420e5c0d180b101be4eac9d353af8072020a9d6c57b09614eae20587770e021c1c1268259275615a4331876ea7571c1438092552753154433353a78ada1d1c1338185274b014409653a38cc609329d0c77d0ea14e7e0d180e5273b15bc0ec538f8346100c9c780b103b147b68f6850aa737492c3d8539980f60b3c063539781de03dc6da53958216424a9c9c7890f454e4602a8034a71f100c20282d70b664e363bc876ea71718043988708a7130be41dd808b05511ff615882e50ffa09c29c3c2b103be0a2c13953858dbe0baa9bec4f326f94e0e72885511c994dfe18583c1066d4cc60d483a3059e100a895c3a321bd291e873883894870f8c18983a6947b0f4c8954a218126061a505c5d113b7225446e49c190e6236a4d1c2190669243e38a912e8ebf14ac2c744b7921e282c25b8a210ebe291c2cd807500e24d9443e88910b9a28f44ed44b7896e15bc521490f896e290c998870b0ea21dfc4e0877d14421d7c523807100e64dfc4d183cb0722208c41b8415037a243a9bfc16326fd4e06167840aa6ff1d7c038807500e612ec2c985911e7a1c0c34f82d109fa1b4a9bec45909294dee04982aca6c31c143154a3d8a0a28f29aec59b0ba14d0e25d92f894570c341d644b7947a12dc3548a2a93ef21c429b44b7896e1d7c523935d11862304438887d211a4dec505934313ee17e49ad84bb0a2e4a6434f82d10da613c49b08536a6f701c403a931f0b0627dc28b9370a6f314942a4537787960e429bac5e703014dce1868338a6b71c542fc84bb0b1a4d6c34f5343a6864dc623a8548a6d71ccc2b453638e660daa9adc6af0b2e1d5a4c3c30107a20d1a4b1c3b90ea124d61dc83368a7b11d431544b7822212dc510898714164d8c4b1853d13464dac474c82521ce433229ec8e900da01c40378073076e14f44fb870f0ea228f435586a9126a4d6c515453d8ebe291c38a807100ea4c7c28c887f21ce231443983290e7214f40fd86730c2a118c3168a2aa6c7261c505811102524d8c4fb536f84fe432a4c3c4b7144204443af8a470e2a4dbc28b852513ee14e44378877211a463c465873726d6268c4c387590daa28f29b7c4b7144216ac9a7536d8bf21a7a4c3c3c50ebe291c1db816307521bec1898751130e1e041e889c0a6d71d7c523807100e60e4c8d383910606261c1e283cb12c627041b983c10f024d7e0ea843ea69b0f141d444b7a6be27dc0889357022212dc9af89f726d64d8c50585cd0b2e4d74461882310e214e4378807100e64d329b5d3630a56282a9afc4b70ebe291c9af85252686282c43e859b26cf22442e6535f896e04443af8a470e2a04a44b1873b1186232c4088895219a17344d185970b36282c992c1630b1d12de9af89f702221d7c523871500e201d425b873711862304408887d211a4c942c0875b14160f140948963219a268c1db816307520bfc1925325a6be27dc43e9343102204443af8a470b2e166c505858f0252058c4b190cd134512de9af89f7264a282c9b385970a8e19cc27f88e900da150c2c7858d01fe276c3428a2b09a212dc312804b26d317f401a53678ebe291c38a93670e754c963af8a470e2a01c403a859b264a16029b3c8c1211a1d5c36d8a3ca6cb166c2c0534380e201d428b852526854d7e27f811126c6282c9af889110e214fc9b0c46321b94d7e088936314164d849af536380e201d498f85192213442443f536182224d844d1875f148e1c5488d807100e6208c43885390de20e4a9b0c5cb036a1d7c5238715076e058c0c1804b0e7604443af8a470e2a23a403688c3118221c484685390eb6145c1e285930752040418c84b700694d7e088875f148e01c403985d10b2e166c505852b26ba230c41188710a721bc49a6c393269a163a9aec75f2222291a9acc2cf08114d5e448889310e2231429c86e90e754cd60de85d48ebf4cd45158a3d11d201b4038807500de1aac49a80930ebe282c25d9299099e37bc13e847108f2058401a475fa66a28ac3af882711022094873807100ea4d5c2c1931f0de227dc23a8549022204a49ac535b8bf2024c3a6827f0d4a0aac6f384b9045208540af8034a6b30c944b15333824e1522997c5fd0bf600d23afd3590ebe16f4505475fa6664d643af8763147a1d2c038807326ae1aac3548935145617e438486a105fe09fc997535980e201d49a88a0b26b627dc98f887f118a4d629add35114164d6c4619358a6b74d5c9998a3d0e9623a4036807100ea01cc43e85830d561aa437889351456024c1c9872b08ea17e44d1862b099e1c2418d8319045212e401a5359a6a2282c9ab93330eee290c3a6874b2116261c39693590e124d6c4d183f90eea1a641d3535b80e201cc1c986eb0e754d66038807305fe0c4c9975357a6661de45108a3d0e9a01c403a85170b0621fc43e887311221aac49a809326a6148c4fb535589fe17329a9c5390a6e0444231818709a206d427f85d4a6a314ac9a7c4bb0b194d360b189a2a69714942c653498dfe16329a3c70d0ea14d161da8750a687160c5055341a37a))) (q (ReplayFast.packedGroup 6 0x5294a5394a98e4a50baa53c8f5120e0d0448c88fb07a2440c8fdd1fb11b9529605e80bb00b601641b3872706da50bc1898408930b0d0448c87411309528e1e891031443104c4f7c83d11bd261602d838328860df447988fb11ea0c041e8871d0eb6236446f8811107a0c8ca52841291270f0c51045d382c606021a0c34106fa1c843a394430706016ca518893120e23ec47a85d311e5224e1a0874707061c84a21837d0ada528c4f7898513a225dc449894e93df016c4a989ef12f226d42e9c5d30602224444c8811107a0c8c20c94a583f60b6413354a3930a0d043908747288626fe4e888ff037a26c24c2c023002e0d041c1856d025a02ec05687210e8e510c0ec837d137e261405d80ad03b202fc02e805b0a2a528ca3b8f950c6a3e82a51c0bf015a145402e805b00b2034ca50890711c223ec47a8911037219f47f990771e463af4119848301de452a4dfc0bf015a01640138017291a11f428a948f137e52860a381491c9d26fe7c684a51f41261650f890d137e25844c289f5037a224e18081170ba60c948738892a93f3c5c24f8f22a93b5234485549b87821d42a4cc3e907621102a4bc8f3235e23da1a0c56d0681525602e805929273bf40a38f78a6c34d8419a45cf80b60164185836c86831c8486a80bf017602b401380170d221a4c28a847d291e52440da81d9290e02fc056851500ba016c02c8eff206e3f7481690dd0932272c4e8897713b227342e7871f068218ec28c88a71125524602c8eff028e3df2a47c9110d52242aa46c05d00b6522e2fb866ca91302fc0568514a90f016c02c83ef06cd483e3d3884f093a483aa42c69b0d3a199a1eec18f07b9520e8a18138a9030acc46947878f0e08daa3fc10b02020602a3ec2c1046d499e284926710d12116422885ca8f742ec24a547989f61252353c5ff0d4d51de7b3849d1ed151d606180b303b151ce36385ff0ccd482e169920aa8e303c40aa546f8e5a1dc22c3c587212551b62bd8156a3eb067416191f4a8d7064c07b813aa8d3066c3df54678a5a117c3845465815a02ac22980530069518e15c823ca8c3066409d44b389664c1293bc19301ee050c93b545f837a515e9a0873c94774b2490082d70b661de438b871928ae1004a2e8a3f1476516e36580c7267e516aa2ec6c52401075e0eb945b8a2617aaa2cc3c30306061c07f9092a8af1b145f95455a81e16cc90092f928aa1b14a235455a40213dc96482d70a264b2aa29d33f0bd5290e1d88a42a8a30ec43a8544f8e521dbaa26c7170e6d512e29194498e661c22863c781218d500637486eb28014fbe39683ef27dd511e295858d26fa15a2a22c1a32731510e1c2942ea88312ec267543f896a1332a1ec31102460ce2a1dc59b0af950e61e18093055150de04484cca86b0f4420a52a780fa01ec95354339fae12647ec54318e4650be3bf8748a85b086419d5141a282019aa15d40d27cd50a63568a36a84f0a547085423a846132a942c77f2509509603e80790b21508e05c80ab0a294f9e05c80ab00fa01dc9f3541980fa01ec94c8077005a0064a0c46f38de621dc29b54218ef61d42a0fc07d00f64a62a0ec8c310224332a0dc117282d506623e84cea82f46a4192540d877a01dc03c940ca82b1b0444587bea7f301f400c807b00564fe2a09c3d3080d3876148828b1c3950464618811235d3ece700828d1f65503e03e80790b5e1642a06c1d50305502e28c8538a81301f403c93f4a80f0ef403b8029003201e41bf93fb086e061409694058e1e1d42a01c519022e500629c93ff864a4ff640b8878a7f701dc03c8182a7f34a6411653f780ee01ec15453f58a4a164a9f9c3bd27e301dc03d82aaa7df1dec3b946498c921c229f6c3bf27d94c5e26e9316a7db086415553eb8e324faa874d0e911b54fa69f48346a7d70d1c39d93e98f3a23324b1c71112c54f9e28a84cca7cb166c2bf53e38d5e1a8a9f0c029016a05029efc79b0a714f768a18132a7b707d40fb8708a7b321f444885d0a7af01cc15887bea7ab484425853d383ba1e129e8c4e1089a18fc24653cf8c7e122a9e6c07509be225a9e4c2bf033a45f2103c1dd040d4f1e38d8758a78303949ddc1a3018d4ede072938f834a031a14cc2c50532480e0f48286a0433de4805902303460b242138402a00f10cc21190129c7f105441b88391022231484345e1a76e068c0ec93bb2782178471f872b271938fe0d19203070e4e3c1e083c5036a102c05b80bd05a60b2416783ad02d605b40af83392462087c1078219044200d48038e3f20424f1c9e493cb19ba1a1c64253cb8d0a1a0464653c9a372233441e93c90d52105463053c9882a31629e3cce10d5233aa810c7171d8640849e38739119a20f4354841518bd4f1e5a886ad19c9408638b8739080e2334358883d2042105462d50218d5a10545864ec38cf619fc33b8c869c7f40849e4871b278e1d6471f88df1d8620f420a8c38a79333bc3558b52a78f1ac467193c58d5a2d3a810ccdf0d5a2d2a803c72f0c0219a2761c67d0cf2338a71fd0211d8638fc7939007051a051453345e1870e0f0438885e091ab235446053c38a564c929e0d3b7070e0f0438881a3242e1d429dfc055253d4ef69cc80c700f20eb29ddd3b7070e4e3c0d183c10e220764901825f067205ac1d682cf247a102a9dcd34121154e3e380830d271d) (q (ReplayFast.packedGroup 6 0x9c00b8a230a8e3962511c499093a02fc056805d00b21454a828f0f120e051c8f0825f1f852876735873c927725fc49d8673094e548249dc97f127619bc5118a1d1cee02fc056805d0a2a39e483b825f1d5717e43154e79817e02b428a890700ba01642518f0d028e3e2c0bb84d094471aa45114e7780ba533ca87493b927625fa728c8c3102243ca4bfce5112fe017474c8d0f00b2393433780bb015a241c0a394f51ccd39464bf805d1ca23abc25384a300ba01647268eb10bb6399c0a38eb31d321d1c48b856b120216cc48c91b91cd7230c438853e9ca301744bf8eb10bae52224bfc0bf015a127424f897f1d7a49ec760497f8cde3944a44849d017602b402d80591c9e3a747418907028e39a40ec842306f23a941a1897e9ca3126424e8e509cb702ec0119093076e131c0c34e598d1e11f2728d51500b601642b58e591d763a147288eab0bca178c9298e6b295a130473c80d323c6238497c8eb7007a07743d194c3089a396c07b87889cb315aca8a80590b56175c7278ea924a6176c2ec8e77298639a472c80d3294203dca92d1e32a3b450c45a41e583ca078c3c855118e6e1e44460549d8f361cda337c5c90cdd449648b873b224a1cf4389890d0ce61a14a4e550b8bee189aa68c023002e04b4320c711293503e615991530f7e52043c4913f0c8218ec07c80fb046a1e44a6888c10e6e245a337d383022a016c02c95110cde54748f895252a1612648f080d329123fa478781dd028e478c47087a104c2456480a82b311a2120c11b51e1822a47c48f04e3180b63e347f49519086638c28f0c0bf015a016c28a8f8d1fd20984a8c8e3182ee405420791e11c61542e05f80ad00ba016ca8585151fda3e54130951902ee406c20791e11c693d0e02e80591e86377477b87b51de93d0e0698147116648847a1550b8ce6045405f80ad00ba016428a8f17028e542c48b5525aa2254749c195250932097c05f80ad00ba14547e355258cde04548f89383017e02b4a92951104be5472a92c5151f85548e15f9204aa43548c08a80bf015a47c4a9084992a3d548e252849f2a45547633793832a3a54842529523822a02fc056805d23e2145482f5521817e02b402e851520ed54769c180bf015a126424f951d2a3f1454835551d8cde24ee08a91f08cdf4e0c05f80ad127619bc24f951b8a2a3af2a71c811065119be9c180bf015a0174a71466b8cde1bf4335493ba70602fc056805d1276538e28a8eae927754449c184992a2a522475494e308ea24ec75fc25f1ced24ee339951700b63a0c01e8ebb00b204541598ebf2a36542c1bf893aaa37103c06a828907760b943a88809086e465473494a100c53afe02d8e83056603540ee80591c9e02eca8c8e692942063445991e3240a0cf43d08ea522b2495411b863f1d7d546605d80ad03b1545e1308e92aa2b009c00b870f0e1a11f46865513807244caa88d383017e02b4a8885151d3954469c1950f822a01742b985472a0d543677d81471eed542e86c873caa135424252849920755426814849f2061541ea449505a06e540e24c902ca4a7009c00b9252a98300342465383822a017424e9383299e53048f88e98a983127402e938300b23bf40a294c0aa033fe4146900aa9ff4e6c04154fd898a05faa7bc7c702654e0e251849d022a017402c94c1270653dc8f88f0d29f7051c7c54f53a09622f47a95383893a530402c938329f253de08a94f70ae54e0e0a48147270553e602e80591db2051473354f78e1e02ec05694f5a96a0dbaa79c0ef29e3451445a54ef8a464dc2a76c7150ead53ae25d869ea9d3024c26854e788460762a72c1dd2901538e08a8572a9bb46ec39e514d83264532a61c0bb00464ed48494a3386620ef41c3493b927625ac1018a32a95f2044191541da83a1cf2a55c70f2139435605d80ad03b2535a08ac0bb015a0d04a6a811521aa076424e8747292a530a86ac1150d26534a08ad4d5068202ec056805d00b60164a6e81d90e4a15b4a7094e329ca27444df89cb0ba222444478871211a035ca5590d5295e16f44e6940b028a045476f8ed91d9e18d49d554ab93d252ac88154e5817602b40ec94dea9c702ec05681d929be25daa70c37d294b536ca5253158026001498a54df80ba0164253849d1e36051c7cc54dda9860d02a6dc72121a9174e1db85d2a9b31aa44e954c3a98623faa6bc059297953563bf870b2139534e4e986a913bd5346098812f0f71533e24e84a3205153363d78082a9971e844248484a9931c9c1bd942ea98f1c943a454c5822e14faa61c9072983141448854b1a3c61e841198896a5130c04944549fa3ce0ba21a0c059068215b4a5894b5293e52f4a5fc023002e0f0409654bda97a051c0a48e48a97b398c0a28ed2a93f0d0405f856d296202b4a5a8515293d52e611e87cd0275527e3a3838500b2008c00b949f1db605144c28e68a9631c2ca5c94b129771d143a8549f80ba01640a3949f137d52e605d870b015a07643bf8750a96f051477f54b5817602b4a59c3bd03b152c605f80ad0a2a5242a57c3850046005ca578985295952be02e80591e4a3c6476e849f137d52b60a281471cd526161c1812c868326141a0890712321c6c2e6888f211a1d5c3588910930b2614486868d291d52ae4f483d11361529e02e805b252f1c8c94b51fba3f61d6a4c2c341130a) (ReplayFast.packedGroup 6 0x10b63a3869504be18aa07cc49d0932082c02c8f0f00b63fa48168023002e17242b5812d06663f0c0ee80f91f1a051c7e440f98cde127424c820b00b23c3c0cd902d0e8e016c7f484e302d605dc1308f551c3e405403880f909025202105ce5b085a151c0118017025a0ccc013847d0cde165c4da86270e8e47c47cb86ed041521d6438853a8ddb1de447588e511da1c54897934311cd082e376849d1cb610b40118547002e04b4199802708fa19bc2cb89b50c4e1d1c8f88f9704c21de4a68831f0c12138c231805b00b221d40698191293a017c0a38eef1df23b9c15981dd22fa1fb410548758cde1bb421685470046005c72d812d0666009c23e8597136a189c3a391f10b925254a68826110ea1274271805d00b6016476d94771bf63dd40cd84c501f211347cd4875893a138c02e805b00b201bc01c80cb01061eb43d987e510ea3b6ca3b8f751ec2066c73b487580b601640c881c3112e051c77782b31df110b633786ed09c6396c50f80bd015a016c43a8a1d1c82066c721849f1d7a3a1c26085e51d7239b403a8147297e3a54216889305f9391e4258e4590b612b2721ce5b0e8e19bc3768875143a39040cd84e300b609847218e45098e13147418e931d6a01d422680f89c8b016c6e58dbb1b7e13042f28dc91b6e01d40a394be9c87138c720819b04c2016c03780cb1c8613042f2825f1c8e39ec7308e731c8a051c8f194b12905391e065803900de016c7238147297e018c73787a3052a476a723c05b1cbe39dc72e4e459cc23a4473981471176486c8f14e439cea3a4a720c0591c9e127c26385e51ca636cc72081911c8609847234e4380b2032c01c849f1ca6016c7228e7704be390a50ec8750cde1bb42718e5b00b6016424f8a1d0e8e52247278e8303363ab46e584c51d6a11341308e9300ea03e615980d5093e52fc8be805f22f603e4246800f0462459a756d4891cea545a216c435085939d6065803900b63a0c73b8ebe943b02fc056951a90eb127437647958f2a1432376ce5b0cde0174a8786ed1d5e01742538eb3143a1d1c02c8e4d0336136406b805b1d0221d48be87ed0fe63ab434a862f04be08dc0ee8e749d5b18243118e75007a077410588d1046a0c7c733833d06860e1c2118ea29d1f1f04524c88d0b49287602d805d1d020acc1308e8e90eb017403780751b8e131475646ed9cb653ec9a18e5b0046151c00b812d0666009c23e866f0b2e01747cb8745136a189c33994fb0ef2118c02c949d10ea283c50a8a1713d61c5439c88c3119221c4451853b0a2e1bb42b4872f14121ac432148759cb6008c2a38017025a0ccc013847d0cde165c7cb8745136a189c33994fb0ef2118c43a89ff143a29424e3c79b0e7926d602e80590e061bf42b448759cb6009c00b854729f63e5c3c087450bce008c096847d08c626d452489fd138e14fc43a886f10ae423425494df0d1e0dd4520951f131d26d672d8027002e151ca7d8f970f02179c011812d08fa118c38a8739225e232446089f9136a215c84684a929be1a3c1ba89f512f2547e35883d1278d527648089171232244429f87150d0e5272a87c66f2912178c7cb805d0bca543c73355158176008c1db9092aa1f017402c8e4d028e034c0cd85c9098e371c01c92a0a9f747c43a28f969d6f21e440b83289cb7396c75b94fb291253462f194d09cb73adc260866f017e02b474d85150bca535c97c8e5b120639562bd8e54a9f73adca48c0bf015a15ac28a4eb780ba3adc2a38e99093a3a7275bc66f00b6016475b84e329f63a7477f8fdd093e066c8229253292a3eeca488f7d007a034c03187a110921f1c09c88b500120044a58848ca9f7127475bc66f00ba3a6481b84a7207652547bc85cb1d6d52567cb85e70e8615ca75bc05d292a3adc7bc54f58e0e1c042b454c38f3614daa5fc0d5056652b644b914b0f42000c031549b9b3a128c6c8539b83c2234a8bbc2b922ed478606a805d00b63ea4706803d052a46a69cd88aea0c309bc84150178332481246ac8d5237139de15981dd052a021404084830f621fcc11b4a298e32462c8794a1f804e005c387870d08f925fe01180170e221c3c096493b82c60c4c1d4466f927625fc3378a1f0ad61264251846300ba28a42eb85e31b3e39da514c05d00b2008c00b950520ea3c5c2ed812d1f2a0ccc0698147031a28a47e34eb781a6017402c849d094e3bf481d818d24a628a47dc4a1f92fe24ec3378a1f0bb23ada7e6d1a921993f2606980591e1e3f0c0c68a289c633df424e8f7894473e2c24e8f8c943f017450f8e31093a288c7888f978a8e5342788d0690bca3e3a511c5e70bc6288a718c05d20c23e5c2a385e729a1287e50f805d00b2008c00b80d31c62418481c8f190a8e0634096833314523f22718ca1f093a127c7188ec18bc63ade2b594d09cf3098480b4e77a97e1d42718c0d300b241a4790907f0a8e06349298fcd14534a4c8f14a1f80ba01640138023002e287c2a3847d025a1c34a4d85e70bc6176451181471e3212747904a239f3e12747cb4a1f80ba016450f849d20c23c342ed94fa943f287c8348f0f0bb6051c7c64a1f8bae179478881471f1d24ee4bf866f022a24ec5118a1f093a1264a878a290cfe01648f889071cee097ca448f0f1f86051c7184e77a3e202fc056951e86630cc43a84a2392fe19bc49d849d2a42)))) (q (q (ReplayFast.packedGroup 6 0x23ce02c805d00b63bb42118e4b2a320cf42ed813303363fba3f5c0d7122e238433981b50076044402e80590566461c3d087a30f521f1c8ac87eb101a097c479833d0e321cdc46488cd114620f47258e4f03ba08dc72d8f0701de4f4c2f98643082a4e1272dd1590566077411b88e100ba01641a18e5b0c8617cc2f793d3041203c414a8ec702da377272dd38509b60f3c44b4e4f80ba01647728fbf01de4bea725c0bd0176108c20183871c7f0edc9b948f380ba016447a92d5046a0de41ba8ee5001e23ec47992fb1c7d390607c81c900ba38d450e8e370e8e245c33984630f6a016c7f6901b09520acc06a88571192097c39b8fc70e324b5271bc7b500ba38dc0a280ef11c2390421195190bb6392c253901b20ea461c0cd87a11c9b1f1c09a4e4b828a017402d8ff120ee407c83c82b301ae461c0cd92ce9c8338dc02e805b1c823fc483b901f20aa0acc06b90169c83017402d84a71fda406c82982b301aa405a71bc05d00b23c5c2538f1a9c6b072402e8e35143a364271ac0f9022238d419890b89c6b01740e48a1d2936179c3a8842f136a13426fcc2e10831287605f80ad23d11ed650e82610f6936466c884a3094a41da6c8d05f094e418a50ec261143a10cc02e80bd00b20094a8c85e50bce1d441db83c3050e096c6fc84a71e2e3f1c71a8d91200537e602e80591e363f2c8028e371b23051414888ee943b10cc13087b5136b4bb4a8c47b580ba287c6d08465894a36420e4c0f900ba07247bc84651ee626d402e87b504c23e624dac05d007637e406589b50f62020a4dac05d1bf2032c08894f9136923ae0cc952288cb03e402e81c908ca3de23dac4a7094a3e542638f8a88cb017402c8ed901de0444a7c805b1ece461c3d087c725f63e143d187eb0f861ebc06a803b023a14d43da8f9511d63e2c25284651f32020c6fc825f1ebe4f4c03a84c31f2523ae02e84c7010637e23dac05b00ba3d9c05e8027002e009427f84a3094e288c7cc925308fa3d7c30481dd04120a241458f6f050e44ac286c3b70301072607c803b00ba016c02c80d3029223ac50e8e41014602940c6818f1dfa3bb478b8ef70946129c3da91871e1a3c6c3d087a30f4e1eac3a391590f861fac3f2886d0392143429a811d001e03cc11a93eb122d143602c805d00b63bb4013801724a611f4772860903ba143417082089c8303e40a4805d00b2390478b901b1c8703bca8e91869c8303e40a480d300761ed44724e1f8a6a047250ec0d301f200ec02e80591c3e1ed47208a1d1df9390670f87b5094e03e4069803b143a39023dac5c90f69390602e805904c23c6a70fc8eb01f2016402e8f171c1b03bc0a48a3381a600eca784a1d831a239a4bfc18d12fd23ae05f80bd017602b402e805911d606340c5818f03223bf47638f071e322874a8a841b073610242d78514943b23ac0c6805900ba064478c8d23215a5222475c0bf015a23ac28a49b58076492a4c2d1cb230d23ae07c814901a600ec475924b0fc523ae2e480f90292034c0e147b58b964e0a337c0cd0105178e31285438e061522198c5230a91082e2f1875081f3017402d805901f20cc425184a504163f647408eed1fda35647f894890bca178c7b381470ea2016c02e83c304be05f413088ef1f52383414a8fd284170cc401f84a501f219bc10585430b9217942f187b5032223ac02c805d1dfa25fe06988e691d7034c2e4805d00b223ac4738f1a91d7034c2f185c900ba016447588e71c9923ae3a380bd004a25fc3a883c302fa09841db817314660a1c19e8f428f6b02f402e80251cce3de47cc8d350e8e1d441e1817d04c20edc5198df91ee60a1c19e87b51edd150ea44820b8662129425180f9041619bc2cb805d00b240dc7578f17293641dc0cd874704be098480d88eb0ae6150c4da85690c561cbc34a48ed868622ca475c2b301aa016402e8f17017a02ec97b8f950bd6051c45987810ef2481419e840b20a5239e0a388e5a526018a28ec7a100c510b614a8080866303e4105866f00ba40a47538d910662417c253842d0a3a4bdc7c5451d80ba417c26c80591e1a051c28e442d80ba417c26c80d700b23c342168a230b96051c483442d80ba016c7f380591e1a02ec05681d9084605ac7a94331817e02b428a805d041603e48148ea700b23c3401180170bca3e2c0a38331085a245c2b88984885b19cc33f8685121a242c1b7c5f70c490cc610580f900ba016478685e51f16051c27f902920c612a43a38857122e232439e40f986de127c24e849904160cc475480f920d50cc61b783310932082c02c85e5085a392c0a38e64885b3b041b7c331093a12641058059085a23941b7814729123c3a1b7c97f017602b4a448f8d02f20dba216c05d2a0d0cc624f849d093219bc10580bf015a0174198842d2a0a1454271851c91cb5224754442d8cde082c24c849d093e0cc427180bf015a147428a8ea90416126424e849f017e02b433784e30662147428a906b0b2e26d4472842c8a3b066c2e4856f0ad6245c480873d118621c429d851d0a3204d42d2888d0fa123964bf89b500ba016c02c872f0ad219b42a1874711ca271c48b4331817e02b402c8efb1a423c3c7258f130e8e245c28a873d0bc6230c408833111e643349da88f68663348419848e58046005c0968901065a26d4397853b0a2e1c22376c5e51eed) (q (ReplayFast.packedGroup 6 0x138c6e98ed100de032c15991530f5e097c2168ecc91cb0524069803b0b922392079c153004e1e2402c81c901f2044401d849d093e3c8c3a388ef1db65284069802702a6127c02c849d1e46072448b80f311c3098477c40f391c2009c02c8153093a016c777849f1e4603e401d81c90566461c3d0825f22b23b9c0ee92d5046e1c64240863b0e6e1e1446180f501e622e2477c74700b2287c12f85e71dce098477c80d500b2016c7778751085e26d41038de08f13016424c849d1e1d009e0a9805d004e126424e88ef0f1239e451185db1e22066c47947898392054c24c849d093e009c477906b0e8e03e40a2912511962254519878891df287405f80ad0a2a03e40a288e102a6127c24c8027039217242eb88ef01a6390c70f48f38b9203e40a28153093e126407784e30fd615ac3e8856f1202223448b8ddd0b4923be02d8f8f1eca3e440cd84e304c252fc7b841e58df21bd42b440279cf20794013801711de39642b580f90392397c0f281450e8e23ca477c8ef028a03e2477c1c9143e37ec50e81e50e8e19cc72f80bd004a245c48687170e6e230c46588cd1022225441e87890bce1d4421789b511f60f0c1e083b711de0a1ca4b841905160a5470a4dfb839207943a386731cbe118c0a980f9028a245c48687170e6e230c4658871112a1e242b58dfb1202130497c8903120f146429b47898baa241a0f2c0f9028a07942b681c903ca1d0473c8e5f08c6017402c89010ade241c08a85970ad2145c29b88710aef22442ea41e591c239e472f846301f203bc0a98027002e245c733847d0ae6240473a873b118623044388e6f123239dca46890d0902120c33f803b03ca066c0cc88d483cb172402d81350f921f4444687891cf6287426085d71ed63e8c7ce81e50aee169273dc05d00b601647f98fa103ca176c28b85689cef245c01380171cce11f473a8a1f0ae61cec46188111cf2397c37e872f0c4e243473b867f04161d442f38fa091e7241c89288f3119523de8d388f69cf3383407c4e7783f6072419783b7292d27de28c89f69ceb1c4c38b948d121939be02e80590e5616cc2b485170a6d399e23a948e8f3f1e7c3ab4e6181de453c09a4e5f893a054a72ec751086e546272dc7990e79392e43084ac9c830e6414e4e37831a03648a54e3584161452718c33d2661387e0c680ef229e1fac73c906c9bf7126424e849f007603bc02e805b14463da47d08e311bf6097c70f8f609c6338c412f8f609c63016c7b4803b03ba13141308f9b1eea01d42269393230d387e0ee806f0196478c3d087c722b24f4c09a8481014608da519c0f901de28ca6eec73d0a32530a473c18d01a600ec47348f3912a1752471c8951075072607c81110392535c0a98059093a2874a5b46ed8fc6070a0e4c1c901aa032c0a9849d09321bb48079009098e386a376c1c901a6032c0a98499017e02b4471851511e6131c37648f38bca37da471c05d02a612740e480cb1c52034c7188d83017a02b4218809305f9072607c803b00c6054c24f849d00ba1e8441f81c92a124114260904109ba0d0622684ac83931e8c0e4834111c603e40a9849d0f5e00ec26280831c51238e07c8153093a016477f80ef00b63f743d187c30f4200ec81f8075089a4f4c7dd8e1f24a50d060e48a1d068203e402c87a10f8e054c24e8f7d1dfe1fb60c687b581de04d21a0c0f900b21e8c3d78153093a00ec3f68907098e238c3da85970682436489248e39da619bc6ed47ed8f4e1f9402c85c90bae1ed47698f010322070a3dac0f90f421f1c07787b51efe1fae0cd81348f6b03e4077951c83931e843e38153093a126407c8059205a3bec07781c90bca22d47bb41c982a6126424e94892059054e05f80ad00ba07240a987b5299e1faa3dac05d02a6072405f80ad0f6a40ec25387eba3d240da3dac0f900b201740a98efd028a072401d8a1d206e035c28e815301f2016402e8efd028a03bc0e48a1d206e035c3da85db2072066c26c87eb078a179c6bf81b50f8e04cc19e87ed276a40823f6c05d00b63f6401282d90566225c039806f00e23fe47128f4904c60a7c89547b582a603e402c805d1dfa051407787b52072066c09a815300ba03e401d81c900b23bf40a28a1d206e035c07787c921821f0c3d3811d23c614d49298fb88fd7016402e8efd00b63f641b39023057e0d0c47191628f6b03e402c805d02a63bf40a281c9143a40dc2cb9383120d054e71a80f903921ed401d805d0222016450e8e370e8e097c3f5814500c23bdc77288f31e0e1fb46ee815302da03c476347ed80b2017402d81451dda00ec103c29503ba0acc8ee842d081e1ec43f687f3040e08d418f833d070d054e02c805d00b63bb41598a1f143a3c5c0b681531d8e457403881950f7a13542628f1482a7016402e805b1dda0acc05e802502da3b1c03881952562054c77a8389098a0a1c78a828909aa44e420789b491e7016402e805b1dda097c77281dd05661d1c50f84231c960cf411a87f10f5e10b44da8ddc8fd703e40e487b500ba38d450e8e3704be1d1c01d811100b2390406b80630f421f1c47987eb1dee03bc97d90072026546472585db067a4074727c19b026523ce02e8a1d1c6e097c3a387b50076044402d80591dda3f4c077805900ba016c77680d711c2018c3d087c711e63f9415a8199112e13548f084c51fd5) (ReplayFast.packedGroup 6 0x536a9d1c7772745447688e8328aa0b023c23b84d0a9f7044480b54f986263be2a78c705074d46ee8dd873aa9bf17f41088626a9af09ec15554d18e5e1c22a61c525296f01540288548a69b44840a6934ca96b1c2c18987270e111e663cc8738a93b43648dc549786260eba944c3d125114eae16c93aaa92b045c29c548f822e405aa46c4670a6d522602a847ca2370c0445c911aa72709249c9547d822e3d0aa3bc7250e1151b637a86f70ccd4ffe9ff853ea8c71c9c1bd8368913f227c4605339836a4ce2a25c3010e3e1e42a00c71716bd4da6316862708f24da288cc3c522314f4e9d0829708254f3e18993cb8e620db29e0c203236346c484553ab836a10629d4c37d0e914e8e390876ea7430c041914ebd876e3af29cec3b106260f8c1d453938e623aa29c2c2d905494e0e33b944c9e8750047a1537383f60c8a9b3c3f90e5a1dca921d24311bd4d4e10e82a4a6671c5438d8cde93a3009c4e851b1860246c298ac4110eaa2722988c72b0e114c0639786709f7f0eec7df5017a02e1cea97fc12100694be636c8412a23b447439e52ed8d021a145c152df8186102a86bc5d121ae1cda967c47726654b1e1bc8366a56b0eec9425293878e4ee293ec7771ec9499e01389e49363009c4d8525587a24ee2929c2cf03521022925c8e30831483e43e9366a417053499452058062007c09651f9a27a1cf2193c301064d478637885829edf0f0c0498f6ea3b709241b451d78e164e828e7c52d0069471e8e7873aa383045c89751a98de20c8a8c3c71d07a21d628b7c14d030944f646188cb10e222549a951358ef2513a892c77b0edd43d687a928ea2270f2c8dc90eb251d43c6866911d2371436e394867088bf117c2298624a17307dc0f48626a15b19eca26509ba1ee1d6283ac6b10cf6101a7a1c73b118620444388f42a08307ec231862aa04307ec80fd1b10e7940763478624a037231439e436f8d1a0dba7b7c2f51edd1d5e38d86b10ead405ea7188c2a02b1464a1d5007806a0c6c802c52f0e11400ea1d90ed0a6d3fce297813d26d53fc62cd88d49fdf291c20c4fed81ba47e27f5c87b111d3fa6873887e9fcf1bd43a84fe5a25a14fa7e9c2f905593f2e06081d89f93175486b873c9f8f4ca487a91ae9f870f2c6124fbf85ea0ab27d9c68f0c4d3ea602a84d09ca339448454fa390f2205c8794fa188f23e6e114862a9f2f1ac49e34f95833e031a7c9c47909a13e3e41190829f1b0f2c8c84f85804e253a7bac21d0c4d3dc617a843a9edf08741564f6b9d6e14fa7b3c02713953d9639087729ec3139c0424f5f85ee0ab27a9d1c70eb13d0e88985389e4b037489b4f2381ae499a78ec557273928f638e8a3c9e37087c93e4f19819e470278bc19525bd3c560ca91349e27033c8b747fb80e61fea788c0d7241d387670e8fb29e1f035c9d54f0d83364c42785c4e526013c1e26d913c8f2f035c3cb4de189fe3782780c19728d93be6387944a9def13949e74ef58cee4f2a778c0d101053bbe16493c09ddb034496348cf81b6233a463c0d9118d3ba626e88be91df06ac477466f808219ba773c1ad24153b9616a93a29dbb0f448814ed983624952768c10525fd22be06588ae9d9f18fc25b4e938ef63a4a748c30d1d21161e0d585869c830b3c7204ecd8eee43c2765c2cd21353b26026822c9d8f3ae44d04ec18c7e1e1a75fc1630b213af60b1858f0e0e0eb275cc07100e64ca275ac4fd1d670b440634eaf83aa17aa756c68d27513a9e3498ea69d530c4c1b44ea7870a536a74ac3e90ee13a4e1f7946e9d230ecc1d347bb8f76000400693089d0f1cac95a4e83912e3a06006848484734c5411c4e7b8e0a19b273cc18d1cef051ca914e7581aa1e1a737c70706d9399e8a180648bc3108c2f04e5f861a0ecc1d44e5d8516201a3c3d3150f0d396627e81b10eda171a721c1e128c5387e2de875e9c2b1de43b94dfb8d0619f43438cde9bc312746c84dd38cea28ce3418681191d288e6448ec3190923ce01c88f28b0f04342c34a1f83ba0afc11a4a1d8a4a163a4dac6030069261638a90db0ead2406206840b07620eb247dc65128f123ce06591a88b1704342c5909291df13d42c485c691cb04148cf48e18c0a12e434f48a1835a102a3c4c1e7049910b613f82a4840f1ac43ac88db103a22841a286ef0c8907268eb815682a717bc07cc6772a2103ce31f947c804f009c0e4815301e6081c07c80bf015a145424c849d11ca016472e8eda81f3081c0798059004e07240a980f90076127424f8149085a52247918de104c219bc4c28ef8885b02fc0568515093223940a480d3093e127402c80bf0176016c3c48eef1e46131413087511e3a3be403a84dd089a0acc8c387a1107e225c258818f032215d47848f210ece171a103c1c901e6009c0a980f9296a0164088803b093a127ca448f2304be3b9c76d94a101a6478c3d087a30f5e23848ac805900b63bbc0ee82b3046e12042168de102ea3b2403880f127a503ce01381c902a603e40798499040e082c472c059143e3482103c49f093200ec2eb85e5017a02ec02d805911ca028c04b82070292062c0c781911e4a3b2c7858ef104be0e6c20d84031dd20cf496a4207812e016402d8ed71d9e3b7c263874704c2097c6e98ed1040e3b32472c49f093200ec2eb85e500b2016c4728ed71d9e3b7c76e84c704c2))) (q (q (ReplayFast.packedGroup 6 0x17aaa9ec3b12a79566eacd9638ad3f166c8814fd3810e3f4ab4ec04f00a605fab4dc6a11d9619c2b4cc07700fa133ab4bd37d25b21322b4ac13d06d95a4e1b5825106e15a4626f88bf8af622fab47d61d2c4d57f603c8077015602d4afe568d8dfe1c0408752af88ea1892010c3b700f201ec05a80b7255e0082b45c5fb08e61892b44c5fd0422090418a81f8ad0f1c1437e836aad0b09040fc56838fae1e8ab40c6610e1159fe1de81d5030d29ce1e58a72a60b16342c993050356031ab3ec7310cd958c6aa19630abff11ecaff567b8a4a14a48495679a6b2068cb3bc1a9030558c6b188034aceb02c47e55673833e424ab38c187030603fc9d2566f80a604b2634c31721252ff65fe8c68acdb068c0bf566b806a057caa456698a5a1182b33c0792ccb424c05d8034acc7057c08755818e665602b30c59b2699428e11590a2acb30f040c38183023e596284dc3cb213646ba1acc3590e11597e2d5875eacbb0a2c209565b85164a3a802c72f2009596603c8034acaf068cb1581d8acab01e403d83aca84f1d340c34fab9fea509c7d5563d80fa58f2b29c5c711de59460d883a895b30f441e58ad8ac9f5874a24564d878e2d8aaf9c1612be551262959448ac9744ec2c85649858a0b2c3505647858a0a1ab22c3c5080d590e02a8624ac830c3419b563f8352424ab1ec453006920c635f8833106141be26f906e96cb17e45b2481390260c8ab1dc823117215e41c750a38782428a618c1590302068408749878e3a261a5fecc31078e2ff2b1cc3cb082958de1859448ac6b05742c756318242057caa653e98e2a4fa488850a3a146588cb1856098e6258743844bc3ac122f0ab19c2c70cd158c608f8336975b0f2c5d6562f88a2588ab16c36d02121c22b15c0b1015e102283cd079093a41fab14c54b0aa607b2b13c7332009589608f8034ac470c3c1888034abff0f0423995feac3b0c54b0e5621869a1c22b0fc55b0a9e1c225b2cb650d41587618b8034a1231c54848479f8e2a1e7ab0dc6e90a6d57fe0949616980f57fca9d4bc3980e0f4c5e1561982c2164ab0bd43d06720c3c01a561582520ceab09c1170e2e44bab08c7330a5e0c5c384552b902254aab07c5971309583604984ccac171c1c1b44f5387963d4c1c84bb7a30e2edc3ac4c0187960e32544c3c715112ef660083d3177958261e88bb787962edab03c13f26d5581640e88daac0704040818708a1df43bc0c256018d1a1c8c33655ff834a060287ad1af079643d2afec1d902fd57eea0891b896cb17e435284f7043a2d9278ac1e11e2957e61e58f96abef021c0c155f5a67e031c0439458abe714cc2c755f18b6a04fc2b44b658786189c152868f21612d5e5ab83d316c918ee31d8790abdf09fcaf6c3c30126087415552ad87ca4ab2af5c2610cd9573601495ccabd31cbc33455e78e2a1c645fd55e58cee1a045d155e3804e2492af0c1630b25577e05880af081557760fd8262abb709041b655d9876e48f25c2cba90d062e12aebc67919d157565fb8736aba71e044b155d18592102aae7c3d10825573600c812d2a81572e1f492c8ab9316ac9e155c7969e080c5d455c593de1d62ae1c3b707fa056c1d455c1876e475aadfc5130a22031a4dac72f0e1218044da55bd82c60ea2addc519269b230c460887d211a4d342bf55b98d523262adbc3b702c64f0c2df9380ab6b21ec2c055b3841e087c01a55b186021c74453538b8a5a4e2aad7c83f0f5956b62e1876eab57087c19c55a981ba1b7c15b9136a2371c6488d55a7811e061aad2c301022e0c92ad1c14d0301282e505875aa4ff014493f5431870a50c2ad0cedd21ee4e82acfc467120d5676880959b948e0c92accc7771d9a13f47b25597803a00bc096525780ba495a9fac16327e956560c081832b27012c0965591822e3daaac7c3012805563608b93fea123424439d4ead8bee3ab2ac5c1bd14bd56263948770ab0f14b49885585804e277aac1c719022244baac0c52d0e114c8e2cd8715264621fc46d93e5224205341e28e5eaaff43f4483557d809e0612abdc5970ad14e061d69381075155e63499442aaef0f147cb42df85be0b6c3de5575858a0e9aab9c8c911461912ab8c4ff0b2e1732a8ac14d2a2955be08b940a90831e14420846aaadb165c3b9556b86020d1aab4c1bd0831559e3959534aacb1c648968906a1b3436439d53e58a324f92ab1c5bd27855586238862aaabf1c6438b8bd29cd72fdc73587369f27023c7c9555d8e3a1d62103c71d040d271e4e3853aaab70c0438c8344aab3009c47f402180f20084aa45557aa860e9aaaac0e7224d2fde38a87190e2e2fdaaa9c5fd042218aaaa8c4f509ee4e8aaa7c43f04b61102aa6c3b72a760ea4aa5c1a3030155261d483ab00f6550aaa3c07900f60eaaaa2c52326214fee05580b503b24feaaa1c319063600d2aa0c07900ee0612a9fc5fd03f154f61f4843eaa7706040c280df03b154e6267953781c61452a9ac77b07d21dcaa99c715282d54c638683190bfa1c22a97c1d1088154b639882490bee1a3c33451158a2e1bc488a552b85fe0c8a510ca210eb154a62fb901caa4f1c349da5521a30e0f44510551b8222505a88ad1150a9154660a68582aa2f1a443a454318d2250c2a8ac1b50301544618983f90751543e18983f9074d400e28c9002aa130a5c9d055078d26) (ReplayFast.packedGroup 6 0x1aa46354c9d993e1aa464e574781ca0ab2ba2c0d72d715d0e0f48a0eae831bec3a780b72caa100ab9fc71926815cf6386870f248d5cee64497398d52324ab9bcc6b0d0231bab9ac70d0e161c3cb97573386f20da2b98c67b156d5cbe6528cad0cea32aab96c6a919bd5cae386870f2e5619ec3408ca0ae571c343879729994619dc654572781c2061a054c0dd01515c963988370ae4751e42b457218bfe1a82b53cfe11e060d0c813553d87d2566493e8ecd07621deca9e5327870a4c9aa9ed6a72a795c7e2ff971d8d8a1a829c2c3c72106104c1379384ae3712ac98557198e1e4282946c30325195c5e3bd83bb07de4c9ab8ac6c50ccd5c4e06a91e2ae231b147494ead9d5a4e8ab47d68f00695a9627e96a4ae1f1b149d153a98e4e4ea2b86c72b0b8a1dca132c38704c959460d59650ae171ca4362866896172c445858f97161907162e581c4ae13035415887bcae0f0edc1d6832d063604b2b82c411056a4772b81c0330056009400e83b72aad5b8eb7191e2a9db166ca764845889612b4422846aae030f4c182838cadff0dd496856fd80f60b44b5456fba04618d47ea560b8dfe582a760c4e51d815be60658066adef063c06d87c0a217420c1e3910aadeb1decb51877293df27bca1a56f3807a0192405c7e510155bc607b8134addf0ef48eb56ed81ee0552b75c3bd03055ba69ed8286adcf188c8a856e5a7b6437ab71d1e705c95b8601c8064adbf2c743558c92adbb1aac3548b16adb70c141c756d995a6433457e4de780e601c46f340a9856e02a23fec1df05161ff2922cdbf1b7249146de56d7806600c418e924092f325e435151c3831a5b548e18132adab050c6e056d38c5e077411b56d18bee1a3431356cfaa7606840c056cda636121cb5fc00d2bbb004c46955bb8d561af2ab6c4e709b61732361c4e70d8552ae3e587b4a93f16bc2c752d381aa527c033521f85aa1e2288dc6152361183688d860d2361465e0fd91b0a2d31354285515180aa08b288bc3830442445c19a874d25a6189a88bc7050c4d43a61d98338a1ab1804248866c9f6704a49bf48878b4a05543eb88869d631ac433d94129d47145425a84ce942b0ee450a4e8585ea10b273fc5f91f6539d625f858c94a350c41c28693299242041324a4186e6445a50ac37325a1283e02a963c93ff16f498149fd8c7e18cc81d49f9856639d24fac71d21d2440a4f5c3b707521bec9da49ad833e01e407391689357037490f49a5834645424ccc6572151264603d82cd018d263e26e844d09092626078818b02a925e614381f70d3d107e215841f0ea125c60cd813a92db17e43504947928e20da4b2c2d92bb925863bd94aa92330f14ab6490381aa019a47bc5970ba123d61e296be8c7717fc99b40178c76005c4d8896513a223d447b89030b36258247bc7330e2627447c2873b119a20f439a801700b606f420c82d9070e435408895dd202d23d638989d10e76230c41189650b2e1bfc2c7814d12da06f447a86ff0e564c9447b891892db259438989d10e76233441e8419119622542ea86e50e261cec466883d082a165c37f932512da1cb44c483c7134925b637f8597264a1c4c39d88cd107a10544b69255078e26b24b6c6ff0b2e4c943998991079625c24b5c0dd083125963998017004e02b405d81d90e6a0e1c4df85531efd23d639988f492c31cac48c4957876e0ea24a9c4ab0d3d251e4118910928712ec2c9491781f603bc29c491186060e3a486c6af0f3d070606981c1232e0192485c49920d5005e00b863b8e4a499a00bc733002e3e14013871312ee0c0431d951b066118ee013847529a5005e395872f0e661c943898553121629044b5898f0602274452889fd00ba016c0118017122e04b408b890d0c764f0c50a463b822e166cab785191d0a3ac431d886e921b263c52880bd0176017402d89ab081a43341e9880f1cfe3a8c846863f278d242e2a9872b0e5e1ccc389870113a2242c4a9896d12c21cec1de890d2786255c2cd95ba921b1cec460908d12da250c4a383d31f2e2592485c733121625e4a3e88f492171c4c39d88c310462044397890d1216266450788c310e227e4ab789109333154c39593c30ebe05344d290cd234e27fc08b8918921b1cec461881113ea5694486490b86021c4c4e8873b118242342a9872b0cf6242c4ff86b10eae504c2cd8999278627aa485c9d10e561c4c39d88c310220c9408b87130e76230484686ff12321d5c354859b12164d6c48156c98e56017402c852b2d915b2e2cb88d4ad9316f42b456c782861052b62c05b00b21c1437e836cad870c0c3c853dfa7be1cdab60c305078e0d12b5fc05d00b60164398967d0e0a0dc2995c3b5265558062fb805d00b65802b5ed33704fe53c23c9c1dd0f26287a788c4d71e211fb60a187ecaa7b1deca9e506f8b2e41bab5dc093099d3abe3c08eae885b0ed42164f658eee3d92b20c3b32c814b8e0ca92e2a2eb01c48ba4ead8e463ab28bcc63f27a245e411d56b9894600fc03256b78fea1e9c0318005046d4c260a38f11093a430445a801100064c22b5ac07122993fbe7f790ccad670be417880c6ad431de4b504f658e421dbc16b8f64ad630f0c8eb49a3877e268ab57c7290da21dc2b56c3bf0ea15aae1888336ad53039c8d15341a6821ce2b53c43d2d4b0b2c9db56a387e60fc406356a18b5e)) (q (ReplayFast.packedGroup 6 0x609e24f80a701320abc22698270c5e1e246dc803d2996019ac13c099262e609601e9800b0470ad41618dbf1ba203a427892088473127c31a8238b043135422584acb03f09846e0581d894a606e24a84511b89606616b88fb09f600b406358179ba21b7c26d80dd0c5e0abc2ac8db3033208f46dd82cd1b7a4f5c44586c10eaa60562a88dcc847b06641a194b922fa459c3f9800f047952e6004800b2971604e16997d91b75604603981e1290151ae15782c7059236ec6e181e1068608f43e6946a9fdb1b7c7f6580fb016071ac01cdb306c2370a787c6631b8e194c6e780c9007a127c03387a123323c3c9c38dbe9e1f03a46e58f0f09ae136c6e386631ba13c3e0748dcb007a18bcc018f0f1b8d600e0728db7019201cc3318dd1057a234444b8db30322600a2b0c0e91b96135c26c98031b8d07ce01e80e51b6e03a46e580c9016206340a3980f1b7607cc2b0824d067a018c8a197ba83e703240748dcb01ca36dcc078dbb028e063401e80b13022371c0f9824d067a520c031581181ca36dc0748dcb01924c220f9c0c901d2372c0728db7301e36ec0f881f319e22b6a2b0ccf109ae13646e385611b99603e0398147031a0ae496a88d12a460cf426c84db1b82370c6e68dd1301b108476c580b828e493e0a08db284e30ac414596e3249e09c2983c19b032e06446d98db5260e36dac04c2d319e200bc08598090e12589c397824cb01300bc169865b2fc20932c03c8492fc2425c8408dc70c5e194c2459805893e373ac01c5631b9942ce26c90b2a57b4af46e058019b8209446dc57ff801e08dabfec49d047218bc36957fb893a175c6e557f9831e0ad444b57f780e60aec8be521385660ae46df92131b794e469209390afeb37041aa8db2afe70a2c6de57f1a7625fbe24e97ed807a5fae06b8066afd30374373850eafcf1a6c6e857e586aa3702bf1c19f1b6d5f861a78dc0a73701cc9cd57df9b7a4cc46da57dd8aaa36cabedc01301e55f6606e82c12faf127476057d5851622a2455c6dd0c660accbea800b11555f5615987bf2b77222c35e51418c665ecc000800b22814a8e03a84d50f6d3c2e0c48cf12522370c0ca81991b6a36cc2c481052126074c9da876311dd22ae35e88a5a54608da174c6df056e037478582e90c62135c45288ab2b75229636f82b701ba3c2c17486310936229435686889e170adc7858804afa336fc15b80dd093a3b046dd97d12fa709446e057d19b7e5f446e7849d056e03746dc803d00ce1e84785c8591e155f4615b80dd093a3b046dd97cf84b23702be6c2d70eda5eb2be2d7c51b6e48c4be5c1052f9336d40cb97c78aaa3732be2c18b1da236d2be1c0f31b8d5f0633c86db0dba372c6df82c9116d5efe31f844909ca12321ccc3990786437a327c5db0ad119263278648a3270f0c04381869edb172c7b64fc38a465c8a613cfc318b92c4656c8b110d5a2ff65f88c5f078e309a588c6ad15df2bbc5df83d318052bbe1e883cb17652b6e2ab854d0e112b6654a8adb15de0f4c5884a9595b22bb41e38b008ac315742b09130951329cc5448a9495031e241364a7394e62a025e1cbc317f93b8e8458bf09bb3034c8c94a75876a29d26eacdd505220a2c6ec4dd59baa0a3477157bd8ace1c22bddc14702715ee606c9188af6f1d2c385870f0bd615cabdacdb11b4218fc6af57b385821eda6d1d7b30c6618d46d157b39ac218c46ac57b18bca15cabd7c04f2e7929d686581a9074d29ce5398a74af5b1c1434c8900a2131464884857c9887171cb2580c6975b0f445d64c1797b2305c1e38c42a49706f492585d09383270448357ab803a00cc23e57a98a465342bd1c1292f455e9e41e91c8af2b02dc0559794af4b092413557a387825502bd0c2211cfd5e7e03e807b00f20ebc3838592a1d7422c8759082a7db01dc03d93ecaf3b01dc03c96eaaf3711d4b4c49ef93de3b72b25c0b9016a01f403c964aaf331d349fd4e7385220a34739579787625952bcac26904d6086417e46a780fa01ec35357938e021c143335429a85224fa526ca4d2f231aa4a0f8a36ab370c0cacd4d918ce6127c6c8578f80f601e418990caaf1b02dc05582fcaa0354047124679a83e19e2bc5c0b7016a50ac2014e7b8e0239eaa4bc07b00f20fe4a4b5789a54e02dc05c86d300fa01ec35157878fba2184258578580fa01ec35257158a8e11f290cc07b00f228fe1d883aa945701ec03c83b3145528b645d92191e01277639485ff2e2919e695389dd0cf2275c33a89e28cf319e433e8a3093bb28b44ee8683147d5e0e9be92d909995e0601980310639150e23a85430a795dfe1da829b05920eb40d480c6aefb00d40b395489f3711ec7cd577b8bfa085429e5779877e086415255c587965714b1c57778796251cb1c5767aece36aabbac2d70d415d4624e84a32ea15da6bb48062aee712746a357718b2e4d3abb7c70d0e16092434a576d8ce21a52bb5c67715795da60779143026d5d46ba88da0aecf12746d055e5abca2e6c33d8b9caecb03bc3f554af913652bc377861aaec7035c06a8d72aec34824334575f81de04da0f1c1dd03c60c8a8c5c71923164e82baec16327395d6e55d86a915815d66034921ba436263ababcab92eab1aa455f4aa395461ab452e57538d5229c2ba8cd9700aa5cf2ba7c2c1056635e2ba6c1dd2e970acc11b574998de) (ReplayFast.packedGroup 6 0x6240618809092a4df42288dc91b8a01d4b66480987ba36ec15f82331b861f548ef8808b05b01cc03a92451b795b3601f91f2a2b708ec6e5915b1b6606846db80db09ae069c6da807103120f746dd81ad1b860afc44b8865035e37342e5849d0a11125e24b92a4a2b708ec6e5915b1b6e549606d84d72611456e11d8dcb09ae0f746dd819f034636d46e180d71179201e271915b1b8d08ee4038dc3034606b40d48db71b664e5c11d851da18222d211dc23b1b9e201c6e181b11b9a1f540d481a31b6e034ca928dc722b636d403881890f4e478c6dc851d0f79456e27384df1ba2456c6e4451d87ba36ec159851caa4b201c6e181a91b6a01c40d18db701a606c46e681ad1b664e5c3ea823b1b9e0f746dd818909c61faca5f90c11b7e1e9c8f196cca2b7116447d4807a2b636cc0d08db701a6069c6da8071035e37341ee8dbb057e08ec6e781891b8215646e384e3112e20141308dbf100e1aac463515b818602bc8ad814723ef47a46db515b87ba36ec1a182bf0476373ca92915b1b6e034c47692d523ed5b3612e8db8aa4b1f3c89f83dd1b760d0c11d8dcf0312548c50f80d523ef36e428ec25d1b7d08ee11d80d323ee36da11dc23b07ba36ec0c4851d1b8e18d424f96cd057e370c3ea982d23bf450c035451d87ba36ec4178dcd04760624a928dc900ea14743ea8dc327921fcc8ef98398ab236ca8efc2bf068608d400791668fab068c0d68db7028e36ca28ed5251b9201d41ee8dbb105e373411d8189017602d4678851d1ba21f548ef91e300c637146dc8037000a1144855872f0a9a18bc32c870911a65204aa182b91b7e0a646de47d580ea0f746dd8189018602bc3d087a7232a1f1c3ea93cd0fca4f2415c82b31b86068c0d681a9101236dc6d98db50a2a4e5c2bd85c902ae442c0e3552588b20f746dd867301864df4862862f0982371401f84a500ce1e848ac91771b7a17fc34d86688477026c4178dcd09be372411d84a51ced08eec1e8dd1013620bc6e684e31b8e08ec3d084df1b92019c01f8e7789823712417c3dd1b7606240d781b1034a36cc73b8dc2847745643e380a707ba36ec417862f22ee08dc11d8dbd001e54946d983431b86068cc15c8b51b6d54960d78dcd09be491634d8dc8905f1f1c04d83dd1b7606249228dc3105e37340d781a51b6639de73b8db6a48b068c0d681a91b6e36cc9cb88b4905f137c9be8dc887bb06241ee882f1b6e067c0d281a31b6a37346e1914100e237446e0825904aa09446e78dbf1b72035415a803d248a372ca9291f309c6137c6e38dc90cc64df2a92c4a5093e37146e38663215549162539524905f0f740c4814701a636cc6e081ad034e06bc12c825104aa370c6da8dcd1b9e36e46df82b500e200f42ac8dc7093e138c8f943ddb05e0354c1581891b8209641288dcf1b7220bc92287a91b9a2034c1c8dc3056a4f346e483dd1b6606846db84111cba5f8cbf3d7e71b790f766e0983904b2373c9228dcd30561f1c1ee8db7033e4e5c3f55839b0561f1cc16c189035a06a46d99397026960ae3d0882eafc70adcc15482f905e373c12b82531b7e5c4c6dc482fb05e5f8c06080d500d6478c24f8db91b8e1e243318dd10ab220bc6d957e3afa636e4bf1982ea2b706840cf8db322b636d2bf1c03d067a035403187a10f8e20246e0825906aa373c6d9922107ba5f8c6da4809834606b40d48db7101236cac14d7e11b85549626c91f2a48b06bc0d881a51b660f746db5141b07a45046e792451b6e06840cf81a31b6636d46e1882f1b8236ec130983b11794916c1e91411b9e370492282591b754916c1e81471b66034c0c481ad1b860b0c0d38db500e21efc44581af1b9a1d54361863f304945060c480c3015e54946dd82c10c6645046d981471b6e067c0d18db51b8601c41a1916501ae49128a0c2c1031206846db80d330724502a92c189105e5494c148db31b86069c0d08db51b6e01c406988971b822014c16583d89ca139cc0a8dc6b073127cc12c5591b8d49168f48dca905f49140d18db7028e20ba922d82500e236d40cf8db7028e4912c12cdc305860624c1281471b8236dc12a825904a206946df8dcf1b72373406a86dd007a139c3aa946923e6222c24f84a5094e1b046e38dc51b9618bc85558259b860b0c9228db7033e06946da8dcd09ce60e401e8db9049e6094c1dc0d51b7d60e60d28dcd09ce0b0c0c49133306f0354c17d8311b7d49161ee9171af9e373a417c1b11b9a139c0d48db501a65494b5a43ddb0620f72404d1a51b690f764048dd101a6370c0c480c3018236fc15a8411306a0cf441791710ea6110c40683dd100e0e241448ecb0da636f4331838b1b8e49146da982f03563732c1acdc308220ad406997d31b7200f4b71828b1b7a425c8408dc70c5e1a6c98b8dc89013034c6e198311b7e1b7446388092fa64654c19d1e31b7160c612a8dc0905f034c208882f07bd60be0698189093e138c3dd82b5049e36fac16c2551b7e1044c15c6dd05d560960388189304a44cac14c1a3035a06a46db8db31b6a034c0a396b4aa4b030c05780bb01320af416182b71b7a370c6df9445035a06a46db8db3272e051c12795251b711476160863311a6225c002851c8a1f0b0426984f909da13cc3608dcd1b96372425380d72546167c2874f0f81ae47ca0f9c2bd1ba20ac46df8f0f03e5))))) (q (q (q (ReplayFast.packedGroup 6 0x159e009848c86cb0324beb93b0832b159c25886d319e208ec0828107021206546e183651b92159c31792f10cca371a1b2c6970d360d9438446658052008c11d84b1018e03240ca8dc305f236ec0828db5057603b426e97c700e2065c8b287bd067a457420683891e01159e0148023047612c406380c9032a370c0828db500e2042408382bb19e21d4c3b5876d0e1237340cb86971b92137c2bd85658f7a218c2d443658ed60d9448044b1896206546e1823b01ae372c06a80d31b7e36dc2139172896306546e184b11b820d44be244b189a60be46dd81051b6a01c415d87bf22fa1f0489f917b10c212c46e8856509e613ac6e38dcb0c7e5f6c4584565820a36d46e484d300e20aec3e088610aca15ec6e684f90682371a2b2c4d3095d12c626984fb09fa13dc6e38dcd117e37220cac1051b6a01c415d81950cca1b0c25884d309f613f427b87c11b8e37346e48861117d12c633281051b6a0be46dd8109020e33c4258862f0ace15946de45678576078497545658d325342258c66509621b0c0828db505f236ec0838109238633c42b287090d323c52258c6650d8604146da80710576065417c8dbb020e04248e187c110c222b48ae80ed19e237349ea8dc90af63c041c58dbd0d321c24258844d0ace371a9eacdb50d363c5678a8dbca38733c48e18dcd09c6137c6e38dc923bf1a5cbde51c399e2158c6e393d509ba3722456c031020e042433281051b6a065403882bb05f236ec36187bd09a6470c6e687f519e222b46e384dd1b924f54317917723bd4f563698697252b1da438448ad99e222b28e1ccf109c6371c456d2f128f11b0e01180290476032406b80c709e2372a332c1051b6a065417c8dbb057603b401180290476374433280c901ae031c6e584ed09de371c6e6863f0eaa470c45686c2a387035c6e584ef1b9a13ac6e4857b22ba0552332cdd1020a36d40ca82f91b7601c415d8665219f45f48bd85591b8e18fc3c7d5dd09191996083810509ce13946e690cf1b8d0be6bf282f88cbb1394be8849d04ae1e3c3188dce85f30424083802f19e2093417c8dc7090f1974332870885f333c40848107005e093432d8dd10c5e04146da82bb23860be427280d701aa372c6df84eb09de095c6e48dcd1b9e11342bd849f27aa121a8e1c029004608ec06380c90212041c017824d020a36d415d82f88c9b094c6dc42f999e2196c6e884e50c5e01c439787090c9a373c24f97c50f1d0aee0178cf1055e0be48e18dd1252a093415d8db3020e042432d42bb80520abc011823b2386374401782f9252a093436380c70ca6373c31782bb1b8e029c05180ed2d72127c09a8147091637046db885304a21eacbf88db8ad7300a415780230476470c6e8802f05f24a5412686c7018e194c6e7862f0576371c05380990fa2430442987a72d02126e24d848aad034ec46db8147093e01aa94ac2f9306236fc15a982885770be467882bb1b924a548e18dd0a52b00bc77286972c21470e8e182f885770be494a9829062e33c416182bb1ba236f434c9626a5f70e8c6da529589560be4157802f049a3b9498551c3856e60ba524cf011b91269609d90c3131d196e32d968085f336ec15c8dbd057e370c17c83a3006200a4011801b2a860b046e8802f19e21a644d28dcd0a5e401c2b2810e934b36ec15c8dbd0582374434d8dc9057e370c17c83a31b6a0e241598dbf005226940118eef1b6e484c6e580a7014603b42e5857b1e0229243ee42f99b760acc6df823b00520abc4d282bf1b86008c06382b91b7a0b046e8802f19e2437c34c82f92c22100a4d2c0231b76484c6e582b91b7a0acc6df82bf1b860b046e88099055e03b411d8cf109fa373494a92fb081a2694204833d062e36dc20784210d32172cb168365238636ca97dc2c11ba213dc6e484fb1b8e113427e8dcd057236f415f8dc3014e03b41c483a31b6a15ecbc38f00a52b0b043658dd0a4270b046e8823b09e2484a8d1c76f0dfa1a7a425c2af09b208ec67888e506a2467c6da80ed020e14bc2ac855b1b8e1c2424e91a31b9215ec4c7884b109e1f5c4318f010b520e243a9840ca347468c6df86971ba20b0412a8dbaa3470adc15897e6a1670674be283511b8520b60c890b28a1f18cc16082370ff221b4419850e87bf1d4c6db818d067a03240558dbf0476051c0758dc1069e370cc11841107be20b48ca82513065456e0cc80d70f42002444b82bf056a60bc6dd51418c5e198c4588dc69ccf00f4417c24f1b710d6618b810906b1202616591a28f6f36f4039828b226d0f7689f8e4284771edc11d8dcb01ae456c6e383dd1b76030c25184a71b8a373c85485510c5e19442ac8dcd1ba236cc4039141058208f4b5a8dc3035236d23dbc23b1b961edc26c8dcd22b61f562a88dc68f6f5b346db823b1b96035c1ee8dbb0f6e01c400080091b6a069c0d48db31b86051c73392fa8f6f5b346db823b1b96035c40483dd1b76062494a8dcf105e1edc6e682bf1b861f5403587ab10da233e37088cea52b5b346db823b1b96035c8ad8dc707ba36ec06197b31ba219448548dc530760afc6e181b10faa3734b5c85cb252960ee11d8dcb01ae20241ee8dbb03121edabd9c23b1b96035c40483dd1b760624bd956cd8476372c06b880907ba36ec0c4819f034636d46e18071057e1eda8efc69b1b792026317915b1b8e) (q (ReplayFast.packedGroup 6 0x36cc24d8dbb0cbe0d0c6e1833d1b7e0d940798dd1029a10bc6e380310036008c014823b09c613746e68dc90eda1a6c45fc40d2a86240232fcdbf06ca126c6dd842f1b8e06546d98023005208ec32f84d309ae031c9d888b31b6d197e6df80d5032a36cc0c98071057603b48b34659a52237321b2c0d501e6374424d8dbb032a36cc0c9842f1b8e0aec076823b05ae0b446e18dbd07160d9445f815709c6135c2ba8dcd1b961b342eb91a081e7126c6dd81951b66064c2178dc7057618fc27280f30cb236fc06a865f06862a546e1465981e610bc6e3849b1b7618fc0ca8db3058a51ac6de40f3885e371c24d8dbb0c7e06546d980ed004600a411d865901e6032406b80d50bc2031c6e58dbf068613bc2758dc31b8237346e4842124da28b2079c42f1b8e139424d8dbb0c7e06546d9819300e20aec3df87c1227e214c079465f885e371c27281951b66064c15d8071093636ec31f91648cb310bc6e384e5093636ec31f81951b66064c03882bb067a45942f0c42f1b8e06546d980ed004600a411d80c901ae031c6e584ef09d637347868dc8893710bc6e381951b6603b40118029005e08ec24d85e10192035c06a8dcb1b7e0b1c9048809244a09342758dd11b9a0cf412b8dc91b9e18c478645e1829a126c2f081951b66064c038842f1b8e0aec32c8dd11b8209646e7863123d5196603881951b66064c15d814d09361784076802f05aa49c412645e1885e371c0ca802f09ca374416a824d062e197a24dc14d032a10bc24d97cf0bc1126e24d8dcb029a19641698999032a36cc0c9842f1b8e03b401180290476194c27896a91b9e031c6db96810f421f1c8f7449b829a196416989990c5e06546d9819300e210bc6e382bb09ae19743e08dd110a6194c24d8dce933310bc0ca80d50d8636fc12b85e08cb319648b848bf832a36cc038819301da0aec8ab4659829a10bc6e381951b66008c014823b0ce6178416a86c30cb2134c26b80c71b964ec4b4080e91b6e1e846df87c7234a051c19e98348cb30654217814d0ce6178416a86c30c5e06546d9819300e210bc6e382bb23d51786b4697930cce1c0c087442f832a36cc15d8cf1085e178431788bf0cb236ec33186571ba2373c2438db500e2064c4cc87bf101a222c7218dc3306236fc36e97e307a21b02721c1951b6622fc67885e10cb236ec2438db503260aec03889990f7e222c32b8dcf0cc63744317823b2f821af24ccc5e10cb236ec1238023005208ec06480d7018e13b46e54487821604342434659832a36cc32c819b3029196601880290046006c0ca8db3085e0d0c6e182bb0bc218bc45f8a95067a08ec6e086591b7e10842019543116e372c06b939b1b7a4cc432fc52f021d19660ca8db3085e37041a18dc30bc218bc15d80ed01aa19642118db7028e5adc86081348cb3178472186590cbe0aec45f862f032a36cc21783431b862a5419e80310036008c014802f047633c44cc4e438576035445f85e10c5e4e6c6de81951b6610bc1a18dc3152a37444558dcf0bc21954325842f067a00c400d8023005200bc11d8cf10a5e401c201840d21925b9254ac2c9059e36fc6de80d5273522fe2f0842f067a06546d980310036008c014802f047633c445f8147307a37046db8dd11dca197c32c8dbb0686370c16b84231333401c20148bf813602942f0862f032a36cc15d80ed026a4304b5b8dbb0cc660f46e848b19b864e646de48ad832a36cc0118029047622b22f0c0310bc21252034d0c10f4e01a2456d2ab01d2370c90483431b751ff61d18dbc8f1f0aec8408dbd00e647ca2f0c42f067a06546d982bb01da00bc06280b309a613e427984ed049a37346e48dcb1b76066c03a80d70686370c6e0914b0bc2051c6db442f832a36cc15d80ed085e134c27c84f309da37346e48dcb033601d406b9166885f1ff46df878f1b9600c42978495032a36cc076823b19e215446e6819b0276430445681471b8236dc8b9842f245d22b606a862f032a36cc15d8cf12d6e36ec2438663021637446da84e72d691ff63c78dcb006212540118029047603a4404884d2e411e3ec0a80d700621254317852f032a36cc15d80ed19e2066c26c916700e252e46da8dbb0216121a3c5c9991b9d199633280668ed7240c332c0050469159e3e68e42896360c46dd43af89f213cc6e6857b1b910d963ec87f303c20a9e1a18234832b0aec0768cf1020a041c0848db500e20654be583651ba20b2c16b82d11b7e370c6de80d507160a9c6e385631b9a477c6e48f0109be1e2a153c19506ca374416a8dbb09620b446de81e1057602c41658dbf046e18d46e782d71b8648546e0833d020a36d41c580d5020e0ebc11d825f1b720a9c14587fd152a103c20892c903b236da258c19506ca374416a8dbb020a36d416b8dc305a236f41c581e105764ba21b2c19506ca36fc16282c71b7a36ec25887f10ace18bc8bb456789621fc40ca83651b7e0b1c6dd82c51b7a0784be18195018a48b2258c1051b6a06541b28dbf0592370c1628dbd07160b1c6dd81e105764b6a1b2d82506ca36ec0828db5032a0b4c6e182cd1b7a035407684e51e2d0d9606a85551b9a139cbe581051b6a01c415d90ce81e7159c07942f9807e606a0cad825032a37440148023047612c406380c905f236ec0828db500e20aec31f84e506ca36dc0c5931b0f1d) (ReplayFast.packedGroup 6 0x16a46d9814711a2478c004951c8b5305042a7855b2c41159e0ee82b301aa03cc11d823722b21e848f18147301636cc1a88dc3031e0d9224dc8071b9a026cbee443381ce13c48f4442f8c46098a212c45111f50f7ec0f8dce87bb034c6db80d51b7e035c6e5823b1b8210cc8b94399a2560e6415642bba12636d20e4c0e91011026e6db81470136029405382bb00b607246dd8dbf1b820f746e1980d067a451a1eec09b014a016c162d5231b750aee15d823b058a0b2c91242bb81e600ac00c802d00fa19e46e48dcf09ba371c328947a839306540a3809b014a03cc11d805b00ba36ec6e388b311da1374013833d1b8637240358ed90eda1e9c20782bb081a1f949cb8db50712603c2e481c8858b36dc6df819509a608ec06382c51b760f746e1842f07be175c19e8db70822065405284d3047633c42e384251b6a5eec3e78443247e36f434c944906963702217cdc30822051c04d80a7306a5f4c6e78db90ca65b8c84097f2884b134c4778dc909ba371c33186d287bb36dc1628dbb09a61db42eb83dd11de372426e8dc70cc64a021eec23b0eda06549cb8db503920e24bf0840c858b065411d88b311da370419e8dc30eda3b642068425058907260528e590aea072445a42c599e2514215dd67f11dd065616a82d71b7623b46e140f399e210bc6e380f31b6a042c086819509ca138c26e84d71ba237346e48dcb0d2e1c243b485d711dd06560798db5032a36cc15d80ed004600a411d849b1b9a0b141ee8dd1305a13f406385671b964ec49148db71b7e051c71b4567858a126c6e68567085e371c0ca8db30b524c246db45a9858a0f746e8982d093637342b385e11b7610bc6e381951b660aec01180292d4a12746df92070b522144429913f0f561dac098806a8b5310bc6e385e11b761274014802307ba374424d8dcd2d4a36fc4fc862f05760b142b3982d240e08ec27e80c7131e3c2c6e443dd858a126c6e6802301e636d41ee8dbf2452372c2178dc70bc236ec2b382bb2fad0f762178dc70bc236ec31f849b1b9a0b142b381951b660aec011802906ca06346db91612fb2372a162c5e11b7610bc6e381951b660aec162865d1ba218fc11e8dc305920b3c6df8dbd302645dc6e587f910a64f44bdf85a8858b03142f08dbb093637342178dc7032a36cc076809701ae03546e58dbf115a0b2c162813b1ba236f43e7863f07b919762f08dbb032a36cc15d80ed05ae0b446e18dbd03320d0c90e45e18bc20b346de807305760b1c6df80d5032a36cc1698dc3033245f43e580ed3056178416382d305aa3744058849b1b9a03cc6da842f1b8e08ec2ed97d102c207646e58e872149178624d8dcd01e636d4086810b032a36cc15d80ed005e33c42b385e11ba2196cc16824d067a459c0cc98091b8517862f0842f1b8e60c4be845e1893637342b381951b66008c0148dcb22c236dc0c68147085e371c0ca8db3057603b48a587bb00ea12642d4ce771b91159e01180290476032406b80c709de372a24dc49b1b7660dc0798db50b2e16a42f0833d005e126c6dd82d3049a33c4086810b0cb61b0c6de80731ba218bc0ca8db3033610bc6e382bb01da008c8a587c10cba214c6e5848b1176159c6e496d5135a36da361d331235a1deca2745e1893636ec2d482d3032a36cc0cd842f1b8e03cc6da810d02160aec076802f19e225c43e888530bc2459c0398075001a36f46e4848d0c5e093434e83630e1117862178dc701aa1b0c2f08dbf117e37422d4c49b1b7610bc6e38023005208ec2d4878f0192035c06a8dcb1b7e20241638dd10bc222fe31882571b9d1e3e6e1878f085e371c07681951b6616a44b887d110a61f2c24d8dbb033603cc6da810b057600bc8b397f7001a36f424682cd0c5e4d8c126478f8b5210bc6e380ed032a36cc4b887d110a6126c6dd819b057609542b38dbf090a035400691668b53126c6dd81951b66066c2178dc705760cf4c188dbf1b82035412885671b7200f403387ab0f1e47cc429862f2981159e12c9804893716a46df842f1b8e22fc6e8863f0ace06546d9823b1202126c2f0833d06864af46e14567832a36cc07682c5059236f46e183430ace25c2480c0f302be36d245fc5a91b7e06546d9819b01e636d415d80ed04760b2c361982d22ce22fc19e83431b6e370c213815f080522fe2d48dbf05961b0c0ca8db303360aec07681472295197e31f83648b53035424dc1951b66066c2178dc705760d9431f86351ba2373cc1681951b660aec0cd8dc101e636d408580ed0476452c8b38147067a0d0c6db87471b86108c1c382d70806097c8744365a6365afc24640f386ca03cc6e881951b6601c42178dc70576008c014823b05961b0c24d80c701ca03a46db8dcb028e135c8a6449b81e637440ca8db3032601c42178dc70576134c27b84f10f8237246e58853089a127424243659b7e03540ca8db303260aec038890122a6460424d8dbb0cbe37041a18dc3067a0d940a680310036008c014823b0b5236f445f849b1b7607840798dd1057608ec678876504ea0e24201841b0ea116a60ca8db319e208ec0a6968d01e637446df83650cbe0cf424d8dbb0686370c4cc8dcd01aa064c15d807112021f0444691530fae03b451687530b5215ec9224a2d8476103434d83891491266601480230062006c017876d2f9a401c2064901832a))) (q (ReplayFast.packedGroup 6 0x8e411d8157092a4e640638dc305a2605a0abc7f3047203540ca82cd1b760acc23f8dc709e6372403a91530fae13e46e693cd100a0aec6e584fb1ba21b7c175840f018a09d46de823b0d86370c3c3875308164d6419e8389074608d46da800f075e055a3c3c239059a36ec15980d5032a11fc6e384f31b9201d43e088330576372c27d8dd10dbe1afa361c239059a36ec15980d5032a11fc6e384f31b9201d43e0888d09f237349e688050576372c27d8dd10dbe0bac2078755118e169c6db85c928e909d615d8dcb032a11fc6e38239059a36ec15980d5047601cc0f0939b27ae45f431788031116465432f8dc508a251e424a8dd1018a1b7c05482750d7e103c1e5926f1b85197e01f84a32fd50aee23f8dc709da017411c82cd1b76035411d87870d864e646de82bb0c5e42ac6e2803f0cbe21748ca87f300c6196490a465f88fe371c27682bb0c5e1254223865f1b92065425644af831a36da15dc65f1b9211fc6e384ed047601743c386c3273236f41668dbb03c2065411c82b301e645dc3f8918110b609d41c484af0aea053c15d47878cbe372403a847f1b8e13b40ca805d04720b346dd82b301aa08ec404939b0f0e22c2404c239059a36ec15980d50cbe372403a81950f82218423f8dc709da18bc24a844709591e1e0ca8239059a36ec15980d501e608ec48091648d87370c0ce818f1b9a177c6db465f88fe371c9be862f059a11fc6e382390cbe370c0ca8dbb0566035411e98388cbf11fc6e384ed032a017411c82cd1b76035411d93991b7a4df431798110c9b15642b3c5511b66066c6e641958a1e36cc269847f1b8e017411c823b307a37442b38dcd09b2137c6e58dc922d606548fb456788fe1f52287d82508ff11fc052856688ff03cc11d864d067a493c2b3864d0a1e370c11c82cd1b760acc23f8dcb0bc203543c3823b033606346e68db71b825feca734659867a03cc11d8131249d193623f8dcb047203541668dbb05661784428849b1ba21e1c24c8dc522f213046e445e18c7e18d424d8dd08acf08e41668dbb056603542b38dd109ca197a2b3c47f1b9608e41668dbb0566126c31a88d71b921a6c6de917722b21e849868e7688ff11fc11c82cd1b760acc06a823b2fb2178424e84d71ba21e1c31785671b7a01ec16880c700b236cc32686c3240d19360cc86591b85159e1668dbb04720acc26b80d5093a1e1c31797d91ba211fc2f085671b860b5c32686591b664b2c03c97c88cb3066c32c464d859a36ec03984d7093a08e415980d5240d159e1668dbb03c201cc26b849d04720acc06a920709ae127411c82cd1b760acc28782350ff245643d08903000e4b82287c1991b660cf4be243dfafa2371a174d199270d0b3617482cd1b7a0b546e8823901aa5f3c6e786dd2fa646246dc42e980b608ec1748dcb22d6372428783df1b8d143e1748dcb00b608ec27680c7005a19e46e7865725b10f7e1748dcb00b608ec1ef8dcd09de031c33c849b1ba2373c27782390a2a5fec2b3864c87bf0ba46e5823901e608ec1ef849f09363744287844d09ba0adc06a80751c961f021efc4dd00ea0ba46e5805b047203541ef8dcf0936374415b88bb23e600f4326450f915a066c92743df847208ec33c80c709e2374431882b711ae0f7c6e042e980b608e416c823b2f9e373c33c84a7018e143c4048dc705d2374445f84fd09ee09346e68dc9067a22b4bfa89a5131e000c42987ab07b9143e6e7850f0926371a287c23905d21b1c6e843dfa166066c6d94239847236fa1eec49d2fd508e611c83de85f3602c6db4239896208e433c823b0c6618d46e88dc70596495a11cc23900b601741ee8dbb1b8e127c6e0825b1b72077401e80670f4221248ac8237014e122a11cc2391ba219e4339823b05f226446dd866b0a1e21340638dbd07ba0b2403991771b861fcc2a8983d279237324c8c2f90cf208ec90484931b8e093c6dc83dd13210be617c84b09323127c01e84d3274d0be611c8dd104760b04287884d1b7a0f748bb91590f420be46e384e510a10be6c0e82f900cd143e16086790476031426983dd10a2371c45b84f909e6372c6e68dc90db6129c951850f032e06740f08db51b8636f41d1829903ba36e2428c49f0f0d08e633c823b03920b2c6e580c701ae129c26984fb09ee13f46e38dc91b9a47f403a885122f6214c89f87ab262e00f46dc824f1b761b2c079823b279208e40358dc3067a602c20584271b6d128622884591b8a3724250916892e30adc8be4901867a23ee1a1924e8ccb1364c0a45e19b8e36ec15980d709a65f646e884f709fa37246e68075089a12742f0917d22f612122f0c0f30476066c6d9898f10a2214c89f87ab0bc21992476c1911b6d22fe6e884f71b9213f46e6807501ae134c0f381ef1b7236f415888bb0f7e200c9c348bb915a4c1a404cdbf0dce035440481e703de36e48c48dbc901313cc6e484f91b9a13ec6e8824d115a129c40448ad83360674c01480980ea0adc2698fec900f051cbfa47d1a58237323c7c0c900cd178619e81408acf00f415b80d51d82019c6dd87a100b6466411d82b7270e3b046de89911b75126e6e783df1b7e370412c8dbb04be36e42198db709e21d1c24d85e10ace371a361c69b0cbb01d46e445e18ca242a447d869508ba18aa2b3c74705660354079823b19e2159c31786950bf2) (q (ReplayFast.packedGroup 6 0x456411a833d047246640ca8dbf04e236f411b80131b660a9c99894b1032636d211cc0131b6600146dc81dd03b61e848ac82351b8200340ab80c9028e19646db889708460be20edc0051b72077401e800d002636cc0ab80c9016633c40318067028e37046db93b101ca197c1ee84a71b7e37146e38dcf0c9a1144854854d0c5e42fca408397297100160098db302ae02b407982bb028e36dc9d883430f42197c6e280050ff244fc42981db00e601d46de97431b91076e0ab80131b66051c6db93b1019251a46e685511b8e127490683dc800b055c0098db30576051c6db93b106861e8432f8dc500aa001443280e51b7e37040648237046a18bc32c825f0472373c6e388ab0dce1284a3c8dd0800b197c6e28157015a02ac07981db000a00d41ee84511b8d0d0e00680131b660aec6e081471b6e108c0ab80c919e2456417c88970cb2064c0cd92151b6a37346de8e41074649e4b1542f980e601c40058dbd1b6a38c411a42bb82ae03240ca8dbf05f2103c3d281570192018c162800105750be60ca8dbf001a004c6d98157016208ec15382bb0326066c0c68db51b9a36dc9d882c50f4245643268dc72fb2374476c876d067a102490a87fc858b055c0098db3031a36dc9d8819b1b9a0324035849d0fa90aee0ca8dbf002652fc6d942a7802636cc0ab80c900e601c404e8dbd1b6a38c48a34195801a004c6d98157019203946db818d228e370419e8421001e01cc03897de801f004c6d9815701ca36dc0c680c9295900360098db302ae03246e18199001a36fc0728db7028e0b14c17800d82ae03240098db31b860664006917d0fe61f2c0ca8dbb06860a9c0079460832b06540098db31b8606640ab80c9001a225c3d082cd1b8a0aec01b803d1b720bae0f38157016202b405580f3049a18bc01a963d08a237241298dc711ae373a15dc195002636cc6e1819902ae032400688970f420b346e280f3047644ccc058db71b824ec412882bb1b710b3601f82cc801b06546e180131b66055c05680f300e601d4000800b1b7a37240068db903d2283c6e282cd0f42456415397d31b750b360ab80c901e608ec32f806327620be2006c009002636cc6e1800d1b760d0c50f87f521825182006c1571b8606541668db7276201cc6de800d00020324840862f1b8209646e786e7094e019c3d087a910922164406888922820bac3458dd10d8249544c542cd8002004c6d9814725f906560098db31b8606640ab80c9015a03cc19e81951b760b340398075001236f46e481ef06ae37145078db9075e4ec46db814706c90ebe07980731b7a07bc03a8dc902ae02b45078db90012000419e80131b6613fcc1880eb05761e843e394608577055c06480b300ce5fc415d43658266450c8f14357859a0024000833d002636cc0cc815701920d5c6df80e901ca372c6db84a3028e4f740324357859a002419e80131b66055c1ab93b11b6e10448e2435782ae03242518dc10cbe1eac43682591b9e1b9c28542cd802636cc0cc81570192225c3d087df06ae0b3432f8dc486af004c6d9819902ae372c9d880e91b6e36fc2088dd8859b004c6d9819902ae032444b87a1016602b405580f319e213fcc1880eb1b820d2c1ab82751b7200f4bf891f30577371c253878a84eb079c9c84195802636cc6e1819902ae0324a918157002636cc0a38db7045e370c0cc80c901e608ec39988bd047a0dc46da862f0e0e0c4c84981950aa2511a0cac1572762004c0648dc726d6127490385890cb9004e0ab80c901e608ec00980e901ca372c6db819510920d9413a980b100e37046dd83510ab2370c6e3818f057e1274741427586ca06548ac8157002603a46e580c9016602c46788275067a1ccc15d8dbb05f648541668dbd06260ebc16082bf1ba2370c34c83f90e125ff42af8dc6875f0aec6dd819522b209d419e92151b7a055c00982fb059a1ccc1b280e51b6e032496a82351b72002c12d88971d52062c97d436582ae158400942cd857636ec0ca915904ea0cf490a8dbd110a055c00980e51b6e03a46e580c9053236e496a8a1f0ac2028c1608dc31ba258ac3b687531b9a172c2d342bbafca09d600984b1304a06544248157002603946db80e91b960324079849d09ae3bdc4c78dd11b921a6c6de82b90f7606443e84195802612c43d08157002603946db80e91b9615642aa8dc71b9a135c0c88239057e37044258dc2802760946df82751b760acc15d87a1109245640ca82cd0bc208dc0098488859b0aec3d08849032a36fc13a8dbb0566055c8ac80f31b9603ac26b8485002608d419e9230832b0aec3d08dbf04ea36ec159849d1b9617842aa81951b990aee079823b028236fc13a8dbb067a5f1c159815709c608e40c88db7276212741ee876b000e4b843fc423982ae03241b285e11b96127411c427581e608ecbf281408473481c00083dc832b138c42481570192122c246849d001a4ec4476889682af055c23f8dc70a1e159a0abc2bb1b96065423f8dc700ba08e41668dbb05660354079823b04ea36f40ab8dc5007e128c32f91f30f4201d400591591b9208d4279833d273223ec6e1415784ea36f403d82bb1b96065423f8dc700ba08e41668dbb0566035411d845102ae45f403a8dc909e64e640638dc305a2605c23f8dc700ea372427990a882af09d46de807b0576372c23f8dc700ba) (ReplayFast.packedGroup 6 0xacc89947a58206473a3c5c7112c461c223c3c5d11fd615f23b5c59b27b215fa04dc09b1bf61dac342867f19b91dae6fd8ce30c1237ecaeb46c380660a1c16888e08d83181c11d46bb8746161a314d32f0c51199e13f83b50555157e092855e8ccb0de41b54661a74243dc8c3465d877e588c19c465988ee15222d3c3c30301143e2d3850f2401169e28787150b4e193666086a91995178630084910ccd169e38a871917c61c5ca968cc68a1f1c542878cb90e2a332c2d38b930dd61784558873d1186204419281170ad6326a2f0c7150d0e31f22d3c7190e2a2f8c185871114361c5c6638a170e261b2436385ff2b02589c2d382492b660da41b68a15217a58ac96545a78e321c541ba8be28acf0efc10c96fe8ac30ee41858a1506e646cc21e455f844a38fa28ec3b7074d143e38b87190d8a1b343658cc317be32d42d9877925924d9c2008a0d14121aacafa8b30896301f427a938e814f029c7108e050516385a24dc2c323b911fe77f81451d390f7e1ef9363093611fa1efc3df299201f4244836701fe0ef4211816b087e1d2c3bd88ef0e664d8c9b5913106261164b3281270ae512be55584a18d522aba24dc42307be53240cf83bd087e1224a1384c50a9215ca245c1ab212511fe1898c6887bf0d9c1ef8313062e11fc84944898dfe1c1c1b5447f833e095c21d44238f020ef49af43df88460ef41ef83af230a095c21e87810bf23be42b944238e62476a1efc695075f1dfca64946304ae10f21ccc6052b010e5e15c939a86c703a485b4357a24614fa1a1c7112d590be6357896c85d70f0499e42cd897e1a7a162c0d9226d0556b8091a704e61f6c0aa42bb8d522f92153ccd30d52336a13ac27f0d4909c601a8607050a08ee25d86a48473084ca6b4237806a422411ac46f0a9107ce0478477099d076e1db9404832b1c1437e836882af087473f413985ae4eea099c0d912e103ce5398a8907a20f4c54140eb877a1102053c0a71fee0a447da40a7852a0a347d740a5835259b2051c0db259902761dc8a408137288c77a8dd31925004e027963c801f1b4c27b86a4801301dc1db8008801b034c9844009811e59aa002c4b52615000e0068dbb3062003c19e800d1b76002400181571b7e03ac15b82b1000a37446de8dc709364204c1386730cc252146e4400f801a36ec0098db3001236dc0a3800302ae032404d8dbf01d60adc15882b5000a37446de8dc31b8e126c0f7849f00d6003c3d092511b69026e0068dbb0006004c6d98157013636f40f9882e8137026c6e1800d1b76004c6d980091b6e051c0ab80c903de003c6da8e672441026e0ab80e91b9600346dd80131b6600246db81470006029c05180c91cce018c3d0915b29ed003e8c9912a801b370400182bf1b860b046e88157015a484c6e582b31b7e004c6d980091b6e051c064800d1b72478c3d5886d04c2373c253800f301a233c6e6400f8006004c6d980091b6e051c0ab80c9001a36e48f187a10f8e028c19e8138801b000c159825b1b7d0026001815701ca36fc15a8dc3056236f415b8dd1056636ec0538009300e1e82004c15701ca36fc0028dc700060acc6dd97f13001001600182b51b860ac46de82b71ba20acc6dd97e1212d000e0ab8005001a371c00186652761000e002800f02ae03ac0048dc91b6e00346e380131b6602746dd80030f421f1c8ac937d0c5e5ffc45a4009802636cc27084df0011000e6db809d1b76004c6d98147001e055c075809b000a00346e380c900c60b340018dc5215618bc28e96b6813b60040098db3028e003c6df809b02ae0324058823b23c61e843d49199101a02746de8e5d0266370a04ec7a9101a1e8442c800f1b7e026c002800d1b8e055c0649081212e18bc32b8dd11b9e1b74bf188c7081e370caef87530d75003e002815701d2003c6e5409b800a0cf404d8dbb001e004c6d981571b964ec40748db7116636fa04dc33d014a004c6d9815701925f4c6dc800f276236dc0a3948323c5003e00686651b8d00360098db302ae135c27284e31b964ec4004cdd101363732002c0051b7600340098db302ae0324058823b0012051c6e08db7069e094421193b101ca36e4aef84031b7e003c04e8e3f070e03cc12c93a31b8e373cbf886e70f42601c3db40f3813a00340028dbb0012003c0ab80131b66051c6db80e51b7e37041a784232bbe09446dc93b101920e1c12c93a31b9e425c37387b6813b00340028dbb0012055c0098db3028e36dc0728dc1069e108c9d88ed91ba25f443ea400f802636cc6e0834f02ae051c6db842301ca4ec40cd8dcd1db219341ef8dd08013004c6d9809d095e027416287a1109246640098db3032636d400680051b7600240078dbf032a0d6c1b1864d1b8e03cc6dc93871b7a07bc1cc40f382ae4ec405680ab01e633c413a84971b8906560ab809d058a1e848cc80131b66064c6da800d000a36ec004800f1b7e0324058823b032a36f40999800832b0744998413383be09c204ec00d000a36ec004800f1b7e004c6d98157019244cc01b8003007e00f48b18dc51b720cf41754009802636cc0ab80c9016208ec678807300e2027400080091b7a36d403181ef07461e8489587c70266464c20f928a800b00340098db303b61e9c3f28dc1000a103c2118db7031a3762002c23b000a36e40ee8157019202c400681db0f42)))) (q (q (ReplayFast.packedGroup 6 0x52f4aac49658e321cec461881100b60c041918965238d02f605e9317294902f605e93178d26009ca6940bd817a02eca6d840b1362009c99e94db00ba016c4bb89e913a60f44b009353262d4cf699e9584a6a75bec4ec533da94e009c4bb89d90cea4c5a993d57b02294c6e2f79572a62f016c02c96a6a613017402d85ff0d8a436a983d4eb0e064d3a982c1d12bed4bfe383926f25fb0a141d652fb80a655f2975c27f26de0eac37d8705062606c43a89217266d378638483a52dd125c61d883e92a8e25c2485cde1121641da974c2532ed94b8634f86a505a25ba2756c6c51d59178e23a85e2a5b71c34a989006a5ab1c3cb0185451cdd17f62fe81e70c4d3e76018802323863c6cb7f4f1fa08e40ec27192d4801b41bc83e90731f3a003478f52d5a0763e04822800d1e053e5603c8f948153136c05452d18e961d3c22252cd997e166c66852c1851637fa95ec3c305594aae2019125081937be03780751bdd147628e9092a54702d45158408a51742242a4527987a6301293bd5812d1d49c6384926f8a6614c401a526d81ca109c17e525d8bf2495e8a08c68a4a31a4c9d4524f84ea13dc99b5249986e324c64a8b8322263032922c9892d06476a921c60704fa1a8291fd0810d4148be1da827f055148b61df942ca44f05146dc4eb580f63ad2912c071244d488606a82b709ca44ca90ec0af01861452909d0dd2ae24d3a908c3b1074d423e845908f230d3b7e0c8819b1dbd48361b08a0c93fb41244fe8fe0a40f2d143548b4e9fdb136c7f64e739ce6000a8fbcced19de19d467351ef880a550c9c051eb96962d3c33a8b44a3bf1c0c34f51dd8ee25a943b951db8076034c0a48062a3b301cc158917ca39f03a428a51c59dd248444c748ab8ef652621b9d3ef07de0dcc45551c386ea4dfa8dec7070a4e14a4ad982eaa367490c7cb51a58e021c1433451a184fa181cb42519d8e5a16bc70a5199843a3aaa4a3c14d128d07e630381f89323264420a518da7fa502a8c4c5ff21a90aee15d8be6a30b045c89151818e56114487b8494a2f330cc8b6c6a9186d1fbe3fb916d0fdd45de3548c1498232eb46085171ac3a00d43038ef8a2d312ac1379298a2cb504439e51638d5230fa8adcbd10d522f5248cc891106e06f488089190ba1251e4a384149f9314143438fc8a2af0ae40f08272a29b0f1c182908b27724fac46188cd0286064407787ed104620f43e590832db6104c3f18073056249dc06c8e370b32070a8a3c415237a46e28a1c13d021d4506364930a9017015492442e5841a086c01a41c781b20b9440581c6a247448ca054b5587a20f2c5aa4b6fac9a2dba798c3c72db52e169768b849cdb39b40a28ede9d8b3cdc7948f3111663b1288bc7350ae5443e2fc86931ee943fe34e87089f1b420412682d512d92ff60fd8f8c95df2bbc5fe47cdadb60e3472c87cd22ed43de2e193b2a1d30f4c8814e678316399a6e0c0e71b81390e0ce8e429c0b06f470250d7831a5eea86ac70f2f51433e1de952ea1670eec99350a580e65c22035c0d500d526ae26d89aa9fa70ef47e95097894e5fb27fbc0e91b6d125e26b84968a1f172428745e18e5e17827f5c0e9257d3ed60d091729f5f02d4ba04f8386f25c5a78cc5ff2e153c5eb9597349e2b032cb704f0d80725be2785c72f21a9008601680209bcf01bc6f34169834e05a2782c693222d3c0627a96529def0edcb354ef58a564c12779c3172c593b8626d95a882a71c5c0a94ed9aac656da760c2b11e31008600c80209d671c44b1b4e838e6657c20ebc78103ad116e228845b0a9139de34f86a509f63aca540ca8104d539be028910e9ccf03340e14e5983265bc2725c3b70786591a1ccc05900f607a407e8051006a437c0d6839f07324522721c2c323b110a60d49398883b107421487509c831bfc7374e31833a1d54a0a4e21a99e40da702d639237a44426fdc5cd0afa13fc25584c89bb3164c6eac1750999374e23a968b0c4a1c0c2fe8549259e4bfa6e8c81d0689373e2f785f5108126661bc877b133137362cb90d69b97166c8fd4dc98e46542c128948a8497092c0fc4dc78a32502c2bf8dc58222568a6e1d7a71199370627881388c5308443144dbf85aa09aa6dec3bb05ea4d4a6ddcf83028e3c126dcc06f0196544a6dbc4f10a2936d63f887af0fed36ce25d86a50d461c0c3b1858c99e34c1425e80c70b7e58d2663c6c52615325e083831c98d31a9434f8bdf85a21b4a54ac54711092a26039919c9507014cb8a407f80fe37546eb4a738bee5342524c0e503b12906bc092e4945b0a140fc4a238aaa49f250fcf63028e3baa50bc263141b0b4c1264a0986ee4b424fcc693265926963a18750933322ac3b94991a1fe0d124b8c3e9115654d2481c305117124062de935091f7184445c48ed84761c0c4a148d7a82244420cac1950cd1233e44284d0918f1a0c3408c96917f1e043a848bdacde510245dc18d038522c6280859d29391b3e367876e915b19dc38b918c91571dec21f843d2d4a1dc2446c05d2c5d2216029920508f901fe03f8dd51dc20a54779485980fe0a347d54851805e00cc9b4847c9097014c94f482f86664e92404c6912751201eb0d873a8ffb1e04a2847f58e521dca3efd25d0ee51f6e1e383d318751f5626f93ac87bb0f7426b94ca8fa3060c02581808f77014402681848f6f) (q (ReplayFast.packedGroup 6 0x5b724ccc01707de2662420cf8310822f1a481d6dd06fe0bd410c826c908b30243408c0c86e72114b9c80f9108a27341b986a918f22e0c423d18515390dce4e683b90d5231e44f1837317961c6428c8737118621c4481860f120d211607c8c751912200c5bf8845178e3a4c3628c852c262a62422cb7f10831c648e08a9890071dec32040f981f25d22183c093055503e618389cb060e27343548c93186e03e4339809b0c263c641249565179503e63548c930d5a2c6c28c80f91796159c5c183030e7a407c461861913ed03e607c8719191a1ce43629721118609bc7c746b397961a045e64309986e1a0461c430798ea30246448c3313be2f1c1838c85061219cc321c2491e310c2666384ab0a320c242cb857d203621fa184c6c50e5a44d43ba8c7f078a517c54c430798ea30244ef8bc70e5a321c644851913aa3b0c38b830927be1cdc08888c32dba1aac438887d060e241c3598049108a15f42c18597029a1dbc3a685f581260612184cc89181231d44ea86af0d560c1e38b851927be1cdc46188c9104621c4451890700920c1c37785f50be611ac6e7884701e2200c1c78393079209ca183c8b90c860c2418384491081277e6438c89060a0f1c3558b172116230c4668823107a0e344ecc41304de0b64a1c49d387720dca07cc7170bde0c1407c4373802e1cb41b949d1981227363548c0c93971aa463c49bfa0da419c2bd8f56932f0ed4975497784fe53c413a494fac92038417e4935926a0e8c4a1493b89fa44ea49ac4bb04761a8c2ff9290924b005c9378e75006909c62d787030dfa163434b836482cf005c4a1816704e123fe3848629802e41c229cc6c50c750d962d7938c864f005c10795b30c0a49c217cc087245d045613782f8817f1cac3af8ed1288d02f6362944e80bb427c9a7405ba20e175202cc0170c51009eb398186804b03541b24023802e0494b124017817e009401180170702009c1dc8335022a165c7594017804a008c00b944300b2009c011805b00ba098c17a89be80b3005c012869300b101763a3802480b30094a218022804f008c0128385004a15bc0138025022a165c4e88327017a008c02e805912ee15b439285691d66272c28b852b126a273408885390b3621bc4f49567132e0c1498489d90e3e1e442f78f0513a50c9e05e81fb004a017402c856f0ada1c9408a85970ad2145c01388ff139625dc4a78117292a4ff419340bd817e009405e8114844f04a4b2040bf804a5bbc01140ad889211a2012c0250046009c17a89df0d562492012c025004602b4012926729223d9a056c0bf015a45fc28a40bb844e0ab2012d37b0ad64dec0118025004e499c1bc837f12ee3e1438c85230602546c013802306f225dc1bf8f850a9202ec23a88e313a64f04af140bb8046009c1bc897706fe465c7c24025a6f6017402d8059258e148c49d80170ad209ac1319317004602ec056802529661524b739719012658343bd88ef030924ee01183b9067624ec11089bf804e26fa963d267004e044402d826b04c619cc0fd92c712ee422c4618811064e3e1449d8221137d4dee9338f6726f502f62cb80bc9ecf008c0138f6706f20dfcaac8977129e1c6408b91c11f9a27344cb95c90ae54b1e011805b00b24b1ca4380bd078a5b2c4f4537b8ae6008c8bfc781077a45fa9afc1171f994a5e09482eb0e0e1522759c05d00b253d24f2c131033a4faa4d8c70f247924ee011805b05ea3aca47bc1290a911d061db893a8cd7135c24240238046009c33589d90e824a5c1e0838313ca26c41ba897721162304846871113be547c4f488f7264f48f42b952978046009c1c189e513620dd44bb908b118242344ef951f0e5627a23a0c66b0046009c4ec8741070e4a5c39988f6937f274c35695e291ef15ac01389e50e2e1cec465889500ba01644e889bf0a4623dc2b45297804e1d044f28f852ab251f47b345ab8b56511a3a0c0231f0a5564013805d00b21d1c3a094e10ada25dc7b395a5022e205443b940b139a15bc29593268cd7009c02e805b0cd64d7c94b926691eb0864175466b804e23d4335930913d123d6013862f13be23d4a6c535f8d22279247ac68f13b119ae02d805d0cd61abc01389b1211e424447a8976a6a70f1cb2e908291c70f0c9bd441791c6105a04bc09700c93f963bc95889d6708641314965861a56f22e7c711041502f602e805b00b239049b54023817a26c401184631d66259499e85731ece4c5c0889267004e017402c85cf1186208c438940b139a597cae485ab0a5605344cb936b1e6225da2e7c027211625dc39985ce92cb3acc98b8111017a499c7c289651e863d9a4b2c9b11f0a02f493380270ad626fc7f2896512ed3ace05e9267136202ec0568eb303b14cf609483c10a921c1c19b4eb3836a009c7f28eb312ed3f9602d805906ce5b141e2802700ba016c20a9457107219cc462967d0e761c5c4ec4eb3804e4ee492a83c5259227a2011c0bb1fca008c05681d900b2016c720805d0bb64daa011d3172d8a016402d8e410046556499e85471d6659ba99ec0592a193f967f281b5017a499c01389770e3226c439d88cd107a230c43880bb015a07642ed933d1ece241c4e696c9278627a4b1c8996a67b3f9405d80ad0ad607627f2c059262e3f947b385472a1a55627f2d317022202f4933802712ee1c647f2531780b2) (ReplayFast.packedGroup 6 0x231e07c8c8b118e32525ffc73923721c645e74bbb86e60864b9d80f90fb61cf498588c3119a0b64411883d060e104c1378c3b17765c045ff530b91c60dca972cbcf179a451c5dd4bad8d8e1b2406347db975a1f6c5dd497f807a25fa3edcbad0fb62ffa608c6c728e613cc9854bad98220f1c5d68bcea17f4b9485f4971837a4a4a1c2c38512e14f7629189b4a38f1b8c8e353d9821e196401a53d785de0bdc06353d5978e4f463548bcaa77b1ca43628774a757056c9cb52f18b86031a8bcc57b23890bae3bd842723b903e617583bd01f21c3ca1043ef87de5e2c9c746cf8e56170c3674027804e06124d8c3bd1331116e84996ea85d70bac07c845b10071ddc0ed445b88b6200c22d96dc890f12ec9fa445ba2f20bac1db80f9090e324c54e845b170626c464181bd27564bc45e553aba3621c640fd89f7238d26c61db89b0a49704446074487890e0bac35483b71912492c5e392f184fe543a925c301211646c438c94171ecf23340fd8111124f20f4607448785d61aa407c8b7f08b70c3447a42eb88b60bac3bb93bd01f1116e1758777190e03e4b8c96dc85d73d9c17589d727f60f0c356892685d7116c24382ea9b9f204430a8322913b12ec66342eb9ece0bac22d8dcf0b2e1aa44208c0d186e324c5c18a9d1906024c181901f249607ec16c92bc85d7116c17584878ce6026c2a889dc85d703e48de80f908b63d9c6e781290a92118c1e0870f090e4c4417585ed03f6186c44e88c90e7a5ce26e7c45b1ece3224619873d1196225463f8597221a2a62243cc07035616f49ca445b890e373c22d4c0f91264eac471445b890e1cb422d8f6701f2303c97881210a8e21041e1809329d248748b981831202424a978c523259e1c3c11a93090e12210444986290bfe51d424a8ff2981f30246448c87186631fc54c8b7f0e7a06f418188cd203e20f40fd8df908322c5c4fbc2d911c50c1e1e18306911b30246448c8718662f1c4fb8b7e814b509c3ef80a50ee5121e07c872b0a4603e438784870242049c22d888d006a4f6c8988e6f070e5c7c34a8268911b1c3c368d7811f09121e22d83871ece03e438785490e565b5c24386d10e9a0f0c3b787df0ee60b5c05781ad05fa15a4b9184250cc6099a368cf6701f21cac2a493cd0da2223460792ff08060b4c1648262981f1dd4212866304d122363959723092a4c7406280c30805121e1c381ed00aa08b401a83c31126024c3689475030a5e0c0ac810b090e076485f82f704d51b469e6856888b703e409491c301f23d9c60783c102521c3c8de85490e564c749e6856908b61094a3c92f10cc62234027805525f6061c13384fb01ca1b447ca53cd9da25b3a607c0f927a24f32422c845181d4f4609491c2a79b03e41e0812925fe100c06280b11ece54ec0ec967b1da2061c2a484c50e5615a422d9141092936fe1658dbea77b5c6442053b9a76e441c06380e3030d4bfe0d4954a9ecf15ac07cc0f91ece0fa490c92ff070a4ee297fd2ff0ae54eee90c922385f6488a97fc0f92b963d9a00bc01725fd4b5600b92d4a517005c9454eb5802e3ad27cac0171f2949be00b926e92e3005c4b85277802e49da96dc01725b545c600b91709cdf005c73751bd802e46f28eec01723b90b9600b82e4a3df005c8f74e77802e39da9dcc0172a7933c600b8cf09b83005c6e04429802e10a26e9c0171ba5197600b865c8963005c2584851802e21423d2c0170f494ede00b9452936b005c4da478b802e1e2a9d9c0173031002600b8008a2d7005c8b54013802e004a9c8c0172721283e00b8a0e8393005c0e44139802e04e211bc017046d4ec600b977ea75b005cb0453a9802e5df2997c017265d310e00b8c42a00f005c8035223802e488a9d3c0172de94e6e00b96fca733005caab5397802e5aca9c7c0172d454e3600b96a8935b005c4d65387802e5a9277bc0171ded3bd600b8ef4a6ff005cb18537b802e58f29b4c0172c9d4d9e00b9658a147005c85152ad802e4ab29a4c0172c454cfe00b95fea633005cadf5317802e585a984c0172c394bae00b95f4a58f005cad95271802e550a933c0172a9148a600b9368a30b005ca22484d802e21328b0c017276d44f600b9398a277005c9de4eef802e3bba89ac0172631441e00b933ea113005c8b04f1b802e3c6a838c0172451031e00b80c6806b005c01a506d802e42227c7c3f925913d9eba48f670eee1c2c9da80f89f0b1814ac34f679ece5ce47b38f8f01f2558c1db86a9190631e428c8f8510813d9e7c780f92ac60edc6448c8718fe31d428c8f66a0cf18a499b501b8432159c71f9583178d3e3e00b80f925920ff41fd87790b664d9c90093b51f5e516a7c2c09304fe44f4a87908b17953d9eb6e8093227a09fc845950f178d3d5e2d7934e9d671aac58e4e93a6920d9273ac7770c81184e00b8093112653a4b5d89ad0309182e30586130de5373e3398643013503e648080f891db053413788ec93331cb44cc4c398d5231ba4fbc3c70e320c0c88f915f0f325cfc088814d05c206d42d38b1693d3241c2318dfa93bf0f0c04996bb030a12aca8c49d58bfe5a6a481c26f0d4103e607c884706e5200e4018c86908f1ddc38590a086e70dcc420c6a910071ab458d4373adba321a07cd74901f20dccb9d8673108a21043408803170a211c63c484198ea321c4818b7f1082))) (q (q (ReplayFast.packedGroup 6 0xef41bc8999139e33945ff8c228c8723b43398c5b156e2d643218ce496b306f470291111846232c4668895107a4d748808cbd078a1d02476cb59078219ec33c91c30ace5bfc78d88ed0ce609247854b598e6a026c5dd837916b21a1c39a8673049221144638b7f17ff235c0fd8268979f048401a4bcd82424a2a5ddcb590d0e1cd442288c71866381454c4b7d879642425accb5907c61d041db867b0cf226644e78ce119761c542cd879f0db643625acc68718661a1c39a88c715321c540de91c6968f4444466883d21222d0636e8412939f0f8c1bc9392813b0c2c04e89cf01fa0db250ecc7f0d0e333a4e8c6ab168d273e9638a1493971aac59249b58d562b3a487c463242523ee66786ab167123b63558b40911b3c64765971e8f9b0ed4b5e4309872a0b8c1d883090cf2026c3e683728fb71e94a68460b8a5a26d22d1c707259d0c261b98309179603e43058bff1186204417183950fb6168c5c147db84fe4e241d8830d1d2229d41e283e52276101c25a93e286131aa418482e3072a0dcc04d89d707621f3617a827f085a18ec2ff86a52712086c36384b9255a4e62184c39505c60c241b98b7f01f22ffc4618811178e168e180832303f63a12184c0f90c162ffc1ca837311824234643827f06123a44abb8c84861309fc31d86af2c8a3a42171d3d501f20e5430587db111a0b8c2d18681170a0c243e688fb18f11f361e886810f9a28722d1c7db0c164f5407c8395121e45b48dc88c1211a1c641e891871dba139c47689e118f2168c3568799228e0adc16242e3911a1f6c30593d5072a03e4171890f061223ee47d9110921f058c1db91b911f630dc3558b03121e0f1413f83aa921f46e4460908d080e3e5c357863b186923ee460908d02c600841db8edd0b2e4c9438395bd2702068c00bc7d1002d0b8e171809b0d022e1418486ad1636024c4e842e3a2da46e44608819211a1c641e891871dba139c47d8c7916fa273ca8f918b0f32261caad914705c60634a7248fba372230c38c88ed18de2e0c28c830111f6462a446c39501f20edc186888d072a0c3448789cb2312026a4e5c7db22da182c48787db27aa272c8dc88c1211a0f44b4f86a9143b15ac641490f872a1f6c30593d5143a19cc04d97370d020c2463c890f211e590471f86af04a24c2a50ec3950fb6182c9ea916d2372230484680f90042461c3578373139b0c342af89cc921f044448749cda6de057c83347db8c164f541ca8c330fb627345bf49d18c76199c35781fb0cc1273664386ab162e23b43718093251207ec33348ed87a21c6420386d90f311f6e30593d518660f441ca88ed0fb631d4894859b0ad631fa476c395061a03e41db8c6b11da31d4446c163111923b664386ab20362c5a446c965270206c49e147db861a3b623e6c59b06025a7c46a8dcf11b11acebd191bc8c1f0f0c2f0c09303050e56b9d85e1072a211446386b30c1e446c5c24395872a178407c87cd077a27443ed93d1179a0f4c3548b8322be43c4356814d022217d458d47db877a03e46458bc716fe0f4c8dc915f21e22354465814d0222165c44a8181143a06d40ea8c7526ba31fa3e6c5e101f21f6c4468bff118623044088823103227343e68719060a5b6c1c68347068a053415c88ed2826235427386a9170630dcb9f8799236a03648ba48ed8e322e1c61d911f0d5a5cfc0888b1f036a169a3e6cbff1186208c5e78bcb16b24b9435590f1122206d456e8111029a169a307cc8707a631c22f0c9d1072a178430787cd0ce6026c4638ec318722eec18447cd8c1e0e544e880f90f9a32541e991b911aa230c4608597104642342b591a719060534b4f8a1d18f11f3635485e08c1f0e544e893d10bc303e46458bc70c1e19cc04d8bbb0bc1183e5e380f919160f4c8dc88d5118623042cb856b1046423463f91a72d3e053450e8c748c1b1e040ea80ea872b5cecba489d1072a182c63d8dc30c1a183c5c28ec307a60c1438a873b282e4fa446188c1022e208c40c87cd2ab5183e476860a8c1b0e546e18c7b0c1e2e143408c790a3218326e1d3d118f70e544e8860b178e0f4c63d8c71190d31ee5bf90f1022e2a62638c6d521210e56b9d89d1072a231c76186b3013619cc61c8c7117770dfc5dd4c718612178261cc3d3060a1c54847908b2526230c46088cd147a06444118819107a139cb808345239203641cb45e18d66231c6438c33211e422c36e8dc2872b27442f080f9072a1aa464a8bcb11db46e44618823234e23b4b804395878203e46458c870d560e5239bc4c3030d0e568dc88c31046275c6438bc7162e0c141e98eb1080e235464286af0b2e5c8492195f304de24941ca808d024a45ba305c0f9179a322a2f0c5e10e6e026c42288c70d66182c1bf867317771c741e983050e76424446086af10320d1411791a513460dca39bd73b0c1f03e49ea87190e6e2eec4e6860f07a62f32307cc39060a1c6439b88c310460e3413780f9179a504c51e86af0c1e31e4758972118ed183e39b88c310e2241c307963a979b1aa464a4bbb918621f44388c6b18ea1464a0589070222118c4ef83728d671acc5e345e19776231c422809b0cf219cc07c87db0c162f341b9922d1346049484893490d5e17825e6c0f90fb60dcc10c93de8c1731c46448bcd18f60c1438e85190c154f7e84886af11c60954985c5ff2bd1) (ReplayFast.packedGroup 6 0xa147485557a4061a92091c33b00fa114c091554b8ca6098aaa4c1451df9551e55f86831571048e9a48122aa873c3c8f980cb1c5118c631886330c6a40f2318cfd90c623f8a50bc77f2862285aa9ecfd9093a3f72a9ac00f0d4154c61688286aa5f1a84351807d0c510e061dc83810efe1112a91c05308f9540e06580d31bed4d862389360a99f13b48e74d91807600e4001490b9b22242a50bca17087948a691495229c433884a6795029b6b07746da974aaa47411424e903aaa3b1c1423046018e0a1804301812382460cdaa8bc7230706545a675d32f26123be25a6cceb0d562d3244fc89f0e71546e88387d0aa331cb41b2551385a653ee16a8770a9ef150c23a977b04524a2aa78d40b1721539ea0594e1920e04444ef4f258b323c92a25c5192895529e77b94a7006953663558ac8a9af035c03254d384261972176c7a9101a0bb2a68cec31cfd53061379700a97f4cf4bd18473214552e62399348a963150c29e94ad824e048499754a782be4bfc8f754a5a9d24decb06549d88920f72978c6ab165517162e292f0a9332fb43558ae4a9230b1c126548795e61aac60a48f78d6623da99fc3c728bd4c1611082169e3b42cc78e4b7d8ef22df20cac2c70329273651589cc86bf1c041af43ef87d20fba936c3bb260921460158850838b036c0e24217a67e5e8c10b4e858a8a3a124bbc3b512ed43de164926ca1671cac87b4def8efe42ca645c0f9191530ee3bc8c3a98e317ec63843af80e237ba11ac52704690dee1bd83ae8f6f03543db548585ae5eb27f6c2b71fd94ec603b93b0910f065c4434dc98d1a3722678c52b19e10f7624e83dc90b30b6442c4851803a2142a41c0d92ff1028e0c880a2847b0afc11e547b894e5d429d4d79f275107160c881c49ba75e6c6e95399aa8e4e62851d0a326bd4b9634792e4a67f5e8c99f4f5f81163d7aa39d0550932413aa29c72f0e0a514c9a454218e0e0cb4a10546b892259a2a31cb11204d51861e89026a8b70f04b0a52a3816e4a8aa29c4910ce1513e185873106ea09241b68711027a4e2c963433b843e014c19d54478e0e508611a9420a88b048c963833a90970c34388929f1096087c71f542d8b8a424aa10c30f024619649a4513b87fa0fec89d538f9d0e170c9c7529783aa59fc07f96ea93bf118c4ef422b99ca19dc675421782524a5c2a4822b042d506e0c294751f29505e2738e8ea82b5dac55b5411813a2fb433b8bf2a80313bc27892aaa7fb0c045da53f5957629f41e88a90a7c702745ea868117a14f7e0d49216a7bb397c74893d582b60a0c06353d1835e06b43b952458af649129d6c15f05c905960b293ad0b221c1cb2853ad82ca164a9c9c71928014e269af821f041e4ce29afc3c125ba0cec0929348a6730f040119349066d38c62738e30a1970f0c0af8ef7030a432c0c080870bce10aca3a91848bc711d42f14bc9813a2f2433d8bcaa64731b433d8c6e86131cd41844217842e41b2985ca3b2bcd4b962fb92aea50f1c3c9ee5229894e127c81b51c78e2a1d628dec70d247946ee4838b90a36b203c40c90d2858b422c466883d211e139c92a95cf03220b128b6c71922d9469e8798987028649528bace5117e145be0a193eaa2db0c04a0d515f81660bf2896c04d00a2061a88dc035265e5602884c26d069e099a86cc5bd288d2df62d985ea8c5b2db45d58b7d16f1185e33992ba8bc719cc2f1862d0242185a80dc5270a523b0a7e6c6ab15ad3e763558a689eeb1e0484e4f1b84425bfa04ec09d1db31ccc38686790ce617e499692bb1b863dd4a6f8ec3141e4e4422a831325c13b0e111821100693a16081966e8837106c94346178ce65a2c38686790c4a1c0c37e86169b9f008c8e14dc38e1a17e4b084c7ba25a14da638c4710c4924362cb890c98d718b4238922898771cb420085b90ee5287688888cd107a230c41183cb11ae596c8e44741943a1d025ffc5230ad12e160e5843e968f04fc0d94a9987fe031a1fbc3f507ee031a1afc70706be15a2095c3c30555048e0958122948f051c77f48c78ab239ea43ac7150b36436230bce6f0a910c9e02a8266813b2d6439a83270d0a027434088c7153a185c422c56b18dd185e38a86850e6a185c43a409d948e1ccc19386850e6a19e4339824906f2273c785809d118e21145c2861511ad291e19386810d0a320c61b83270d0a1cd446386812222232c4668895107a2a740de8e0522024d7442283c50e8231e243acb850ace210230bc1170e76405ca0b88c30c2e1bc443a4a1da672174a4e9c1fb29f525960908e6e864f1cd404d8965064e2ffc2b58b9d19462adc08b89d319ca1c54897935f197a572461149d3a59228ec1fc8fcd1845259639a809b0e6a0c9c34388c715321c545ff8b7f0ad65cdc8e0935f18ea57246044123824600d20cac73105920b2c0ca48eda35e291c8e4464387962d1a193ca1d0cf223b4321871106160f0455b8c6b19ba470c7ce96ff0e2e04440928f1b0252328c3998c3b18b6274c672832718460f8c991896519790c9e2b38389064e32f42cd9109095618a436186a4864f1ccc1858711064d30ee61d912f19ca32f4a3389fe98d72ffc3214c3b837a1c5470291bb1846165c2cd93c319792ffe1e086790ce6470cb7f82491e163c6a5ddc5ff2759190e3218b598e6a026a321c24911da2e7433c86730c86)) (q (ReplayFast.packedGroup 6 0x89c1c1860b044a026c34a8711209a083c10f832b072a529c2028b1120964b643ed43958c0a55ec1ca85e50e6e59a21cac60510950cb611383830c161a5409183330252049408f8395065a548c4288457097223843528c6922be42042788267294a4afa1cac309072a279c4e389cd085a09fc31482cb001d0cb608f8125044e0cb41e083830c161a5485e871113464bba2e7d37d24ca1a7a197c227217a0cbc2e7504f8ad6491a425d37d09da31a23edd04f09464162305c60b04320f043ed83390e0242f4aa0884b1822238c44981cd27ad212e3058219044e098447147db8c161f6c85e83c10e2204a4092811f2a4600cc10594a48c17182c2b590bc8d4f394c079460b8fb6182c1e085ff0d4e568c85d95ab08f91a9e397884a8c17089c0948711024a0cb4199860b0fb6214435395228c171f6c1e0822704be182c71f833921770c44187870507825504a5484bb2175182e388832d0252049408f9523005a182a3edd0bd044e0e0c3ed821926c238fc1ca946307821c44a3b90af112551de1e0954112160d0c2488187011a1972a31c7db04324d841e083392a820864113826104b20f041569779011a4d24a2984910d3654729b0c7db217a089c19683c107061c442ff9463072a4bbc9538125065a1c44130977904fa55da9afc0e925ce55d417e4b45a6c22d123edc2270e221f6c9af904d04a20cacab9535f8fb6089c12f904d87820ce4aa0935f011e015a3edc7db0782173c85e47db844e0cb41c189c70bfe1c443ed957a938f0c24b6f47db844e0cb4199811111ee048c1c1871104b21f6c1ca84050ce617fc39787090a2e192c8268bc315de2ef423389c68fb704942ff8711145628b43ed407f828a01faa39c2431459518e1868a2b0bfe0864216933704fe0bdc53a8baca7c31aac65653618d56338a99ec21907714bbe105957a8367175c2f281b3263142f6113838302460f0497750bb87824d7c0278026a09751cc252849f2095397e47d8dbf8d5a1aa459d49a38c0e1172327d64905f9123e23d94b888bb397c3144337a6fa4ce422e848f18d1089e1e08337061a42f451593890c9e089c11089a30ade1a546df88e0866f089c8eb9361066e047c96e821f041e193c113933d271242ec03c80772f0a060c38186fd092a561299ed36125ba087c19b811f005a048c11089a3080a193c99e809b28c54d8638297852712007c9f082270ade193c382978527120c3ca4893610d294f8610c935e9b7f193c0918dbea6cf2afc3558a6699c31df4a8b464f8e22193c515830d217a59049c4821f023e182a327c2270ad61c4432792dd041e087c353941927111a9e01695768c9f089c3978ce1061e048c9b393890c9e5e5477286a6a6cf089c00f802d0e224d7c25c820b2c19338667093670d4e4e229b3c8e119c31cbc11386510c9e007c01687070e5e33842b485d90c81338618887070e223b44a6481410306030404996e919c1193e18787072712006403b93e10c9e4d9a9eec1630a6212fc2c952df818a4b7a19dc52d28ed089e19d8a2b2712238419d8a2b27120c344d18605217a087c10781230e22089c8028dbe844f0cec113830d2c8228ac091869122be56cc1d493dd02e213c4a1f55b3a5020b5c96f42278676089c2b9433b82460cec9fd938886770cec470551d8e0e5472ac4c2211d55561e03e845927110ceeac481230e221d44ad9833b2b0e56de019803108ae52a410c94a51fee238aad9d6992d7656b69c495a98c0a568e3618cbaab1301f425c9388ab0f5e649c4515f816202cc3694dbf9b7e1b4c8af8a809ba31c743ac8dd111b54bc69788caeaafb0a0c65d4e6b978639ac5de5055a0b2127482a554baa9609b260bd72919592ef660b8bbd07960f445d7549184da52441344e5f80f602dc72f54a98d4a54c434f5259a9523aaa1a1c5e7068547de1bf925914c908ae11591f6aa8f19d455f52ef8f064bbaa5fd4bf2a8d555e34a8a80a9930684abe54bf8d0e1a1455b54a9a6f64b82a2dc0c522bd4d7e18693490d86338299cc49528f24df40628978a40f030405782fca28309b413186530da53b9e39586cb2b5933863828cbb269108ae115867b0d023382206cee705a610342b44f05af0a49da72fc6052a5e42ec3694cbb89721a92650c177099d285e2ff91412aad2856340867b194244bc65d456182b6158245fcf81028e3c0a2b0c3e71cbd0ee690386ab0d5a338a1c0c2872a690dfe35586ad156d0896184973a82470ee438888bf02461ccc1bf8fb30e2228542b9877f2992158412e841f0701048eae9942b142e048a109d35f0426089499c4a1786fe0ee49c4821905ea00cca2d8a168247048c782837f024652fc2b9412387720dfc0918337025252a41dc837f02460cdc092811f28564a1499ec7110d2a182c9c441238246561a50bca170ae5048e187830d0e0a1c04383837f07721c4499e812325c152a6a548572ab0f15cc3bf8962ab0b48e43275583a54e55daa11c07700fa508aa22d3e70c514356136865704c510360d8840c8c03124430090d506220c3ca22557da4725aac0a05421a3e215cca1083388c97192c56d4e6d898a1a741544e539cda05240a38e52aaf72b6c485504da09a12642519052a09b413424e904aaaef17fc80255738e5e17fcab8cadb0cd94016802860b0069559e264937d12155566018847c9d23) (ReplayFast.packedGroup 6 0x1c441e0923d024a089c09193fb04425084ac4412582460f049fd82191ebe024c4718125060d12ce05393052f4604a43598659078208d499e9316891f519c267445d818e17142008b46872b11e4315438f814e0ee21c0cc2719cd0d1e120824507010cd6352869f0d9a480a171c5550fbd0b361268a0d29f508ce2dc8402814f029c1a38567001a08cc66382cd2b0e2772166c0a7068e0efc2b3800d046617fc36293ed0e6a0b8c12b90db0c020b32171c0a70432048c2b382331cfe4fb4006873505c60efc1a38335245a331c15684c3098a012c9a484591c410d1e0538567001a08cc36292430bfe1ca49f683bf04321c4447083471e32095415680910cba580c01a4347814e159c00682330d8a490c9f683bf04321c441308259055a0244a299582824b0bbc13e8347024a008c47084b92b6e5aea1a3d41b030d08ce053821904660c3471f936f02e2199a119c233014e159c0068711077e48f488b4233814e159c006871102460efc91e821911ea04a447b943d0e021c142e793cd17fe4364a168c06814f029c110823306ea0c4618592dc8467029c2fc9589283e003439a871104660f0499342cda40215ca119c711091e5512107ce731ce1081e31495a30069047ea97807b0c520b3401a40a7814e081c7d980a70616081c091871123864b7408f873104924f2c1b485ff0732513cb8e92a2823f029c185820725ba083c8e18125023e1c441198a2b1b9e3e1422e92768467029c1038233060b0c2c96e820f2386049408f941908ba568c6e74233840e0f04388923d044d085e27e8c68814f003410b82070e6a029c113c3c102464fecad6422597da19ec5f5421f843e1aa43568afc843f2be43558c22840f0dd40068207042f1de4320420782460dd439a8207042e47dc0dd821f0d56308c667897117d9087e57c8b3912e22b9210bc12306ea1cd410391f703761aa46df86ad037a2bf49498ae8840f1c4400683b3247a029e515800d014e4e24388830d1f09029e00680a71c7e048c1868a2b0e2255340af8f85258d029e186800d0e223e140068123061a081c08881290376085c0b881631456049408f8629066600d410f8a2d050a3a4412a8259078a089405385a50e325042053c0a728be2cea112ca65282a029a10bc30d076628ac38883ad050a3e1401142078246003435481bb061a04945158711040e0f147488f851ded081e10388fb23ee1b8405442078e7a233441e841305c22ce4a2f8a62837706ec355885e83772c343548b0882ab12eca1b8cf0822b14acbb840bb828a3b52054c1bd00b5003600682210246089c1c197a12b124cb41308395080a04540548ce9157e292c6328bf919de2f0c616871b060a0f049828cad02aa2d3c05d9779098a09bc9b68c010d5e20a446f93c682ab04bc0de81b70376118c0aa826f1c3a131494c4155860a3004885882510520b6c43988df120e2edca0b9102825f58e4ae288370d5e208c830896c815304540918395001a0884996867301522b046178c6717f60f1cb9f8305028e4faa054c123044e0e0c00697a117ee088499686730e72233441e88c3104604541ca84052b1217e42e7826108c602a43ed840711aa1abc273896d26da09bc39b84c50d72451c20981b5032203641e087db080a19042608783030617240a68ed1044a4ddc4d3879481531ce44608819211a232442b8c3718c22f046028a931386504c1e99103060a27941a2863f095202a48094115801a089c110932d04c20e0c08a812f0d56238c5a9412f8246089c1c18395022a0034bd0958904424cb4130930508c6085c5e1932d0ce6238c3558aff1696299c5758b29060a1c6c7cb91b3040e08cc46c88db036e08c44118871103a241c1a3812f02a9085e5e185f918c63e5c46c8871042e31044838c4d061f12cc25d8c68822b048c1ca800d2f4256241138221265a09841c1890b022a4c1447183c1265a19cc23185f90e220e3c08883390e0e1c04187831108f249621c7cbf70e72233441e838f05c239ac209438f8e72230c4118b0114d22bb45958ad9060a0e3ca2f912f029a2cfcb2f8b36822b242c0918227001a5e845fb8221265a19cc39c88c1211a230c411839504c21aac4718ad9138e045420349c795b23e5c57d908315cd242e0918227001a5e845fb8221265a19cc39c88c1211a0e5413088e30d562b6458548638d562d2a1cac123001a56241108e3f076617e4186839500a6507c08f84710069217e3568c5a90975cb467447db87960f445da473798522fcc61c8c608d4f1aa462c460b93a233922d2ca15182e44bc661867719790e565168285047e0cb21a1ced1270206b41d443378d5a1aa45a8432f8bfe1a847658668865b0e9c205832b874e06a41d642259f823c244bf8f86843f28ac01185ff28e5003685e83c1044e0e0c305809b0d2a17240918711065a0894aa0839508c60d0c1078219043e0cac19b904f294e0cbc223924108a61c4c2ad85530ad641e483787510bce394c76f800d2eae12b439d885f1186218c43885a5120e2a8a1a1c2250782026c34a87111c7e0ce438283370b9e082c20283c120aa03cc1a18e5308af3b440c04337880a026c34a8b11066e415426385e5030d0e561e090bd065a048c11383830c16089404d86950e220e5410c8e3f0416101448587db0ab20d0c3534395878242f419695410246)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28fe80b811714b1116e30486a90d5a309c8fb947d164d05961db845b0e0605923b4c70f0a4a121c25d92cf12864d3c0b0862929d61da4970493b801a075a492d5f3124916e634283088b6f024c7df83bd147e59c20ebcc2f03ad168e2ff85b888af031425a8979084712d427884c883af075c3878423218e075c387842301261cf4461889b08ae072c0e885a308c64f9c218943911c609e40fd80c70c3650fc25a85ed09e21a7a2d1c45703a2072c21196bb29d25a64275916b272e151613c943888af075c38784232192024c1de979d11263874b7581211da2115c2378545006a5c64314827d248650e418386a509ee3fdc858843525aa07ac4778649218a3c7a22bc1d70846224c09083bd1c3a5e74b5d84b9006a09f449d442388ae075c38783bd0c12108c9da841f086e48642d187030c0a4b3c62045a38e1e107c90c843103a2072c1de83830b7216dc34d84b92422168c9cc442388ae07440ea81cb1b8a075c38783bd0e6a1824a158db708de0c246e78751086e148c7188e3f0bfe1cbc8c4842325c24e5426281849c7f1a5499c92289c63177c26384c124564d3c01380c509e200bc14386a29b9f36dc2a381d69b6f075c198845703aa07440bb84cf09a212d428a445783ae115c56cc70f1ee9115e1de81d71c3a5e746e287350c12148c1848ad91b6e11bc9388c412312115c1f28dcf2a6a46b454181809b9f1bf43148dcf2cc536de19881210c5222ac6db918924e212e4a354db79c6233868af8db695b337141de873d1186208c40886090d52309c10f8bff15b20f4c6704e318d2a559a70ec1272b4d373e3878121024e18a4a9a8285073e371e83688fe9b8b25840eb4ceb81fe59ba22bd25b08ad28fe0e881cb01260bd47df943904f2031c25a96bb2c1a4e344b8c8e1291124ee17a9438920725c491748ab91c21a8414280348b732eb41c145b78d4a0a149cd9081099245441314511a25a08b2004c3bd0e0a5954303860500123bdc2888053030d144630386050e0a4844004869d099d116e25d95e083af075c88b43838d421a7c141838282cb12eca7593c302c6059449d4423897653ac11d8bad1d6a4e6c634859102da50fa1f7c4bb02ba16420ebc42303aa1e041de8751213e1bd47ab81d70b6e16e4516860d07de22ac044845a83af503475781d70a224e9a211c423012607541de96711f7d108e0ea8781077a1d4484f86fb0e7a230c438887d0d5a240c211859719d60f1449a88d51656371c59b4423a81a3abc0eb8511255a108c306895702b628fa481c6ad0f02438430486a9043e2ffc4818b5099d71e041de875103aa108c306826119d6553c6a74ceb8f020ef43a884230c1a09840ea8d3b0b9215544bf8d2899c343346e28910802f058c00b93249883310477b4cbb9da2050418d895691cb474447281808657118c30d4091876a09fc3338091011629d403b927127320cac89d833b096a1a8a216c3b504fe10b43338a7500ee0244938939925be279262cc6a917212c063338b01012249c2626c27f0659310614293989873165c9834c2f8d0a18241844c29a7422b1a613c6a90d5a2b4a611c6af0c7523d6a7688f52875305e25d827512ee1c0c49a4bff8d5a1aa45744bb78a4a2d1ea75934f0d5e583a481d1b91186208ca0997010d5e240a364c27f0c761b241964b1186064ff2309c3190c252c2e1898b0095331de461d872d06761dbca3785b715312c069959119085908ce29c823295f709bc8894af98d562b2a112c09d04492b665a893c117f52afe7a193e2945b0bec179942b018d184e3038a2c8c070f0c3094059803a0162125c60304952a8e302957c94eb181465d4a3f88424eea515c23527b109960068264942b00349344a09858638c2416c0db10592496a128924926b24d49e14059805601624f3c0c524b9279607093b093a3061c07f963e938f1c645ec497184fe25dc51f87cd09ee4eaa4a9c27f266e29d45d69534921717bca2548f7876e543a47ac6af12a511cea0f8eab1b8611ca42fc6ab163d215e1208a2c88f71c0ca56854888e711ec2398cea8fb7006c093802684970c541254795a00a00d438384910ad1116e0ea929708b51cde91287ac8e631c347ba46b3a4e200d42a390ca844f1b3c113465d9836241c60a465ba3762e2a300d4f11715173e25d94eb047609f401a926f0b264d3c0859294838f0ad420881c68b4b0ae48ff45678ce64cb21f8c7710ee6152c32d43c18d8a25b21dfc40115310ece2eb931907fe38521c7d2152306455a1c1c4b5018d0dd6b8f96e527790cee36686cb018d0ce6a698034844f17149d3421981c205fa094c77b07e25aba092c39322d24c7a053c4bb12861644381876329d500360928123014e545c670874d0eee00345049799289d029e092812906161c441ba938b2f42159c0539429271104a619d8219025215ca10cc33b0ae6089c10c83bf067204949539446844f029c11383b884671de43629721017a3f9413c823286770494a2e800c844f5e84092c1230e2204941c1856f07824fec9c48227061a181419d4227824a0e0c2b7838f0ace089a1c7c1251cea0032110d3190999049609283b304423c6c2b3838e8443049411082190967024c33343058112133a110c0a70772003409283b3260a46f42b94125824a00341ba856709660c12092c3c1014e1c4491e81250772) (q (ReplayFast.packedGroup 6 0xf143018c0d06de321c79288408c070dbc6438385192a0f2c61b86ad256a2c6a1b7c36f15390ae639182b886df180c3bf8c0d0ade320c1b7837b186e06f42fc927286df15b45e58385192a15bc641836f18de045c39288ad186e1a4ca1752978e3a0d14b029102915b0c041e8959c8eff15bc3858c83115a30dc3bf909c915b0e1464a8303079622b21b7c37d06dd49ce1898385192a1c2ca7c944918de31e408b8a5086df2a741b78385179600345c183010ada31bca018c790bf20c3a6f7c1fb2659200e1e28def186d0dbe346950b03f600345c1836f08c615b454e959118dd0e163019273181a1c844018385186d37262a88dc89007200c63787210eee2a7494a856f1905200e939880318194a5608b891924d320444389268a4e715bc641800d17060c0c390877701f249443498bcb28862a7461b83c7115b56742b6811718dd180e0068b8287eb03e464a8715013a1ce4461860307ea3232301c0f9013a325438a87391186321c5c186ad1636278c2ff809324e607ecafd94e3181a0444792924f245e3bbc44943f5990e17bc07c8c9517061ab458d809d113649cc0fd95fb115a538c30d8c0d05fe0444231932b07ea180a939c09301f21cd4183866704de3efc9245269864a1bc4a4a525d8eee4942114c73923721c5c64842158452085401a4e4f81de393a64bc1eb192d49666c88062a45b01d426e917c86230c44b3742e38e421ddc2aa82e324f948a6237849108c1489638792cf177501460268051003644b43dd8027050626b27c5c4a51f1548560f4800d045948469b7870504e9476694c89e72405470e3c09346a3770f0c8e782ac934724044d151a1816202bc20142e3835a0b8a8c2c8c3118221f484688f488af033c8ec416589760594b5d8456a3070e8418e517f87424e527b4c03f00ca5d140698f689f97068c0d2927c8da751d48af8fcb0da545ae13c82aa9f17127c7c550fb830e43ec0c25157803655628a1d47524553b6e1648ecc9cd339a40a28edaa283139c272903890131ddc404513b833247ca87cc70b13492c2627886d292ff2c2487c8b38916f25fc68f4671916e19c288cc02f003608b287ecfd909c63f7a877c09d080d2a2608788fe85731a343a441e183c20ae45444dbd8b3643f4a054a51a1de4d72239c21d05ea36f45288573043a11ca87dc19f149143be87d940aa0271ccc80950e1a4de4d6a86ec4f118d13abe36094e89c7f0c5c71f45b18efa49421d9c3b32d410fb63c0917f07da0bcc91185b126323aba86dcad50d562ea286cc85f1929432e2fc9534a193118c95d50bd8e36282a85dcdb322e1427e25595b4a13356a401a8ec3210711e475549db8bf253aa3abc5cd13b61d5a73bc4f31ced41e65ba81bd14d93bce393868d06de542c2fb870b0492522c77984511d8531d6645859b18e941be2388479261141860b882a8a0ab118ca20504fa13259ea3b5c5190ed54136a74960d08c612ac8014e898a2e5dc2739c0031ce60a5474449538a9e4a7217cc31326563c6c9b783f52096254c17b82f8a09718140af862905ca02343335013862e5a521eec44d07b93fde09f81a509124daa7f2cef300690dee18983e307620dea106c31504193f0609392fb0a912e1617a83b887db0ef41f68b8483f30c5412081ed27b607e27d9c5ff092212e47d949a3861e250c0b089a29f6711bc2304fa98162022425d82209eaf12e4b5d4675975219d45d24f2586264caa22bd44108ae54dc86e4dcf8e5a373a78fd15f257d3c6e18983f92655083610691a09dbf4d3c25d82169dab09249e54ea980a208b2748c4b512f139d618988569ce30bf485a97269cd709f44924e3f8a5e450a1d9cc3b0e5a0eca718d26f269d387601c92d29bb30064016847d2d31243e295890e9b9f0fe47544dc587c63aa26dbc3b72a0a31046d9c46f09721322675d5df2309331e23e95232b4d2ffe23e96968ed3023c7d44545a8320034a74960d096a1b040e685448d83024c1e1889319d6060a079c27d060d029e3b4809307860034053860901e61c3cb8c820b0bce1b02079c76901260f0c00680a712761cd4a0c8cc71126060c07f8ed117fe08cc1c396712cde199ca7494412c7e082c6bd8d331a3e051c0794bff814e1da4a0c8cc7001a2ffa663c1cd0bca583425a8545a20e4f5c2a24bff81260f0c449818301fe3b44902966f29d25a5c2eb81e504151da605383cd8ad60f32360c4d1152a061a2dcc22d03d249ca243c15f0759085e10b869e814f182400685b9014d116e25c8034879b003422d429d83da00d2053c93b053a1cd41e6857309765c640f9934b0f06029c6d9876302c209f408f43cd92760a741e193fb01261cd42b9870f2e321e0c1e685ff198e14e4362872909721f6c921803520da048487743cd8c121cd449d829d0ae60f0c9fd83870d2a148c967848703f60834360893b0e7a230c40886a907991b0613f8db6879b0f345b68b6116f22e6499f8a70890f0c1c8408268879f083410d8bcd05c90f36588832286c7472c786429d88b624ec39a8387079a5024292848709761da49678943269e1e0c0b09405040e51146ec86c1050253ac2778363053a45021e6c93b0e7a233441e88cb112a182435486ad03762ffc6df91f7126e2ccc0de9101083217542e883cd079e3c926dbca7526fd0dd636283750aa22752617d56302c9) (ReplayFast.packedGroup 6 0x265c2e788630242443c2b9486390c617e47d0941f042a03cc01a486388e23d5a2e7c99710c60f0c0498185033e507c4cb85f91f421c343a895ef1ede443c3c185cf004e4e540869310932f507c38683c3012648f48578b65287e09e48834863812600cc018801f08e25294aaa8ea29097265c75e43e587ca30ac67486ab16961aa4af78cde87cb218c1f28c6310962fd41e3800d13ce2e924ecc3c3010e5d1c8c94947928e0444866880f1022463c41b89d9251d251e04983c3112606140da89469097212c1e28863001a2e941f28c6313cf33a44f386a904de337c94788251046439c41b821d24964332425c84b19da29bca37874b10c6490c6748a450d52337c2fc8fa111c24c2493b4a6f909633b43968ce910c6291436583c30d52279c66f869b0d3209f43868fa1247a5834b5d847120de00d491590950e11279e4318ce90d5257b466f484b94de0f9463189e7235e43d440888371095279e4f383e518c62a745a582e119d12a764f389f783f627da4f3c3e518c60f2c20988ed106e07ec411928f04de0a4c1838b4a90970f9463191c9051e2d2c1e19639239206d416c85e111c605345fe43e587ca33a44258c2b10c629143548cdf0bf23e84995827f14ea49c21f2c84b1856218c1f283e9153a337c13f90ca934753044b6484b934633b41c2884a9347218c4258aef17ea1c741e989e7195633a439885f919ae3e6c64785051b96268c66249e79096218c5c18cc50ea612ecb0689db13ce2c225c1caef17ea0f4c4258b8319ae5a7c46c882310fa5c048b4901497071cc44254b1b82160c724e0c9c12d3d268e29189a290c7218c6744aef88ba212a54ec6a919d129be0068ba494a7479c98649cd989a4cac16b89cc9487034c94149e3978627860538aee939f4a9c5d642d585aa4204a9a4999973a024c4af92c9240203e41e282d713321a1ca2b80c3036a51624ccd2eb220e59da196c44b0faa56bc041410f8e061c14087423f8a8e59ba0f8c23f03e20cb2493c6ab14a519d633a8b9e910f2ddc53781bd172d21162a0847c90631c5c98d9382841f2eac00686a9174101fe03f8e73041d12c639a809d12760e1a24dc073256d11ce5fc81d717d9117622e83e308e511766e1849b06f2507c6e187330e1a007401981f90a9e117224dc009283e426222ec0352612576a21ed3a502fd0fb6078857b110d0f8e1bc940d07d90f7e34a809b1d4100264e7837b09624e740af83df06f20ec418997971332273c5218283050a0f8c1bd840f001210f421d874b02da1ccc26684cf16124e449b68695093500261ef837907620c4c0068a43050a0f8c399860d04ae361c21880091e0a117438444b19db2026a24dd027209238ac808849b1f790f7e521939d2eba12c43a5869d06f20c4c1f1961f07bd12c652183b10d360de4141939d07c610fc21e89ad05f612c41d8837907c610f41c4833d0c1a514412b8d891b0a360c6bd8d870db6200e16184e723ea1d54418474183a2031a306c7331b890096077802488bb569c0478e85099d0dbe395912483ab0754306912b2dd5005e00b836f001a2e0c3398c93013a0c2499681fb23622f2a00bc36f192600345c18803181a0c0c8108803181a0dbc00b8c95001a1d0461b8b8301f2324c4f1916508ba52c46378f430e7a044449388cc88bb2c6c1b78c93002e325407c800d1706200c6068741186e39fc64687170e72230c4668823107a27841e28a9d2652053422e81b5052e106222ec36f002e32540068b831926200c60683030e2e447c088884517961cb44f1818102fe1d3404487730ee213f4366845c953b0a4c58d49e1acb61e62422c803181a0dbc0068741186e2e0c649871923160f1c51487392e7e044446188cd036a208c41e889326a62c6a401c017192a03e41b78c9313c60edc40191bd0efe2f2c2fc8eab185e14f42318c792aca31ba3bfc3b707f25444a87815f0efd200e00b8c9506de00345c18c9303f6462c5e583b72a1e07a4a88815f062603e44f182230ffb1c3488d4741802e32541fac0f9070b1c343bd909c802f0dbc6498017186e048c1c283f506110e1600b8c3702462e0c1b78c932372230c408838503f646bc606870d0ffa320c4618811235e30341b78c930bf230bc63c91a923090e161b78c93002e30dc8dc88c310e217e40918b830a7a18ac63784630a7e045c54e401793c61d0400b83c507a20f2c5e58c0d06260edc1d3895702be0e143bfd083050a4cbcab08ef6870b0f141e58c0d076e0f445e58313074e07a44f182230e1a17e493b40178e820e142e4840f06de324c8dc88cd107a1c543a989e113c6101c46a914708261abc15b84e70b2e06d40c880d9250625b4006826f170649241db801718f24704422474186de324c184800d07e90e161b7840f0ea61e0c6418c932372233441e88c1211a230c408877f001a2e0c1c2880306460ca48d786f105fe044460683b70e82598463c4803881e0dbc64991b9119a20f43a981fb2a4e303492491c904de0a2c1838b1a870b2f2c1e883848eff0dbc20787530f06320c649830907ea1c449da8a9d1c0a3032301d01b0e110e161b78c93238e448435785970b364c1c63c436f8ada31bc3bf8c83153a535461b81bd070a3254301836f00b60dcc27f904d2c1a12ec63c477f86de5ac41b9460386de0dcc1c28c950c062f2c1e888028c07))) (q (ReplayFast.packedGroup 6 0x38247e881eb1cfa0c443ec808105120a3421d8fcf1e66065c0fa828701e249aa040c3110f6202bc05880b3226a382401c80c901010c460f58e7d015e02c405991351c120c2c7ef864b232a3c540a28eeb0ab23f641888a4283d70c2c7ef816b1e66065c000844903d602bc05880b3226a3824037803901ca3f4422b8fdd06163f7c26c864b1e1a550c3d182b505621ebc7ea8fcf073e0a1c14488ae889302bc05880b3226a38240728fd10c963e9c4d98f0c86c7156477540df88ae3f741858fdf01be3d8c2e580c91dd6287c45d87e3232a0d8a21dc0010e0a1c0438380b11aaa0a24146843a86170c2c7eb84571fba15447ec803f29390c2e22b8fdd0616135c2a88fd8887737847e743638c964792185c00108ae3f7405783630aa215547ec8eeb0616028c7888f632182176c72c8f33074245fc0e885bd2cad0c2e00080af016231e40a28e7d0202014c2a3812d03a20c34185840286c73f5405580b3016210ec7b191611fa20ad41b18e09007201bc32580c90aaa44ec775443b88ae028c7ee436388ae3f7406f8f63014715444338fd8800310ec70484571fba1e5c7ec84d70002192c05980af016202ac6aa80a31ec6176c8b08fd106c619542248fd710d6188c7ed80f90b8e15d48e2444988ae3f7426b864b0192112478680390f461eac421886d08d61aa428546559fa23e9c32a89b3a3961fda435c4530bb601543119489150603e442288ef0aaa58a451540a39c1200e405187b118c520b6355850a8877000432580df1ec631e48f287a1087620b2433c5552a4a3baa416c64b002d10ee42480010f2e037c63c882d1fae3d8c0708fd108ae3f747ec84d70c961b7c7f1843b1faa4a4431791fd098a3f6a21dc3c50822520c21d89b2905b3f6432580c9007e01943d084571fba212424b47978aa2000622b8fdd016602bc0588d551fbe136400085cb1ec644d40728e091fa20c447ec83630aae153485f43638c96115c7ee80c91fc23c3437391ec86233f7c1888fdb015e02c405984571fba172c7b191351c1201bc0728fd109b2192c1b1828d1f9e1a6c7f182b70dbe3fb4783859f24ea21aa1b1c0af016202cc22b8fdd0b963d8c89a8e090c960d8c457431188ae3f742e58f63015e02c405991351c121364226864b095a0e6442e40019fbe00045218e08814706d432584571fba02bc0558d5522f6465478a8a1f0292303473e80fd0e66153c24b866b1fae111c2a38e6f062101ae43387af275d00060008fd91fbe192c22b8fdd01c2037c7e88f6300d63f6c03a80a31fc60adc36f882c8147115c7ee8fdf0c961e5c0518fd68f2f136401f8f2281473f6c06f8f63032203847e884571fba192c0518fcf05621e5c317915f253203e2051c04f1fb6038422b8fdd0146195414f926324291956bf78fa68147113422b8fdd09b2192ca65406b88ae3f7426c864b0192142406f8f6308ae3f7426c864b10d221948bd806b1d02028a035c0e10ca900067ef806b000119567e882b7056231ac7f14399a32a3c32035c4571fba13643258c2b10d246540358fd101c203947048c6f1e2901ae32582b5056e0ac47ea806b1e1a3822035cfcf0c96115c7ee8d5501be3d8c32a8fe100d6425c8ed8a1f1f4e39f414f83988cab3f8c22b8fdd084a197c7eb400188ae3f747ef84d90caa382406f8c2b1ec6115c7ee864b019231bc0004c2b8c96115c7ee80c90a1100064348865232a028c00080648cab115c7ee8fdf09b2192c064806f0ab23bac0cd8654948700e422b8fdd09b2192c7914655912e2194284464b88ae3f7432584a71fc1192e64384570166192c3288c2a8c97321c22b8fdd019202cc6aa8fe309b632347ef8c8f1fae42a4228862f0c9619542ac8eeb0336324c7e880e101ca38247b18a1f00de172c7308e7d00a632547ea82c31485325605780b1015649c498492aa99273f7c7f184571fba032405780b101560b6436f8c931c12013c06f927126123d8c955843b1faa4c7498a8a089927115c7ee8fe30dbe0adc7ef84db019201bcadd9468991f115c2518fdc991b1544643c4572a7931ae34d8fce88af038c704845718d64ae2641c7a30f1f1ebc337445781c6382401c806f01ce3d8c0748fd1015e02ac6aa8a1f0292303473e80fd0ab215547ec90fd1fbe0644641878f0f424654424948308ae4a942428fd51f9e3f5c223895303ee014c01a4c8381ce3d8c50f81491cfa156407e94330a8e0034b374c798aaa287a637c559143d31ae3d187af01c6382401c8c638192020a61bc3a31f9d30ae7ee953d094642a47eb4c0d9ec6287c0a491491cf92ff63bb872127464acc3b847619a2a1d42028c2852a4e17e4a0f870d076e238434f805124e2310401a95c326621d84b01953a80a3420c0288f9297eb1c2c3bb93b4979712eca758edf042e31a437c859109e237543a8471f8e3e0f443588a2090c7024ca208161097653ac92186a30e061c1437b86fd04f2250c431939105592eb60c2826f2415212e0b1827f10952e96181873d283a3d9c80f4b97801a2e225c1d0cd101e463c18183c3060e238c13782d907263fbc0a681b50bc12d961e38946969749bcb0c803482c30584299894295df3f2c0ec4a9d87860ab4152808d1cd529be0fd8566948b07ec4f3c2e12511265e6388ec318d5218eb0690710b19173e1e185cf0bc2224c07f88628b9f) (q (ReplayFast.packedGroup 6 0x66c8a587b5055e1f247ca87af0cde3d8a008c0071cfa00ec0358f33098213147ee82a11c1203447758011010503360038e7d0fda1e3c3e440ad8002130c0568e090f6603343f2851500d617242eb81c303223f7a056c0071cfa130c3378e08808b15eca384007800e172403580451c1205dc0b88f631e66062c0568fd703123f7406d81c30fc64654ba24189808a38240be833e815b0114704817d000e0c2c0228e0902ee3d8c0b88f330316001c2e4806b1fba036c0e187e3232a02b4a9e91e4815b011470481771ec605c4799818b000e17240358fdd01b6070c3f1919523ca011470481771ec605c4799818b000e17240358fdd01b6070c3f284a71fc2151c40580ac808b01147eb81c11ec607ac799807901fe0e647ee81892a7a114454190a3047d0e660f58f3302e60cfe003830b9aaa082a0f5c1c11ec600e406580070b9201ac3f08e66838300e4003806b02d63ccc0f58eeb0bca0704150c5592a7907ae07b819300d6393401c80cb0f5a020a022c0cb000e07ac77580450b9201ac7768fdd0bca3d8c3f088ba83d7011400385c900d615547ef8eed1fba17947b181912541070678a80cb2585065e27e80c68313036c0358039258900469878e58800f01ac0038fd700223d8c0c48fdd2e8a1e8442487c7092e3f642ac8eeb1cb205ac7994189832e00447b180071fae00048538fd903121e8442492a50bbe43f20c4c06b0311004600880071fae01ac0f58fdd03823bb470441c1894605f40b88f3300e2062c00b80db00d6355401f974503821e843d3840f0fca070c2818897055e0b747e882a1134a09a20f5c00101a60c2c79981eb067e1e8441f90b70a2a130c7ef84ed1fb65a447ec433f800e3f5c01f806b032e01920f5c0071fae00fc03581ea8617001c7eb803f00d605c40f5ce0901061ec48ca81971e2900460088572832f001c7eb8001094650cc8538fdc826b1aa400b40a3860246d4879400783d604d47ec801100d6001c7ee84c7098238247ed8197093e3f842b987430c8259ba003c1351fb201ac24e80071ec6028c7ef85cb152d001e03581351fb2035c24e84d7000e214c0bb87ab1e2a3822003c1351fb201ac4c784851fb6001c2628065258638220f5c01122ae15cc6aa87252c0618743108268826b4f9c0088053248e11440008d55026a07ac3109603218a030c73b41eb8022014c92381eb0c3a09a20f5cd550aae580a09ac01100a6491c22890a3025902b63d380d300d6478c7d3408181025cc455c40818cee551a008c0811fba151c7eb84a30a6a01ac54b803f2e8a1e843d187c7108602b4234846d1fb2004430480f90aa22a7c2ac8fdf0b3e04d477541d9852a23ca0cbd21b1e29062678a81771c1102060408f630a6a00042a38fd70312429ca19418981a600fc03580650f421e8c3e38843015a11a47ec80110ab222d477540818a8e48ac2758ca080d702047b181891fba17940ec816b02f23ccc0f58fd7032e382401c80cb03123f7400090b70a2a3f7c275806a83d717942a38573250a450a0ecc0811ec606247ee85e51cfa05147758fb524560ef40408f631cfa051477581a1032e06247ee84ef09d64c0c0c2810521261834768419783123f742618fdb01023d8c0b68f3302ee39f40788d55028a3bac7da81970aaa107c2188fdf1faa3f4426f857b056a03548aa418983d63f6426b818909fe02047b1800102ee05b473e8f332a7a051401d8eeb03420c2c0ec833f032f065c2aa8fde867f01c46aa841f08623f547e882b51e1d0c2e0c480811ec605ec21d41eb831202047b181eb02ee39f20e2ceef04d506266aa81c51fae0e647758439016a030c0a28e7d00a6151c0c484512a46431424a854d0bee1e2cb01823e831307147eb83991dd6051473e854701023d8c21c819f1e6603dc0d18fd5034a3f7c18580b501be062470480d100de13fc7ec953d22f23f6c22984492a4618743af92e31f9e1a6c7f1931d26020b0c3aa8c9122ce31f4639863d0c6e0cfc2bc86f2889338240408f630872067c79981a51fbe3f6427f953d22f23f6c0d18fd5061602d406f80d100de3f842248fd51e661a6c9718fce88933f8c31886db141110e618583991dd602047b18d55028a39f421c92f7149110e618580811ec610e46aa909c8877355492f43999c1213fc2ac953d06210cb607e823e861707147eb830b1c120c4601c97eb0f461ebc778430b89fe09aca9e82631016151c73e81eb828a0d8a0e2c4a31c12118c27f81c503d601f426541eb81a202047b180df0cbe1e8c3d587af10da20b445741c59fa238241cc87b110ba21a445789ab051a3f8c7e7869b30423f6a06fc4db09b23f8c9c38fde810306d450f8559036a31e487e8fd9029239f450f80fd01a6003411f8fd7286600fc98992a480d70cb47ed400180d638240708fd106163f7c0408f630322115c7ee85cb09b2192c06480df0fc61f9c3f2919510da4294bf48fcf1fc200047b496f300ca3f5c7d380370c460a7c90a4001800201ac70480e11fa2115c7ee830b1fbe13640408f630322037c3f290a51f9e07d405780b1181a0c4c043828681bf01ac70480df01c23f441858fdf01023d8c0c884571fba172c00080c9015e07140e184111faa0d74606406b86163f7c0408f6308ae3f742e584d90c960324035850881030c2c7ef8001016602bc058913501ca) (ReplayFast.packedGroup 6 0x1465c58901172214643bc8b990e9a1d2c4b4887110fa196c0c5846315a61ab45ce85f925763aac33991f9011e0144b0881eb2b523b0a0f5d50f06260a143fe405192022e443bc8b991716146443e88710cb6118c3bd818b16f22b4c3568b9d257619cc39e88cb112a37ec3a691f9011e18045b0914d16da014453a896d0eca4e62028c0890ef61de4028869b0d96145426441c58e561ddc5d481c525da178c5ce41c58eee2ea43bc8b990ef62de453881bd0e7a232c44a85d10b2e175427f896928be0f140e2931d0a464b3c9de8db3217604f47e141c5878a2de44b48b61078e36dc5b641c3984e2e720e0c3c113aa1574b744155a6aa058425d84cd2c1a05540478629040e0a0411d40cb8d521aac06f80cb001a2b3a0d3d54110c624349a7418b8a32539a065c00d0196037c3548b8917424444461887d10e21c544af83c30126062c5c7886328821abc231879f1d1214da0c5d12f0a325382065c0df0d521aac0068acf1712032c78d8539182e2d749c98b8f211644bc28c88c302220712065c6a901be00345c486ab159e062c0888093034e2e3c89787190e2e2d745cd97110d52037c0068b8903161aac5678093034e2e3c28c83c302224d5c0658999172a41e42ea86e123f1069e0b088bc83171aa406f800d12be1aac56783c30126224c0c281b5033e062c2db8b7483171aac354800d159e0f0c5b5895f25262d7404e873d1196233444a883d08321b942ea8b9515323ea44cc40df8d52062c0e081a70386037a0e0c18b0d5207ac06f81c102220b0c55d947d194d0b0e46b911103f6230c150c823031107ae0c5827f0d5207ac6538715060e274c35489f3031609fc53a83b501260c1c9d6818483d751f47a18abb0222305c8888aab118614640e2c87110fa277c29b41c39e3602440fd91b114fa51f45e841a7838204440d341c19ca22afca0e41a78316024c1e183030d5206140a681a703f60c8c8d88fc7102e09bc466873d2e3e08920d3c893036a0c7c1e195cd0312238c412882305b2231441b84190e76032c38982ea83171aa435591f728fa2c920c4c3c301262eb418340df950a51f460940db8e2e227c32240cd813a46e4466883d25f243ba065cb75187a51f454840c18066007c11640adabca19d204cc08d0551025e1e590ee80d7327403585cf164501ae3558c9e80d3441c032c5af06ca0b5c70a40458ef63a52008d38f06dd001e05882cb2ec1000604b80991ec600040088fd7000e128c7ee804189da47a2003c0411fbe001c73e803b012e01ac034818a8083154404b4011800e39f401d809700d600447ee80d70aa23f7c8a2818a80233554000809709da00447ed8041084a3f8c27080991ec6001c73e80451dd6158c7ef85150b9242bc1f6816f1e6501162638e09038a032c0038e7d007601ac0cd81c10f69010604b80111fb6001c73e800100ca3f7427680ad1dd6131c70480cb00823f7c26f819b031606243e48f330fae0112056c559012d019604b836300d63f8425380071cfa00ec06b80650f421f1c8ca84ff0cf2025c04c8f6300021ed472c819b1e663f7c27c80c11f29025e05680991ec6025c0d080071cfa00046aa803b019a50cc2f29173086652cc2078fe301b6131c70480830aaa061420f87ad1fbe3b447ea882b067a390a06dc0cb03d503360038e7d007600447ed8fd900d65d62056cfd900223f6c0038e7d00d63f74a9e898f10a61eac01d94d6812f3bac7ec80111fb6001c73e806b007602b404b898e815b001c73e8eeb01de00447ed8fd9089a1374035953d01be3f7c3f58e450f91025e427885321821eac04b87b48133033477580ad0ab202647ec953d00223f6c226917b013219ac7ee40ad813202b47ee85cb01b6064403586ec819b02640568fdd0b96036c0c8806b229e001c3f68e7c8133001c73e80991c1219bc3d781c2813303340d38fd9286602620d3c2a1034d026604c80ad032200447ed80d3245a45ec4c742a18002355427681751c69070e04c80111fb602b426f819100ea034c8a941a780223f6c0668fd7089602b40038e7d1e6615ec4c487dd10c21f5204cc099000e39f40668fd7009200447ed806b034e3bac2ac8fd92866070a0d3c0111fb603347eb844b000e39f405684df0fda1f2442d8011095a3f6a066c1a71dd603340f5c4c71c11069e0088fdb015a137c0c88075000e39f4035803b01a607ac79981a7054215d40b4913300f2000415780c709e23f8c16182bd186e3f52150c5591fb2001c73e80111fb6476c3d0883f1dd107ae0038e7d00223f6c92280ad9fbe1544056953d038b3f7c06fc00120f502b67ef85511fb200447ed80071cfa15544c781c51dd5010627c927a8023004470480df1ec6010427580ac838b430c3f640df83d63824008c4c300223f72060c0c11fba035c00081c51faa066413580df109a5fdc7e7401180223f5c03582a10f425d12150c0111fae21243e384971fb215440c58fde83d7010427581ea802313140088e0883d7179491541c3a4360192068c0cb29fd01067ee80d1000e39f4020806b29fd0706a6687c88317001c73e806b0ab25d947754011800e39f4035818b002215442ac8fdf1dd6066c3da90c10f4e3c520c5c18b09823f720c5c31109fe54f2008c5511fbe004427984c1098a3f7470480d109b20d8c0c4c06f000e39f4035800101de)))) (q (q (ReplayFast.packedGroup 6 0x4aec0f58ef3068e47642298fe4845308a4236809d002e173c39884d71cfe07ec42f95fb0909135e00b848510be027400b84d7012e1aac58144d7802e1abc358896d15f630d2265c09d0e79125e0fd81110a8511b600b846b8d56173c58e4229802e11743c1846d013a4cec242846b03f639fc11488c1211a1aac58f8b032bf22c62242c6ab15e111b622e8783002e4cec759446babf6217a234c5670f31115e18480170b9e112e3558adc887702748dc4309889630cc2348309178e115c21d8c0888af322c38a8309178e027439c88c31046112c619812316fe57ec22b90f08613112c619833d061211a6a6a8c8888af04440fd818906e5112e2348c7f0896322c5e38457002e00345bf846d0d5611ac58b446d8b2e4f0c63a446ba94627dcad0446988960c246448457002e1aac58b83b523ad115e6048c8b07960dcc4a3800d16fd112e0068b7f19160dcc22584491811112e4eb82f888930f2c4a3443b802e0c4c21d8c8b013a1c5439c88c1211a0f142038f970d5e3214355863b162d10ee9958372831721c443e818a88730ed46264431973210e42e7843088731aa45ca443188622b32094c37d1de501163628729008a04a2218c6ab1731107e3a68e7084e31cac38786d11f8505ce2f29142817f02fc61086ab0b9e2bda05fcc1f0d52308205eccef07963192032c7790b5e02f4032406981c605fa032c0bf00d25a8461d940f0e5a0194138919d0b5e1de420f81730b564ee43a78952817f16bc05f441f8b5e13ac2788e9282e71de420f86ff293e05cc7f3441f80d25154b5043ed9b4212646cb43c1813a02b41e083ed07c910665338ad5022e2ca21f6c11701010f0604e972e86cb3adc29d406986ca1cb4a8c940f0d9601a21b2d2c903a6068c1e0940f0b5e0d9409c82d709ee3afc201436586ca1bfca4f816f0ef23f9c1b243c98cf619fc00b43c18b5e4fbc2d7945d017d0ece7cc84991f210e6698c93b686df0cec8334363801a0b6a19fd18b05b75d4c53682db14e10c46a20852526f205c44a1430b801224ea16dc5cf124d0a0606a80d31ee508565358a8b154e198453b41ebac86189a0ebc71b1441070657f8b5307962c3a0d3c63113f905463868a72824b1d4437d83a6823700345b04051a2ae0502024c96703ae2e2c0b28b910a3201445b6830b16f207045cc81eb1186232c466887110fa225441e865b0c0204940d381c5009216642be84d50b9901260a8814f009245f444b87c510ca046c0de85d50946142a0e2c1bf12d617520d3c1a702ca075c18581eb118621c432d84631d56185c0288b7916da0f2472d82db043a2b4a092c1a702ca075c18581eb118621c432d84631d5621f441188c500a22de42fc828116da2e443868b8b12d20494798931f05fe2d842558f851b86085419a41c1850228ec028830b16f2069c2fc8b6d03ae2e2c0b28b910a321c344b4912f0e76230c91e887110fa0f0c32d84631d56071419a8a9909562d848a6857c824b21fc412812482531dec38686c5025202f439481c086170a041c281a6850301445d58b6d034e0a0418583cb0e622de2185cbab0502069c028830b16da075c386896906222d8404e90ef23721abc46188cd12da4db4ad48823107a09bc6e18391029a3dd45bc9639036a3b0c7559083025a53f2188cbab034e01445b691112122230c357882313450c2e0b281a703ae466410e815708c6159c5d1944d0f36196a028c1a7076e0c2c028934686170edc0d3870d17560a043a885f903ae2e2c0b28b9112d24444461887110fa196c300846302223aac0e285e7076e44b40c0814d02be056c98f88ab139e12ac2118c688503069c2fc81651722075c5c58b9905d644420b2c901050212ec0d385f904761c344b4816508f211c42959369061e200439792db0e124f6c58d4281834e276c2fc823b05a225a41858b7905022d8418883b30d96441a188c30b034e276c35795c90c590c2e39881a68503069c2fc823b04de276c357908f21d62eacab18b6c834f2e740d38b990502005c0eb8b8b08ce1cf446188712686196a140cb9d013a029a0d3c28103ae2e2c5ce8ba32706230c4658871112a069c088853f121e18020d3c311173a029c5d19383118621f443886ad15a6069c7c18baa834f0f0c0eb830b08c6196c29581a686232e745d19383118621f443881d70b921cd418887830d5a2b4c1e1830b08c6196c2958edf0dee1d42185c1d706162e2a188c1d717162e8c9c188c310fa21c4480865b08c61ab41858ad285032e7497681d70e7a230c43885ff0622118c32d852b113a0a02188c1d717162e7439e88cb112a230c4388017291a119c28b92130cb50c2e0c5809328822e42175c51923090a065a38baa83af075c02897190502070a0ebc281173a25a45d5856b17320bac1de81d7001202748dc82c31182232c5c8908d112a21d4a76935d0d5a13fc35781b515a636cca8285e12486224c07f966685d715ac1408b9d0e6a1e0cb8c8c26858714940b08bb7259e18a2140c56b173211d430b89690e7a2304846828117560b0c5c8852526b50b0e23a86170e7a230484688c310fa11ec29e85cf11ea21d42cd94ed0a2e13fc46a86af0a920f1435081211b6e07a484c428192d211d423d853d0b9e1c3c02881db2b52148ca77872b12c90716289912680a3071402888c303d71cf4845809d16c1) (q (ReplayFast.packedGroup 6 0x161c34c92e082bb01bc03a80731c260ebc3cb9330812b067c03a818700de024c0ae8795075e05a43cd80731c260f0c42385cf099a5aecb3c8e2f055238f41688b090e4618bc03a806f1bbe1c2c04a80a10ada08f4707866329ea4efc8dd42a98786024c03a806f030e1e5442380731c2659e471782a90b9e1e6c71c87550ebd067e0ae87950126061c1d780c32126173cb5d856d22ad061e25a8093030e379c036830728724f5c0ac84b905c9061e392879b0f2a057434d93a30e16061c9ac819f272a162c87f419f8f364e8c3ca815d012601c403a806f1be237cc6f587550ada27244d78a1914020f1c98f8993110620a46f48eb906ee25ba0c3c79b0f2a1a6c9d18093078601b4038806f24862384b3c81871be237cc0c28deb0eaa044401185f4830f0f0c4709243015e024c036819f02b2061c01a8053032d1e6e3cd81ab034a183a3cdc15d0126211c2e384f509de13323cbc37d1c4d1e56049879500da09fc927904b1bcd1e56036922f04fe379c0ad93d682bb15b40ae45f5935e17d44b7415d801a024c3ca815d078601b403a806f00e612eca208863099a384c9cd86c08f2b12ec1d742a99386293c1e589a684270f0c15582a921f64e9419982128f1f4dbc13f831b07560ff41b7478b801a252a3afc6a914711ca679889448e2724c43558a2e88b7116c48d46ff92421aac4d345f591d23ae2275d4d509c3138451a86a9149513862e7893d0d56292a22dc6ab12cd10de0de935c886b10d42628a0f0ccd10d613f897724224f7c35143cf87862a74896892485e30c344e6427189921344047811e846f1aa427941ed8e1e15ca007c1ed001e0f0c2fa41ed846e003c93685470ad6065e0498ea329d1003e2b6827102e20484093807901e60f0c38787510c5215ac3c1800f086a116c0cb400f84e2048403c81270c521c3c1e1875102e2009c76880f30a461e0c1e782a90d4a04aca9782f111de003c39781ed09c10f3e079870f07861d443c1827102d6009c8d68f7084e308d4138427da94239a2138c23705ea08dc4498523259e024c2b680790786116c01a810b0b9e0f0ca1c9405086e009c13c91892aad08de2b6856b01e60f0c387923281e70f0c2b58961046e03cc04990fa81e703cc1e1856b12c24fec387802709d6169c3958523024e04840b887291cde09f409540f3878615ac4b093fb0e1e009c27585a70e56148c7e0827102421ca473780f284e315ac395800d279a54ec60392ff277a09c43ba4237878615ac4b093fb0e1e009c27585a70e56148c47192cf012607b41e780350a8e0614085823726211b4677384948b4f003436844eb92c209fc2b5872b0a461c3c0488a7503da52dc9f3937e88b7474c156435f84c20da218ad4e92d76238c27591ce804f0f7c3828315062e009c0cb429b8c3254320cbc11f0d4a01ec01a846f2d75047e03e845a804f049c01383df062600641e1808d0fb6530c4ec916b19e1009e2b583df062e0c5418987050786148c08f93f1006a0cc49bd84510d3e1a9413c971913b23bd4013829b0dfe169c3898197086e0d7c1314713980e581ca9d46ff862e0c4c24596072125047e1ef8705062a0c5c08f83c30a4615240c2937b053e1a9208fc3df062e0c542918079006a047c0d5960708a2152208fc3df062a0c5c2b583130e0a0f0c8499719124a15b408f85890b7a1a9414f8eb5030e07443c143df8dfe0f7c3898ef90c0e148c2a48055046f148c2a4856b0786024cafe8893046e30c48b98a491cda133237fc3df0e2615ac39983c30a461c3c9f886ff11fe224c4718c3114911bfe3898ef90a4615241e193f1009e199c8b5812b0d3a0f0c4ec8ef50fb50f7e00691891df217e438980090ada1d7c1ef813d06f20bd49b1869522110f7e71f814d027a1ccc0fd969306f20f14809825301360f7c78181450dfe0b6a3afcef90c0a0f0c3af82f527ee0b923afc7130e660f0c291870f27e223fc7df804f0a911c4e77c873302421c4c2b582f50c0a181c1e181270e534fec01a47138786148c38793f7024e23fa37fd1910bc11bcea5f85da8c431c34837862124ed1bb6805902308223de22fdc5fb2cd11b364ff963e8c83190421846c7ac3e4d8a31bc77b05f6433a008c6370e564e9c00886cd0b89065e0d281968cff4ab41d446778162475233ac47d009e0ab2335ceef23b904d609a83088cb700342794225a8221a04112408181022af45198ab485970b2c76d46559f9645ca325ced7028a3992322c055142919068d780be8c7b1aa4623463b8d562c4a31bc0b301721b2c008463182be29d49da862927324f7c35046018d26374a1c3c00d070d178630085e1150918b63758627813a1ce2306c7190bc5180654385cf0d56295a2f1d0e7118a4e8453787388bc31aa454345db802e1aa435583090b9e296a2e6ca4526590f4e1e9955c87673e2c1d945afa31a43ca2d5c7192ad502661e180988af3115442245638216460a29dc5231f6514e60d18ff68a17181c73a448581861212284c1932dd9140eae48c2e89f35e6ca7b4059805e0162279c04917510016363800489c31cbc3ca43f18e520fc226bc03d226504be38e812e890b0314a0044698e324a241e881fb08d108a622b83090452370ca0f85f906261c3439995811d86215c7558479200d08a6114846d8d26537c1be87270e1a17e4a0f910f265a) (ReplayFast.packedGroup 6 0xeec0708045145e24ec21d8a4f00da26c2022c15d008a0eec04a8a110e7a00344b3809500e201d404e85670c2e262c0fd93a1101e21ec23a840282bb02541dd873b012a038438c87150e2e12dc0ae83d3001a5c444b743d3801a25120aec0950e2e12dc38a871901c205741e9899312e60fa43628e8687a7057407080950e2e12dc38a80092e2226ba0aec07100e63ae4413888102ba3f1c0fd83d30d52025438a86e9008a03840388075147228149f785970b090f4e04a87170b15057675c88271102025438c86e9008a043e03880750b0625f2022c0950aba01144c5871907761cea022c0950776057404a804501c2157449d83bb00da14ac397810f1cfe17dc11193dd25b5043e087809482bb42b425b4045812a03842ae893b001a1cd4022895d09e625144a4815d12de1dec99d86ab1235057631a882911be0f4c35789da808b0254070855d12760eec022810fa116260a022c55d012a038449d83bb02ba1dec99d810f0e3201144d38eb90bc62092022c3bb01c2025439c867b008a12da2fac6ab123d057604a815d096e2fdc1e4873882bb0254888807100e628e44d7815d1cfd157604a84cb077703844618823077615742fa46bb9d8e2572275c87d104601c403a848b0d763ae427546bb90fa208c4cd8eb9091517d604a8735145e0c2c4d38eb90cb51576006855d118621c4408845d0762259c4c590f302224e840fd8eab0a86118c8e189fb120e30bc508458b9cfe12da2aec9a7001a230c4118eb900920252275d31f1339122e038807509d50eee461882301c20254245893b0aba162c2e7877b001a0eec4ae8eb913420fa413f81248b17230c2ae809512762304846882300da162c4c18a390e3218d44d0827f0bea0f1404989028beb1d647cb85f48c6b01c403993208beb1abcb9084b68b17173c2ae44f989f2266a2aec071012a24ec461887d104601d43558931123e17e42ae800d0a7a161e48d89291d724c7c490850312551576461887d102201c403a81fb0aba24ac2c3877b0f0225049b2892e8b0f258c9d0891a8abb17e44ed823b05a2140c90144eb92aa4c7c4ac448b81c21aa4461845d104600344ae8eb900122682070c9c30b0e15744e180950b162304846848b139213ac79283c521de3e5c07044eb8b16230c41184ea8917162c46188230aba003478d848a8b170254265855d8f16270c2ae85878d56248a2aec31f0aba173c4de455d812a25d438c89c300e201d434087391186208c43e848b109626e498f800f136d13ae006848a89c3003448d448b92963ae44ca4403a63e27ea154c00d12a9061e006896e82fb01c403989a726ee270a0aec1fb1f8d025604a84e081c3308c25b409589d615bc0708bf502fa0034154815d080602544c084311212061c2b6806a830f01c403a931f1fd2569204ac09502ba0aa4006817d030e100e501897d12b2286448288ad022e15b44f6439185c21c7a0c3c10f0722061a087c10f123d0e461e8807100ea4d948db969e833f045c456417d8e1603841898391033e1a740be83a306fa1b1a1c8c07500de1e5c0cf80e102fa0e8c1c8828302ba02541db870b00ea05b43a8841f06fa40947bd8411201905f6038807502fa0e4407083b7030a100c38580e106261c9ca33819f050a01b4047803488070e44070815f1c7d0e461c8837d00e201d40378f4b02e2389a1c8c0e1033e0a1418987270e1601b4038806f28ce1a74b01803500960df46f483a30d8d067e07082a9001a0df418983b7075a23dc03a806f00e63fec7088f0102e205b47ff80731d1601d47fd806f1c22130c0cf84310ada24241bbc11700d50aa628180e082fb0df47a5410f8d56262a070c0e1012a01c4006815d021e248448d82a92eed057604a817c821f025408780e1012a0ddc41b815d134e0b84ab488f886ef01c403988230d564ddc4d3415d87960572154c92f124606f4478415d80e201cc1c88823106e58e420981bd02b9067e7b68ffc81c3038404a818792821aac527415d91e223f4170891282734a6c31988a4821f24bc3558a2481c30254036807100e60574aa88187021e49f49d18f650d2e1a6c7a080e1234204e47948de700e201cc261894f1e7e3cdc2e589bb125e0b8451240e1880201b4063833d00e201cc6f38f39226a03841a8834f1d89043e0c3815d012a1ddc385819f021e3b3403980711e76379c34b92f3129e3ca479b841102fb248c35589c2821f057404a81870eda067c6f387770e1601b435086070ea2023c103817d0aaa043a0cfd5510e421c2c038806f1d961a7434d8ecd03625b9489e80891bca37cc2ae93011d9e37b20c3c15d0e42025438581870d364e8c76686bb2dc9061e0ae819f0eee1d4c04a870b0142027c0378073030e16240d5858702d2122c9ca93111bae03fc3a886970bf2000c0b78e191bea1fb43e7888b0d7e1aac3548930830f01bc039927d1eca06a4201837d1c2105763bb80950e1605740c382a9012a01c403a80731e7a0b3c4bc807500e201cc79e80950552437c0fb81f51d963cd43628f4b096e1c2c038807515b61d1c7ac86351eb50aa604a815d0eee0034385807100ea01cc76682a91e7a3d3ca98869903d24bcc4a78f2f1e5a3d1420889231296080c4de869321710aa604a815d033f1ddc385818782ea1d420aec7210e1601d403780731c260ebc0ae927d1d9a))) (q (q (ReplayFast.packedGroup 6 0x1be0c5904d11224d52025d405012659c2022c0ff047d002e04a804b1186132c02588c3012a422c022800b00de260caf785f480df029c04a40459316012c461908b0129002e0058045134e0254005804512e6012c46187190e7219cc4d786810cf6268425b81571119011602588c310360254022806f0e325b0439c822f0ce601c40c3800d1e32259c33d84b680e301cc04a804500de01c47e381fb0096230c38c87390ce6442c16c881b2d8208bc207873504c901be02588c3012a1cf4006894500e601c47e381fb0ace0d62005c04b1186025403791b9001601c40398045012a1c547a9804b106e472436e898a801701c40398045012a1c547a9804b1186206c00580a1013e5b048858139237101be02588c3012a01144b991b911b2461c41b95cf0dba269a025c00d01c2012c04a806f03f6024403a80f31e3610ec18983df140103ce070807500960254022840f1096043c39d407590460114038807501e61ca44a440f380ea012c41180951d72422c4b9407580de07ec04880e10096208c04a843b00ea3ae44d780f3133501d6013895480df012c04a806f102201d40ae8165001e03820b2c955274225ea087c87d012a1ba438c810e82bb03840258811012a3c6c21d8627210a25ba037c06f10462044022807102b901d6070809102ca05f403a807110fa4c7c29a80e1102213ac2458f1b274225f2037c06f0c4d05f60be809101c205962e7816482fb01d4038887d263e14d40258811012a122c50c93a1087625f2048c07500e221f498f853501c2012c022840f012a05f4270809109d6286421d842c812305f429a80e101221384275417d80960aa2070c04b012a08dc0068321046a03840be83bb04950c8604a81fb0642159c025873c864308dc07042a9812a092e2b3873c846f003411b804b1046025412582a9123624dc4988eb90d024e0c4908739096e1c642ff94f9123d0aa63558967040628ba125c237046a1aac3568a2e846f012c40880950bf214f40fd800d046a1aac8438966846b012c408809512364e84191862d123d05760ae8f311d720f4a0aec949274225ca037c823102201c403986eb07260c8c4a4404b801a01bc025845a80df003c0ae406d8e6a08da025c8231d72012c37f804b063e0574411806d03f601bc35d816788ea3aaa037c04b10463ae435489a680db208c75c8095063e14d443e8811113601c403a832906464e8408886ef0de225cc27c809d0d76186c23183110b062672025c32b012a0c7c0ae881100de01cc02581fb274201b423b84750b7248541ac84c5013a385c12f8e1080db0574408804b03f60ca4088823506461bc4036832b0a924de42948ec302cd036e25a84230d3d012e0ae832b1022036c23b8eab222a012c25d816790fa01c403a81668097204423b911510fa01c403a84cf00964de40b3c2a90d5a160c49540db80da20440ae84030e1e036c01980310a4e12e4302846f08c2155c6e340db80da057404a832b10463ae443e889b00e201d403783530dde1bc418080db050a41b4125854325160d64231809d02ce0ebc00183210c36380c6f18931140a1a6c1d186ab0b0a381c4018e00875f01b406d8285251601c403a8587098a395c1908f2e849701b406d8285179d036e18086ef00da092c2c583af1bce03fc31480350a7a036c1ac458b80da01c403a80731e7a1a9407f8628875f01b42628eab06b2036c5e74359875e0252125c3010dde0254036854304960d64262928b01b60ebe053898286b301d40398fad06423a32125c06f00e637f4190800281b7025404e806d005e184c303824b115608bc25b86af01b50d4e195815d102201b419281110a860d4c836850b012a029c389435382ba20440228095064a04442a1806d0e1e103c39a807100ea15241a98285006a0d6426283af0b0e0e1c04e8bbb0d2a3d6a1d7c07100ea057c7a5435980da0a1401a807100de0d640af8de886b301b414280351022011404a83250222100c387840f0e6a161c51583af0d3a0d641c3458780da1576142815f00690d4e0ae8811008a0c94088854900da100c387840f00de01cc2ae8e111bce0edc0af863118820d4c47f455d80da01c403a8073098a3cf4352815f0c51100e38382ff064a044411a865924e10cae02288cd107a2044036827f14ea2c0402281fb06520c8c08882ff26560f1420a81b511250aa603880750b0628120aec82302ba0cac154899b182e100caf789f085533ae4154440386560574466883d13da0aa443e881100e201d42ae81fb23c20c8a195c15d119a20f443e809500e201d40378073263e100c2c38165140a0034275827f014e027404994391c2e0984708416583f60cac00681648657305c25d88231022226c04a831f06461aec05386ef2d760274195458780ea01c443e931f09c228142ae800d0915157604a8045063e13ac58580a689c3208c04a807500de12ec60b800d0d76029c04988e3013a38ec1308e2682cb02544ae86a902c9100e2e7815c87771aac108822300ea01c443e931f0bf201b450884bb24de5784a54417d92521aac4fd40e18e26038438986ad09c201d4038887d263e24ac4118eb90a0624820aec87d104601c403a800d0b0e1aac4fd86ab10fa01c403a931f02ba2404508415d949e01d4038887d263e208c022840f1422140c0be40e18d5a24a2022c15d012a) (ReplayFast.packedGroup 6 0x1aac57941d183a22c9c3568ca283a31aa44e541618c7a312a052c00d014a0f0cae68161014a1de499d80110e6a08cc85081d10d2a074e1c38d8683a31de4008823326762d620b0cf1b187601940f98a98814b01940e980a503a20b5c1108335079205840ae43c980ca0e660068af8866b0194052858505ad0886032816482c3019411080110a1e1ce4461881102c21824466883d118220644118a2902321aac57a8583160d0b5e0e980a503a2004400680650a1e01245f081f718962ccc8c5908b0c12088410088c31182233460d8823103220f42c141d180ca1d4c0e286730d0e0f243428cbd1986088444640a5801a51741cc80a50d0e19ec5e48a9b170245b429b40a58e6a074c0088387001a0744052807b00ee5e349fc8029123902960e983990e7a230c4388581001a0744483846328ba4e4c008912f0222480496482d70ef23b9c2d9872b276e441c06595270bf23aac05284c30669074639e88c310e2160428c949507321aac28c81d323ee29542fc81d08b030e6496483c503a6517400885352abe4d0439c88c31182161c355881110322b7c52e90f3028616aa1ccd2c9078a074ca2e8011001a28ec02483990a6a2f5465483010792447c552916f26810e66006804914760e6411091c123ed0e66008800d009228ec39d8b11118623344088823009a20f419185e114fe29949a98a9284431c34aec41d39f1e074c61d941f153202c42d98779283e3b9c1cc41d3801a132c461887d102230ec3bc806507c2087c6ec8a99219a02c405981d30a26022408893b7044205fc2cb80cb095605342c081f68b17052c0fb4587801a53622c2c6ab1641160e87593530b4a5b022bbc6ab002d14de99183c90d0e32a21f9cbd507d31aac56f41d1902221c429b9041274100a67d580292582386a075cec91d52000a02ec6ab14a90046008877b07e65c32008c77b077a1d4437a805d07d248642c180eb03a2004202ec05d285600440e880890aee18da2c1c77309fa1dc22bbc3bd13a25baa2b2d4890ce911ce3558472891f4904247455ba44606bc332405d8b7a0172075c3bd01d610fca03922280bb1dec02e4557a8ea466a2a4c4cb2ba9150e8c38edd09ce0f44180883d102e1e7420984152742434c06c8191085914d622191630b9e30f2294c3b71881110e61f86ab16090d5e0358431017e045c1ab43e1984e2b3c355804886a70f842218352802b1bdc386976c8017002c00a44d78016135a162c00b0589149600592828a03002c91044f980162822275c00b0f6d04ce005813289c3002c89944b780163a3a245c00b2ded1186005879288b7002c3dc4441801647ca21dc00b1dc10b7e00582de885b002ca724423801638da201c00b28d10f9e005948087bf002c9e443d38016452a1ddc00b0f090ebe00587c0873b002c3de43938016225a1acc00b22f90d4e00587be869b002c3c643338016234a195c00b22cd0c8600591368623002c46842d1801644e2154c0270ae50a7658484f10982495a148d72107c90a3693c8c6684cb2c1cac58b2c846f1d4c11b41ab835206ac93e424b8ade092c5f080a1001a2abc5c88237197a1ddc3908cb704ca312c94a89191932204487984972741099611b8cbd1d4e0282125c0a1046e497465e42378d5202840068b91038a15b464c8467046e2abcac8958d04060c0c5998f1b183508de354800d17222f8418081c50ada3264233958d155d07160e28016846b46c45c841f796661ab465e41c5838a173c07c80a083e702c405992ea831306244108c0e838b1aac58a41878d522cba0bec6ab166905963558ae082c346bc8c58bb082bb1aa40a5c6ab165d042600686a9171d03fe8648def1ed5028663e8109189e03fc05081fb02ce33043568b3702730bd447140a1814233340848c4f001a2e4c8d88be3013a1cf44618811235e002460e4109821233042e78ccb0d562cda084c0a1199a1a140068b930d5a2cdc50d80a7174a0be460e40ff814233340068ab1172651f464d40af809a15da050cab10c9a002c392800d172655e42b78c4f197206f42b68c9b022e01343e988371122052cab49101038a4cd4886819b056a14042b2404d822e49a2014cfab10b20a447d8401f89be138c00f85590d3600a4261804c8053138c26f801f0ab200a4050834d0d2e587a050c4e309a6137c00f855900521a6c34b855b0212467c0a09231015e03fc3a6813901420e1a09cd19f246203aa07fc0ff021f1d2c3a7844124c10426083810909861c24026ccff1ace0a346b840298d36130ca80401f803e156481a401f8ab2406400f8029003603b40838109020a3d642ad8d9b05121c2434c9001051a0a2c7198fc501c6131c50a923b20ba187c82892b120e61f648ca930c803f156480c801f0ab240646cd82890a9e156c0879001051a0a2c7198fc500ee013414e410f8ab6153c2ac8d9b0d320b44b7485a92c3e0e7407fc20b2439007e087802d003e00cc83685590ab603fc800869908de59a2087c0330ab2366c144854f0ab603fc80086992a62587c1ce820b297615ca07fc01f1b360a24146828b1c663f1426385fb142903ce328869481c320bc199927e814315bc28a409f9906476a04ac1f703ea587a048c3e702b627aa039d75500e62ae203ac4bb0622058429281f308de511476f9287169607d411d40738b9e4d9a038c1110311)) (q (ReplayFast.packedGroup 6 0x6a40488491299e005c0e784a5198e35f2048c0f9000e0bec12a82571b0e19e40e982f3012e056490486f50e9e1d2c37c81cb0122103421f41a98392005a0acc6f5182103e600382f303a61bdc37a801701f202e4061849306920dca07cc007145a02d400382fb05e61d3c3a580f906f617240e7815904ba09846a0843f1a664b2c45b4159800e074c37b86f50cda361c6af8d3b0ab210840698d291cf2363a07cc70b0e1e15cc0e9800705e602d437b86732bd23c2c37a866d05ea1d2c0e785b50bd6156407c842104b606cc386870b0de6005c3a7870f0e22331c0ac81a32b26133c34d8061094a35146c58cfd1aca355c15f80428347129432581491a1903e63a7874b0e1e1c4413480912ce2130c50b40978dea1d2c1134007800e074c38686fb0e9e1d2c38580f92f1a481c0d4826104ae068c074935f06924b9cb5780968347074c0d4801704ae098407c80070c5e1c2c6c181ed0002035c24e81a31afe35ec32885591b12347c26d823c835303e40e981a9000e005c93081c99b0e129c6c141a9a40e5e3437b86f501d20724b1982fc8347481c16490f725ce102c0748b7c81f3001c0e9874b01f23ebc11481a30352183a114c2ef27ae1b3c20540f981f2001c93040f985de0bdc0e9874b04521fd42e2867901f209746c3422983a6001c6bd86fb0e9e1c2c1af822886f71c2c0f6435f9af61c3437d932b13c108a63648bc2800f001c09f80c3016a074c37b86fb0e961c2c38782491daa5c941308eef036206a4af485730bd6183c7f5400783a61bdc37a86fb045202dc06282c9058e0d7c003422983a61bdc37a874f0e1e1c4411480e50492005c1a795cd018e124c1b9c66d04c204a2114c1d30e1609241a781ed0e9608a42f5434f8e1a1c3c6ec83498dee1bd40e486708453074c12486f70dea1bec2aa85512bd63b520e9c1d3044b1c2c386869483a71c343858225170a1bdc0e98309045200f4b24834921622c2427d84f71b5636841ee8da686931bdc11283091b0e09546af870b07ca36c41a4869e8697051c69943098e161c3404d41d386121c34385834b2592480404d81d30802072409a434b8e161c3c112870d0dea1d2c388834f06762e7c668834b18b90d3e385870f044a1bd43a587110d5232b42798cd918ca0d2e94a8072844b08941a7834b0dee1c3c052874b0a92230c43883731952005c5e5959f19850dce354834b844a1c3c386834a869f1c3c386809d014e0d2e0658cdc844b0d2c33d87110e1a1c3c38582252e5257948b6808086971bdc38780a52c9254d41a7869b1b620d2c12a8d86869f1c3c05286f72c9231a46d3869f09a62c2427d8da1089a391c6d09767131d0d2e6af83498c7e4df46d043098dee5e12114cd4f04b6361a09acdab002e5d9c93284a31b2d04a66c1849d1afd03e63a793f12f19025e4f18d7a802f005c2b78096802f112c00b813480df166c037401781f20c2400683fb012e005c0948c81170231b463b85db2ade045c43891230d5622446058b191e360dec64884371869062608881888253025c18483490c12003419e8097025208a44a843498bee1a34393870b0eee536c1a49571069e0fc21a4c68d29b61c9c1a4834b24fa1544a4540f986120dcc07c925d012d0dce04b813506120dccb25812886e704d43048309001a0cf41fd822917010c2604b8497286204d418480170d56173c5814309802e0dcc1fa86a921b2173c184437386e6005c354845686e7125c04b846b002e0dcc35596d103f6143c0068ac68a1f198436c9288892f04d41fd8097002e1aac8878b1887eb0fec04b800d0e421ddc1fa8497170230d464085db252a15b46364497812e3ab407c43fb87f611ae04b80170d52443c18443fb802e1aac1b9801708d60fec58f86b1163e025c304800d0d262b1c1148def0cc111ae235809710820c24392957888d715dc58143fb812e03e43bb925107f6112e2b6809687f7005c235844b08d6025c07c80170d26176c1fd84970c750fee00b800d07f5125e180811721924ffa235c097221e03e21e4d18b092e28a204bc09702690dbe28c859b13d1025e2bb83c9067a17e4a0f8609012e08a41b784cb1186204438680a50e5a14f40fd832305fe180a04bc36f002e0f2400685f9158e57bc2358b87012e11745b8409796ce0dbc26588c1211a025cafc86af2a5a2e02247d51f0a8511ae052821d0a790fee3558ac68793005c355836f0c12115c38c873b0c12003422b88c310220f240fd821d18510f26460908d0bf20dbc182860908ae005ca0f8e7f1d5614f423880a50b9e2c7c58c8f971d620f142948af086df0dbc00b43838a7a11d41118211179a3b0a1b7c6a908d60c2219dcca3139602944238ca4866b132c461881107c246bc10f430584460e52036c00d00d90b5e044955503050aae19d869b060908ce18c92fc80f3023c0ad815f02c601e41db80550ed244b42679555135a0cec14183fb07061c1428e40a5814a445a046c15f00f20edc3188285074a123c01a408780f2057c31483b70e1a18ac31884710ab901de13f83b700ee0aac91782f70436021c908807d0f1d021e13f83b700ee0aac10d922f05ee01e41194077876e01dc043808d0f1e08ce0af815b06dd08b63b4822c844317e438688f7050a0edca88815f0626570ca4b872b001a1dfc9c880db018e0224aaa967083e7) (ReplayFast.packedGroup 6 0xcba042c0070dee038c7e981d50d41007e3868015009619cc02080070e1609b4133809b0492007c38684c10e16026c37b80850cc61a7a00fc017000e1c34387855902b2043c8ab919e802b005c00f8041000e1c34385870f002a1a548848267141a00cc42892d90351005604880cf0182165c00f804b0082001c31780e7002a4b441318d411a6635b486a8d892ede0b4c01e80d303220adc8a088a1012e138200ac04b000e005412c855901aa34fc6988d791aa63474273974f0621035606a80f31a5a354469e8d190322139c09983e7028e4932079c0f309ce137c6b08da91b6a130c68340f381aa03cc6978d17033610b2079c0d5032210b46b08d1b056e0c42073c0071aee353c69d946d1b62156415b84e7062234a2048c0cf003e012c020800709e24a04aa580e722120242073c04b0e9e03cc4728084819f03042cb801f0082001c38686f50e961c2c3b780cf22121a54079954b06a20212067c0c10b2e1bd43a5876f00960104386870b01221b1434a409189e2005c0038d771a9e099c06481a9098e02440ec8d048193198c77280330929030600f80410e1a1d3c385870f0192033c06080a501ce13bc2eb85151ebe0ee200ac6f50e16096400a40e7802e001c38686f50e961c2c6d78d4d0ede35d434a80f30ca618bc6cf8d5d093236d46ca84c71a05033e00f8041000e1c3438580b1018a0b3c169851504ce175c34a8d4d1aea35746b4862f2fa903260258041000e1c2c387833d22125dbc13183510ae6175c6ba8d391aba22cc69340c18096001c386870b018203246d78d4d1aea34e434a82590c5e3574ba691590f425c4c8ed81471a26474469340c98e161c3c2eb85728183001c9688d850362102a025c70b0e1e5ec200fc01f00960104003870b0e1e09b413382492f62001c087401f80960104003801f0182039c2ef85e50a2a13b40f240c18dea1bec042865721aa0dc408740858e161c3c2b985d703c9007e386870b002e0304025862f000e1d3c38787110ae617942ac801f152a03f4ac981831da25dbc0648499010a35ba064c0071ae2363469a970519fd007e385870f0ab215cc2f285d70b92005c06080070dea032424c8d711b1a35fc1408d351a1e367c15a8259031e05240e38015003e135a064c70b0e1e15642b985e50096001c37a86f90192096408780151d06144c4e740c980960104003954b1afa1bdc260869e8183012c02087111a9e350c00b80c11a8e12646a284c1098e352467a84dd019234641968d090e161c3c2b985e5013e34b2064c0071a7e0ad438687110332489c54a8d088183001c69f80d50e161c3c32b8d3d0ab2346447581472f6234b2042cd571b6a33f2025c1a3010a08946c78daf000e35dc0208d4f056a179469d804b26fa15646d38d2909be0c42025cd3b0082353c01e8da100960722042c74b0dea068c3b98041000e1d3c04282ad09860302042c74b0dea068c3b9874f010a033c0928bdf03460104003870d0e16145434a80c901c635dc6a78d8f1b5e34146d8803d056a067414a8f60819f02143a586f503461dcc38686f70e1631a4ad484c1002e1a5499c83ec810b068c02080070e1a1c2c26984ed002e1a5407c8d771a9e363c6d78039019e0a5415a819d0109068e2ef82250082353c6c781a3036634ec2a881c9831e001c6bb82b501aa36840d4806708821ea427284dd101a36c46d38e5d0d3635aa0d1c70d0e1642ac34a80411a9e363c6d085df009700f40038d77056a34ec0c7804b09ba369c26297051a09012e0038d7701aa02442704041800e1c3437b86f50e961c2c388804100960154b9e84c104be094433681a307ca072427897850b721a94634828904f20c246d08da71aee357c26e80d5056607b43b98d8f211234ec0c7841105a107b6020804b04be094437a86f700aa5cf433681a30e160f940e487110e1a5e1426085b90d4a0c2414f8d051abe001c6bb82b31b42369c26e92911b8236bc69d8191012236e20e4cda32f69068e020804b04a21bd412f86f700aa5cf433684c10e1e0294060c6f721ba1a7a025c041002e097c0d480410096097c0fd82511abe001c6bb870b0e1e1c442ac8d290ae6179469d814711660cfc039404b8ab2005c020870d0e9e1d2c385870f0e2252fc2b985e50346012c0704041808235f402a80c104a6361cb9e8d7f036f127c00b40c1808235f40038d6d01aa1c34387871100020acc135880b044e52246bf84c1039203046c080390512137421988f3010a34cc0db8f12808301046c381cf894a005a020c03f039e0104386870b04a6000411384ed0d2a18bc0038d6d01aa362437a86fb0e9615442ac876f1b0a3b5468f84e7033608f427583971af6025c6758d628083073c003874f0e96103c22280e71ada36240f68d870082089e38686f70dea1c2c97441ed81aa294cbf141cf839e35fc0e9c499002d073e003870d0e1603cc13586630136361a079c70d0e1603ca0e4cd7d098e33ea0d9c03f007a351207cc0f9098e06a61f68159893e119207ccd05093e33fa048c74f0e961c4469d8149028e1d841968d28800f001c37a86fb012203e4b998007084e02441f58159027e03e40e98555069e5eda0acc0f90122001c0e986f50df60db4210972481f3024412481d2812f0d2c68f4091800e074c386874f0e1e0bec07c825504ae361c33c81592412))))) (q (q (q (ReplayFast.packedGroup 6 0x284178951f0a862e3a067c0110142033c0c78199183206cc65e800d171e05a40608169237243c4afd88c3022207ec15041b3819e06642c541a9800a0ef41249225209e3904b0590e303020fac8cd41998d5a06643548b32833306640b4893b019e003401385b6833305a449d809d031e003400880a112b6267c35695fb125a07ec9f9418f831e0bd413f9438831f033c0b4830b0b15033e067818e82330a4cb8040cf833205a47b7845d0346033c0b48011014246e4465889511862044398845d1ede1c5420786ab165a2b845908a292b4a046400b881f0a0a167c8e685d4834703040b4419982d211745f080ad02d2004422e8be1014246e41e488c319322044ad28aae831f00345c88f6f15f106261db831307ee0e9c9ea895682fb1abc358829082e306245c1416999921aa465f85cf02f905960ae8b3282b3119c00b413591822334846883d25f2471a094c00d18b10496466883d1186208cb1c91c92f723002087c0d9064103f61e590910c861b6472d4025804a46e207ccaab2da22ab2079c9f91555039e3558b0681ab013444840cf87920592060c687002d02b68cb8566813700345ba4097801a2e82048c0d90d7a20cc1d74085801a2d72040c80f1022423441b8b410eb1019e38a840721e257ec3cc86b5008e0a2c8ff404181b2064419040258e2a19ec37186d51442471c5ba8bbf1806236418088231ba222a41c6401f836210a48f74015a6fa1322003cac1022e32ba001c017004a007c00a80070e1a1c2cbb180031ab601046c98499094a36746d586950c5e360c12f85591a963494ba68db522b234043d091e3028a051c0408d108083005400180411b3a127c6d5806704be360a033c70d0e1600546d586950c5e01046ce801f1ab600946a5974d1b6a1fe46808853098a369422684dd09190106386870f002a007c6ad802508a25ebca4497831a02352c3178db48007009400f870f0946127425380031abe355c6ac97af1016109467b8d3d1ac20adc36f87ee80071274251800328f6097c6be870f101635fa001c0250566128c00f8015000e1c34385870f04ce098c34a80030182351422897af084a15442ac952319ea35446a68d191a12136c0cd9226800718bc159849d0946001cbb1974d0fe21fcc8ac913f0f5e1e848f18003293619442ac8d990aa2348426d84031b29000e386870f0e22455c44287f70006343c67f8145098a348c6cd8555233e13546cf83df1b19000e38787110e1a2214bd780030ab205146794025803e0054003870d0e161c3c6b98d532ec600943d09159002e128c24e84a71ade35c46bb880b084a1a5469f974f2da50096003870d0e1e009491a8f0d00ce34fc67c803b1a1635b404980e0804b001c32f8d6f0e1a1c3c24e8d7108a25ebca918d0b24b215640a28d1c803f0054020870d0e16007c012809b1b5502060bb8d36804b09646c1401f800e010437d874f0e9602140488259012e0a2405690811d960cf41bc910906aa0ea400f8d771a9e363c6948295033234140b8816d0ec2394c012401f800e1c34385870f0e22007c1e08081019e3474685814702d634c2067c70d0e161c443738ce318ca571c6a18d09082205ac69640ad85120964386870b015a007c1dc40ad800e35dc6a7828b1ad5025e0488259010a001c00a976300821d3c056840f06f2420415280971aee353c6b581df0ff502b60488259010a001c020870d0e9e1c2c3878711015a42048848355019e007c04b83c101020ab407386e701aa31946848d43082205dc69640e7800e342c68e8177028e34c206ac70d0e161b9c30a8ce2819f001c00a8d771b1e34a40cc843b026a36c2056c09104b2021400380152ec601043a782a5012e35dc6a78d6b026a4e7c6d840978e1a1c2c00f91ea8123021400380410e1a1c2c34a826c810b010400a800704a202146b6825104a6361c00f824528f6079c00397630dce033c14480ad1f06024404b829f1af633ec15a8e1c815b0a24388870d0e1602b40fd86f7045654d413f826f053e30b467d90f505da3c32067c70d0e2208b204bc26f0e221c2c38680ad03f60f1404b83f9251a30b204bc26f0e1631943868ce30e2202b40fd822b21ea30b413f93c4812309441298d870dce1c2c00f8f170e221c34056824503ce07ec37b8d63056202441e2920d1a3e54d4385833d0e9e1d4ca878c2d235e4644407814d032603dc43d832b1c3e135426c92d7038902466b186f70dea1bec3a7874b0e160e9cb498d7b185a0e2c05e8d2b0ee605a42c486a4810b010437b9081243e1a82020c0850082005404886570cc636ac6d880971a9e09446c340978dbe0adc04b84a31b2e5ebc3f78d04812f00f436f82b7052e4b4a048c0150082024412c809681835dcc6a540978252005a048d767002d02160208015000e35dc6b986571ae2012e24e80168083012c003804104a235b2025c085000e010400a8d73094e19cc3178d3f212e1ea41368889009502160038041002a1b846b94041802a010436e86e71b5a198c00a81b71b39010600a804080971a2c344871109610106386870f002e129424f84a71b3a364c92386632f5e01546d68d011a960adc3f7401f8dee1c3c052809d05aa48fa00ac0150cf219cc02080070e1a1bd4385870f002e026c025826d04ce0924121801f02b213b43318573021e498404292ad11c6) (q (ReplayFast.packedGroup 6 0x573c15982c48213029405f812911862044466883d021229f49fa8a6327a62a42084c0a50252233441e88c11032230c40880cf08862f444c39435028643ca067c0a50252013446140bf814a042203ac0cf020601d405f410997e22aec8b68ca6817f47dc008893b0252230c02681d080eb2b6449d812302061cd408480171276033c081807500ce052c008812911962254460908d118621f40b080bf0c1604662cd8a3d02b902fe40893a11046334c59c8119017d058600b893b019e040c03a8067029623ec1c48011127604a446088cb112a4234461887d0c1605762cd969f29da21d49ae83db07b255b4283848b073a21848ae923726ca15fc28f84ac8297004449d8129118620448ba90cd1ca2019c49d8be5176654cc2cd83b10de20bfc9a64129a2223b8a03ac1250022502403a412580063dd2084c47315c9040e07f8735001e15ca07fc003218d033e0018123002e033c863893b173a2d7438c8011174210c440f80ef8b2e166c073d35100cd033e091893b159e1aac5ce40a38bfa3e32050c067014217e40f5932d283e12ec4ed823b03d249bc9a784fd0ec631a2050c06702ae1d342fc81eb265a507c63884bb142e537c9d4926f1269019e03380a3002e033c0778c4b024a311428280e7189219f407f87770e8a1d0c05086b1208a41242fc829d257503fe07780670d2603fca63806681ff028c0678a8d00ce03bc2b685350e8e00345b980f3822e03fa073c0cf014603bc625815701cd03be06780a302c1033ea6a8066815f388400b40a3801a005c0518067015e2e3c5c8856f0862141416d81bd0baa226441e8df90b9e2b2a057c1290147033c35680f30b9203bc03380af0ada028a057c0af021103e633e801681e7033c07980af0206052c06780ef00ce03e42b88cb5072232da07cc0ef019e052c079806701f232cc34685cd196d04260848be08297049407980af01de028c5ed41098d56033a081c6ab17c103ce35680cf81de03cc0818109001e028c0a580cf196e040c084800f01e603bc05186a9029702bc5ee40cf8212003cadc80cf037a03bc0818109001e028c20783c327f6045cacd86a918360be45f0411386020f44409410981e60592081c1031666040c07981868207000c033877d214103ce033856f01e503e62b8806681e7182405780ef00ce173c2b6810281df000c03380a10eee08dc08480ef21422cba077c109019e019c05087770e4215bc2b6814b165a4a5459040cf80ce03bc52f80cf01de297c03380f92b821784079820311da0b8455740f381de297c03380af01e629e40fd89e7155d03e603384a1015e2aac53c85f901461a4c95740ef8b9e12ba051c30107a2028c0ae8aa101f2206c41b88d9130e434c20984151dba0acc2ce8423122e03bc7d140f987a2204441193a121e603e40fd811302ce104c16c829714be0f0c152938504fe17820b3c1bf03720c0441c8835107620748468895130e434c8c3956d05820f4a07cd0f302264e8402381fb07a21c74180806713de264420a859f03c620e440e89870016146cad886110be603e20aec3d1115a440408b8835211a461c05486d71931028e1e8806b1552569408b880f1022028c8468837230e3b7420984150582064427380d9096d0426067806682072b845908a5f033e2cb2057c067015e16c408440af815e32f405780670206443c59940af82060424057814ba21e019a057c017165a103c033850514be09943008b2d015e2c82084c10300ce2cbc42380a102062cbc08484491831042650382f882071aac0338cbd0d2632f40928109081e019ca6f846d000632f450980670e4e0c4c2fc92bb265a52d49c8810d02065532092c56f00cd04260338753019f1aac125408186060492033c16700ce07dc00680671722033c62581691426020426582f91186306c4088303064607ec0b8408182d2019c0b380a71979019e354808102ce00340678c47171e019c0848c1902e20572084c0a100ee052a033c167001a2e3c50380cf188e068c0b491b911822334846815d00ce306417c818e80cf0f2c03391128103059c00680cf02d207ec08486810d0e311c04081c4821307ec084816902ce462c3548a0717ba132c4618811235e306417c814a8213059c084408182d21c5404e868117ba2e3c1e880812741059e06785cf02ce039c6254167800605a42fc8305283e173c006819903662f845c88b33038e059c75580a520de028450e8c1b0a1649da0e3c169033206cc5f084cb118620440068b910bf20c14a0f81fb065204440e38c99022e2aba0e3c21120da4dc20d9c003033205a42fc8305283e173c0d981c703f608440e480a520da1aac57084cb0e5a230ca9587088393071c10881fb033206cc05086ab000605a42fc8305283e173c570809d2bf62bd41899276838f05a42fc8305283e173c2b38e7f02ce3aac23880a501421524460908d0d562cc483a95f9078a14a457a41b38b9e0e620ccc1690b9e00340cc80a1038a02940b381fb03661a1c355918b159506ce0b4816703f608d20ccc33d02d217e4182800d019e0f440cc8b910c1a209441c88db082a461c0da86af12da4db4137970118360edc8d881fb1d56021c2628182833305a42e7800d033211a457c419982d20f4483a85cf001a0b845658b310c1a39fc46d81fb230e1b748c5418f87862f740678c4700ee) (ReplayFast.packedGroup 6 0x5b648d7804703fe054c1178ecb048a09241a38b490bda1c1437e88310c8e5b0c35786b901ea113c3518e9107760d3425d88050ffe019c17382730b363fc47fa8fff078a156a0a9c047067a00041c79329251e053407883c508c2582c2f889432d86147c03340dd8b1a019a040c6ad0c1206ec04080dd0ad6029206ec60901ba087c0408dbf014a029c26588c31022027400680dd0d52309c49c96d92b520c0c088819d16924ce438b81530a2e19648b88a651fe606f46e6419dab5224e405285232449020605384cb0c12003406e86a9066a087c613808116a1037635483cd0d5a2cec30491f70472019c05384cb119a20f44658895013a0cf4304838903764cd4a2f9569037a10dc06e82b529ba06742cc835284730f34617408b979e0602037cc3900cd008e1488239052a008c62e806f01fe0ee2037c3b9051633440338ce7001e01ba011c291053e0c7c1458ce7081e0edc04583b9001e008c049860f033206142f488ce854349c49b7429f984a0a2c2078381128e0ee2145c29f0516309214fc00d173e0e2411c4295982e0ee211cc3b9184a0c0c55c80930472003c652940327fe415403342399572045c0078ca48117334414a808b0a06019c11c8415106e20d443e908d0eba1d6c35786e926665c6c2be423999a206f455c412b8ba6019a045c3b9081e1d4c0958380804731740af8ce3146e024c0cc877919ce04ac13f922f14ea05f416c808b173e157c11c8023067109d68258274853b387c03342958b92165c9e192cc80df01bc652412b878a0f447928bee811709fc51b8413144220dc375871d266620441918bef011600140fd83131e4a27940954291801a2e7a145c0771689092e03c824a850311dc359408b800a3c94917808b07ed08e61da823884f340bc815857b1e8d0996a91823f0bf206e2130c32704ce15e4113425d878659c2046c09304fe199c91782f914ea086c1779271087101c68d790cd03f601c2032c06500cd000e001808c812b000c04a425b8006191212cc0031481095600185a68497000c318423d80062a220fcc00303f108ee00188fe846f000cac142358006587a115c003200908a6001841a844f000c50a4225800648f2105c00324ed080e001929c83ef000c20e41ed80064e420f4c00315b5079e001900683cb000cb6b41e380065ba20ecc0032141075600192f28393000c94f41c7800658420e2c0032b0106fe00194488373000cb0141b380064ed20d1c003262106660019344831f000c1054187800644c20b8c003054505a600190ae82cf000c3a8416580061c220a5c57f2a2a1742094d3350375021608c80a5010e07ec0068735002e0214343812909e502160428119010e07ec0068075002e052c0b2873d118620448d7821d02ce05c41d891c302d246c453b4171a3622eba0b4c73d223a232c44a806b0a0a05242ea41678e7a230c40880a5017e523c8c5805c82cb02940fd8129abce04a20aed1b117a9052e03a800d010e046410e873509e6536403a80870422088c00b800d010a1cd4279873d283e17e40a587310e2a10c4175881f00ce165c718414b80ea021c10e8735001a13cc08c80a51f9902160438075043a1cd408c85730232021c0fd800d002e052c3438119014a021c0fd800d02ba14d404286ab147e2b120aec119014a1cf44618811001a1aac0ae8b2b14d22b5cad28aec82c3118c6ee415d82321cf404381fb00ea1aac460908d001a05740b08adf1586447408b8a5482c3462ca8f868f15a1057638a87350232029404381fb0d560e1c006816128c20f44b9f95df25ce05720b0cadf1586523c52a415da0221cf4208813482971cd4279930b025346c480b8bd5022e29fa08cc0750213374c2b5868f019f11d4bcd847b01b60e0c6d984b911c229d490e82ab18d1021e084806700ea3aac23185f90a7a173c2b38ddd07e6033c03a85670bf214f400b8eab08c604240338ddd0252232c44a88c1211a230c43e88231022003439a808700d646fc27981191451021e38a85f9072a14f475585670e6214d48c383d11dba1abc9a0859712da4db40da826f098213142f59701284e1d34088818321e6021c5b440cf80ea159c2fc853d1d56118c08480671bba173c0674129814a46e44e38738821301d42fc853d014a4cb411d84bb0b9e140ca5481f50a56000ca7586491dbd033e05292f0817f1bac38a871906462d8a042c7150e322f1203ac0a700ea021405f800f037502fe05f814b00ea021400b800f16722d0c4bf8fc8817f01d439a8289010a02fc291872b02124b3c001872b0a460e1c14480cf0d2a09a489894908213000ca5b8a14819f000c3958523254e14ec8c4927106e902fe067860b021201d400683d102960574180812924aa39449f588cd028602fa0aec43120f249520a5c56b01090426a4c80cf801e021205fce51060220f492a908f07a244a49f495cf09ce0adc0c880d929560d6204dc4e70a4902160528075017e025c03a80bf010a01d405f80a50e6a04a4466883d019e026cae7800d159e0b84279409b80ea02fc04d40cf80ea02fc04d8075017e029409488cd107a230484688c32b9e461c92a8edd05b21abc0da859724860f3c033818b172d02fe0528129118220644618811017e0424144814b019e2f448d38534829704a4466883d118220648468a7d27ea2a4476e848f2ab6))) (q (ReplayFast.packedGroup 6 0x4bec15041f78e0e4dba04cc09920cd070613f8093036650e43c181f7038108be117823918850b0e161903e85d7058c14540bd8ea6026c05e800d022a251c27942e7818602cc05c8e7685c3153c03342d981821aac05342d5813a1aac04d42d3801a049a168d03303a640f2164c1d31d310b1610680dc8587410c2bd8f4c801f003c08f42bfabbe4b7c28a42b5801a2dda159c6ab15cd0ac6025904484831b2c12f82412345005e2548016855b120c00b42ab8a0e005a154c4a3002d0186030801680bf017c00b42a5894e005a151c505002d0a7e3418016852b15d42e342918aea424a033c58f00cd0a2e2c880668503164c033427b8b2a019a139c4bb00cd097e25e806684b312fc03342458b5a019a120c5c100cd08e62dd8066845f16fc033416382c6019a10fc53100cd086e2998066841b14ac03341ffacea155a0f7c3b10cfd07460f781d083fb15bc57740c989f603220fcc33b194d008e1db802283e70edca5341f18a4e48a20e8c24103e1070690c8902824f13cc09381bf8d52173c00841a98e8e3de20cec3b3002d065e00681968333096424a419783ca11f20bec1870599058612c947882bb16f403340238636121a008c01100450556008817c82a700449f04073802201ca05ec0110179052e0088418827300440e0413580220f92094c0111499049e00890da823f00441dc411980225e4208ac01118c9040e0088bd681fb004459440df80222d3a066c0111679032e0088b0e818300445a940bf802224fa056c01119b1029e0088cee814b0044658409d80222bfa04dc0111859025e0088aea810f00445fc408580222b5203ac011195901be217826a804f0e8c9294025abe6019a008c02502321ccc01280850a82009404281190e6a004415497190a8e179c4494011804a04640fc80750ad60094042846f08ee01bc008937f004e397c0378011004a046426588cd107a003419a81bb052e55a48fb402780de004401380250232132c4658895002e2d0c59c8505025247da042c0250232003c19885230e66049c0909699010307e411d8313040d01d6037802712661aac518406f804a4b94067856b004901261898164802300440128009023100460128011010a01241de80270102040c00680750996230c4088379013a1cd419a83e1043e397cad490cd022206a499c86952076182c01280170996230c40890cd008e0444465889510fa027401382c300de22c403383d707aa46fc2cd8875168633740a5850703fa1204290845a810311740424075a7ce01261f18084804b00942e78048804b009c01280cb156d0096012947d004a009c06f8ca280e3036415b809a8093012419e8086809302040248567044608440fd8075014a02742fc8679004a01c40358bd90e2a025c19186f10e7623048c2908d21c2019a04bc049013a02948d58bd880e30204024861708c601c440a881710ee23344034071810201242b381fb0c2e118c052809d004a003405f83230de231ea024c0850996230c4088081004a17e4a0f8305012e0204a0f85f900923aac231906f1bba01c2024c0a525e201d403580810bf2507c22e806f060a110c1e283cb009207ec7558471014e14a40f940a78a523052043c08703f646c40124075819a02b48dc88c31022029c040802500ea019c06081611d55030604285f9060a507c04bc1fb04220c8c17f820a80eb020405280970b2e01d204bc0cd015a02042fc8097130902b604080cd014e009406080ad0ace07ec38a948f013a29fa066c0a5004a029ca3e8f9d1581029e05292f10102029c3988534814f02042fc941f060a033402481fb1d56029c837820a8093033488888c3102202042fc8305283e009446b832305fe03f40248c1481fb02042fc8305283e1aac57980498092082a066c025010e07ec8d883e902b9029e040809d004a5a24285826f2226521a040c1d10102009408b91f681033d0c0124049850a5a22012c00d014a02040128049001a173c7e64081804a173c006804929b20094052800d0092020403385f9060a005c3438ddd08c64074aa992bb1d56036c634825304be047c8098084810300942fc8081012f1abca754081804a029403a85970f3d01d6af994250bf20c14492803329a20c3a012c0a5001a009c5cb809712be00942188075077a029c0408067022a4444465889502a9020688888cb112a230c43e88710101029e00684312222232c44a88c310fa21c428180a680eb009c04b800d0e6a01243c181b3004e00345ba80fd16d500960528027012e0034024807516d604e45ba83cb0d5604d406680248273003407f83e080eb029409c83e300e904e6006802712be02341f040a786de019a040d40b0b361464088814a80e306fc033406d91c606641da830704f601b4a74818f01d2065a036c46f0501009e01380810436029c1068017013a132c461806d03f652bc233846329c6044440891af00e21aa460a89a9251501c605380f50101009e03880a7004e0202038c081014a5e2409c801700da029c26588c310e2208c40887350786024c03881d905f245ac3c186a90a8a45dc98c85dd08ce0fbc32e41398272020207ad78f05f101be26588c1211a027487791211fe21abc03740818d5a020400886a916a21c5449c8735001a13cc49d83790996232445188c310462044460809d081e0f8c1858b3b15fa) (q (ReplayFast.packedGroup 6 0x372056c37708610276152809c814f074c83b40098012029c15281cf20ca15ec7aa40a7854a073c8344009937e0aa4004409d8552012c831407580ea09e2043c0c1010e40ea04dd4d50001025e0b18956810f0a9481b4079800201de3a281b280eb074c06d40738d220006007800080db09cc26640438b2e0092008c4ab200609ca000c001024601ca000c0110002047c02180a700da02f2039c001023e04a42db406583620a52000c065070a004403985cf000201d416c8731015a01dc2cd8087202a12ac8ec8eab08c6241c437908d00f1021e44088dd00f343a422e808680ef17e413980e7253252a410b81f5011501961698011022a004403985cf00ee019416c40778b9e0f2c06f8077052e0a4c07f91c880ef43d414788ec80e7000404d4043801a01940934011802217242b940118d5600040df80cd024a003409380650d56032c04e86a900220b6402188251052439c46f91af2bf207ec03c40438d5604e416c80cb013a1aa400885f9251e244413786a502aa09cc0a7807305b209bc0aa86ab0272032cad4809d0d52004408c8097008604d46e194d0808717e413786a5096a25b4355862f0e3646cc0eb9281068e426c06c838f05ba07ec0218e0b098a3aaa039c5f904de1a9425583030d56143c09791872a42374406c88dd0dca5f540f085a1055a13a2032c5730ef201cc0ec80770ef207640d982d5022e448c03240ff90424a3a07ec04b2a923a6207ac2c30096036e81c8f490af640d2067d1cf01d2031417e828911e503060db82b0817f0aa40259028816f0b2474b40a5a092411c27c902681331c14380866909f639ea045c20d02a102161a18107028101ee0b18066806309cc264402786021c744c8400f8ada042400740099eba41fc2bd907c800b069414a4003a05a074c81b400180060494000807a8007009c355865b0006029401380090d56021c00080b72f120014042802f003600c40f981110b5d02162fc83b7132e026434784b908e2036a03cce7f026900261db83130012000cbc480a50bf208cc03c820a8013021418981c5001102162fc80a480130294001978900120edc0af80988003029400081fb00065e24a584001801a029403680032f12001401386ab05b2049c23a8085024a002400080ad019e021c0a6815b0b36168c9d08089101e427c267408583b6000c2b58782804f01b40458027010a057c06083b7017e047c04cc5f91d8618ac23c803524e20744142953e811702641db8224804f00cc042815f02b601b40608099076e02fc1128aa314ea4c64013827101fe047a042c099076e06cc9ba83b700da02fc04c82330366022c11290e5001a030404281cd02ee05a490284d1287e014c0c491ef0a5102161db806d0132089404286050972047c63884710d1e036e06d8c68810b0edc3e8806d017e08cc01a800500da0edc05f8099046606cc04580fd001a052c04285af023e370c04b408b831e179c6d99505011503060928099813201b406682a301bd026603680cd000a000c060859b013203d407e8001029a483c88240f580da047c97280ce816f01b403b407b80f6000404cc1b300061e0a03dc1b300061e0c036807b015a1aac066407b80da000c16c800905a6001403d8075010e563c039407b80da0b4c03d86ab01f901ee002814d27ca21fc439956f00e500160b1807a8003000c9ce8103076e08ccbc48099016e06043e88005049a03d41d4822900021bf48f880da800301cc92d87a5000a04d4061812d02ca00c409085f9290a2ffc000412d8c5200d411d845501b503d603680032f121c1493880db08e2047a05bc3b702ce12d4061939d08560ea465d87070e021c14173869f09fa15a204cc00302060edcbc48099030602dc261808901e900066dd80010c7e524a07ac3b7046613140f7831b04e102de0018103076e5e2404c81810fa2060c04480032f12040c06381ef0ac21c1418d927118d207c4096407b800601ec03e80ab016a02dc05c802105d60494621407b876e059c07a8153046601ec0e0870704360ea41d68035059e546a0e0c5d900cd054e122825f05d503d61db81670006040c07a825f05d60a0427e91de82070edc14183ad07561c14bba40f580f60edc11980f503021f449388035075a009410d82810d3a154c0dc40f58f0602660e5874080f7087c12c828080f34bec3dd862a80071cac04c806d0252047c0d980030eca1d9c4b6936d050a44ac03d4003870a0edc2fc80f52b860ea41d38283050a03fc06d862b018e01e4044800281eb0c6407a80ff88e211e477b40f586320c6c1c283b70bf218ac13880f5074a092a07ac3b7044a17e406d82d70a2901ee39583b7050601ec006869b0d3a1dd41fe839f02ca12d406382d701123a140c240a580da047a04cc099062601b477c85f9023d026603688f70506088408f407782a603f2036c077038203fc036815b02be029401381d901ea0084ae89217013102960e080ff014a01b40af815b00420edc13f83a72e061c1c382831303b2493c2598435296e4a2c9eb9060814b4cac0e0806d0626058c0a680ff004207dc43f88db04ea1f3425586af263e029429a9187020507de873830d024e0bfc9b984b280db070407f8021076e07dc1508fc1076e024c307806d02d20614868812129490a860e080ff00420edc049860f001a05a40c2920509a2) (ReplayFast.packedGroup 6 0x6ea058c1ef04e60422047c00f03b601cc0b68129001a075427f823b011e02c48938a9505d208b2047c4ff03b601cc0b6800d011e5eac8a88269152a08b412382e8811f13fc0ed807309a2023c116809d03620b1c2a6822704d108b6039800d04d609b4121822c8477076c039816d0e9a024ca74960d08a6159454182ec83ab04a40068003037e04a4001867703b601cc0b6874d001a03a416b826b04da090c28840e981d206c20dfc2d701ab024c360825d0629033606a910c817b033405e408985c6003490e811f24561454a9c808904e60a44007843c82b740c40db9028829f053c354815a835f1aa40d7418983120a8c0ea416582d21aa40df415188620a8c5d1414b84760542086c10d02160592019c00d06ad00ae0a58b6f031d0076019802b003a14a2017c02f0056007431482850d410006025800080b303fc108805885e703fc4cb40a785e6073c05342f3a0d606dc82f42bf80a606a617181968137026c15f40cf8136033a000c1a900010ad604d82b4811b026c04642cb85960002178d5c1000106ae0d58000851b026c14642138136084a177c09b2ce90bb604d90fa85d7026c32a800082e7026c0b942e98136107a173cead0001085604d821485c72fd400041fd8002026c0fe42e19b92000216ec00101360b8a16cc09b17fa000216bc09b22850b5604d888685a7211c00042cf81361b4a161c09b12fd0ae67e580008563202400042ad85720002153c09b20f10a8604d8f1e852b026c5244293813657f20ddc09b03750a3e04d864e8513026c9034283813642d213ed251000109d6511800084e3026c3ef425f81363ed212dc09b17790966b87800084975ac4000424581365b3a120c09b2c5508ee04d95de8467026c6034229ab320002112d5510001088604d93fa843f026ca9d4217a7460002105d27d000107fe04d917283ef536c00041f5813651d20f9c09b257d07c604d894c83df1ddc00041e38e4e00020f0c7250001076e391800083af1c8400041d58136314a0e8c09b0a69073604d89c48397026c20441c5813610120e0c09b18b506fe04d8c508363026c17e41af81362a420d6c09b1525069604d8a8e833b026c5bb419381362de20c7c09b16f5062604d8c608307026c5df418181362f020bbc747000105b63a4800082d7026c5864169813631520afc09b1789056e04d8c66829f026c62f413b8136315a07bc743000103463a28000810b026c602407981aa4cd203bc09b28b5019635486ab17a200962e78ade80430004001837d003f00040068003003e01dc0a5401f804a008400f800d1d4a3c240a282da804b00840068025034232ec0a5855901a2414a012c021003e00340a7802500ca052c09582db197605540d781491f3d01962aa9056804b000c2cd80da8043026c00180210ea60d440d68405076e0212010c14f001a007c012809b0b921d4c16d806528ea595c010816280cb09f416d40258136000400f800d029e17243a9800305b60094010820d00ce301c1db837d080900862e487530b360194010402581360004001837d25bd008675d81451e41007e000809b00f20444006814f0b921d4c001920506fa055420295df25be058c1db802102a21f44aca9707003e009203cc00100060df400683630222053c001815500f2052c06d8f0901ee05ac0a38f8681ef003403c814b0006053c088815501b63c247a8819301ee14243ec87cb02761c748fd8597041a019a03cc079000505566de8b5b01e21c746e54153876e058c1d540e5813603940ff415181364bd20a7c00d025210c20a5c09b16aa2d5a078c09b0a6a0f445ad40db80020df4768855505c1034600080030e8e06dc82c405f81361a9a022c09b00021aac8878a588007000400180450d26000c02f94e923ed011681681cf2089000e00180451d3a00ec000805f01b61d0c0ea80d11c51036e02f80870aa2034471484c502da036a001cf7d008a3a7402f80031c52034c01d8c8300c5000e7be80d3008a3a7401d800300be03c4043855929e63bfa078c0011efa034c0078045001a1d0c0a58fbb03b200043a18693009e011474e803b001e017c23e81b3088e1b0c0b38ffd00c605d40ef87a11e9a03c41dd414b8c46224cbd58ec880073df40228e9d000615647068efe808b053c822814b001a01142a68151039e40b20a8c23f152a04040a84045829e41140a5800d0aa24df40e782c5205a0114161414f8002003409c814b0d2200520a5c00d206e03040578139847e2a54000873f0c3a06e206dc2c30515017e00080db1efa017c23f817921f2000402f847f001a003c9028725208a073c132902c80bf000404d80db1efa06842b7967528ea44d47148a49201e1c9402f80610a9e156400180870e8604e40d981d90106096c0f187ad1f760ba47fe413980021564349808681b700340a48a471d3a0cb406d4135800206743a381a903a63dda082c06b020a10c2097ccdb054e1aac2e78b3e825b0a8c05441298ade0002093c00d171504961be8000824703bc4f741218d5207e203ac0750515047e0008721090a566208ccfb903a63eda08ad507000104261209538820f165c2cd807a820b02b49ff410386060c045dc40ff8d26000206fc2910a5e04142b4405990a2016206dc559015d03660258e98819b166c10640cb85461d5a05ec0010e4a165c2cd856926fa)))) (q (q (ReplayFast.packedGroup 6 0xec01b800f001a004c2638d911bfe4f9cacb86211529004e007800d02b602dc08c807501ee03fcacb817101d5001e0078001001a001c0e9804b036e000c02a806100de051c0a480131df6056c05b8555027a03dcacb9593205e01d42718191001e07640d9808300661eb40de8393055e0a1c86581ba8027004c26384c100c60034a5e8139117d018e00081e3001a155409f832d058a509c031817e80df004c00081e3001a04d47c084c101ee04e47bd94bd0aaa04fc7bf82c50af63cac031c1b301bd0156003804b0006004c03e80630f461ebc02a8135098e020c6fb4055800e074c0db804b0006004c03e80630f461ebc3d087c700f2023c2aa8677161201540ad82d1205e03dc0c8806f0a02033c80440558002001c0e981b70096000c009807d00c61e8c3d787a10f8e01e4047813d0aaa4f9c179805506fe23ca02ac4c1098e20fc33b8b091c4e01541a0408f801a3b4c7818efb0272131c724866f1bb501f6a8180d3098e04d203cc00f00020cf4006975f21ae04dc09a8e6301da59ba003c001067a001c2aa8efd00f2004c7bc80d321ae051c8a2407980023bf419e800d0006021c05780d702723a6407e9768800f001c0008ff3001a01e411f829305e501e6a1182f2800f00047f99039001e0034047903d2282001c0098f7900f240a404a80752b2601f405b4095839e40ec07b819101a6003c006809f0592565c0ec81b301061eb41c982af057a0a1c7fc407d800240a40e7903b01ee0644069833d23b605243d091950f8e126c0998e4f1ff2402c0b38efd012a392a03cc0131ef2003454a84c71d32027c7124013800214e40ff4007800245047f99039001e00340018087015e001c06b80f7152a5eac03e80131d3201e40b38e25013e3de4072816f2016020c7a482b70e6d023e0008ff32072003c0068ce1000602bc0038a952f5601f40098a0f1d3201e47128fb9013e1a6c7bc8ff901ca077c760900a800f00047f99039001a000c04380af01ee2a5403c854f027e06cc003407980023a6406b833d1dfa03f48a28e4e80eb388c0e98e2480df074c71184c300ea05d40b3405589a6450428a80e31c59001e003829101b901460d0800f00a1001e07a827a800304a40038ed10002015491c860e80ab00041e180071da20912000c12900aa001c2ac800101fe06ec8fb8e5f037a017e05782d7026900060038559001e015402f81bb23ee397c8ab81bd028248740d080010005017e07f8055800e003402a81e10a9e017c8fb405580aa001c2a7800d03c2017ea0f92bb0bf24cb46388479046a4b6c64b4055800e06ec72f81bd0ab2015412f808680ab3e040db8f788037086c06e400780aa001c73f808e800f015407f8129043a01bc00380030cee03a4540400780de015407f800703ee04a40c4801b00be01e4151813a80bf015407f800703c205b400781d1001a060402f819280df015411181fb01fe001c0f0816d0e9a003c0e88059025200342fb952908c64f9c179822b0372043417f80a30006006c08282a32b22064a00dc1a5054606b2003c00f000e006c037805501fe0ab42fb862508c639fc10881fb03d61d340ed8129001a4f9c179822b0372043417f809b0546000c051d21d043d026e21881050a1e29ea037c055003639fc10880ff055a17dc31281eb0e9a055c0ed862f03ee04a4110822b05e61c1c18d8101021651fc0e2823305de05cc1418569000601bc33182a501ae0292003c12900aa006c97280ff03ee00342fb862508c639fc0fd812f01360a8c6578bab000e3daa04dc01b03b601542fb82ad025203fc0fb93e705e6043463881571cfe084431281eb0e9a000c04d84c124ce52a200dc0550252003400d800f011e07ec10e80a3017e2af46548bf31746067c66a40bf814604a4159800d07a2143c21882d502a2016a051c05501fe07dc5a640a1809a20dc044c89100ef55a437293348037015407f8129001a003c0f0805902da1d3463893e705e6006c044808f00ee4204506824f0f124e6406282ef0cee066406086ec80ef07dc13582a100ee12540d3408f80aa03fc00780592921022602a80ff043a524203cc05501fe07dc35880f92092457c2e785f901460a3c135405f822e16bc050405580aa03548fb4055825201e415d807900be0154007808f001a06f405e85d1112221c405f80cb17a62fac0448b5e817f00345ea8b6117da02260ac94c480f3017c02a808f0e3a0f4403c81bd017a282a03cc12901aa397a02fc12902ca015404780bd00be070435680d502d5017e065805e80ab003c03c82e3025201e4044800303de075c047800d00aa0ae40fa8271052a06642a58255017e05f4a448262823b07bc368405580f20224001811d03ae023c006805505b2058405f82bf023d01560f781d7001a031416595130332098c05f8055032d047e00181ef03ae003416c8161017e5eac8ab8197059a01540278263023e0764144411f852205fa044c12900f207bc0eb808f001a487408f8271239e152c12a817d04c652240ec91190111047603c808f03de075c006820d02ba082c10b856926fa3c740f4816104f60c642b141098f86047203cd75b0212053c094812f03aa3394151800f00f207e20eac33701ab003c1e1808f0252003406a8093037e0bbc26884cd2f56455c54a8a0f049a0bb4131414f801a083a084c14f05a6) (q (ReplayFast.packedGroup 6 0x2f5428c811706c900be00580150d62009e0098bec80170034013800b0d62064a013c00b001a0b6c0948431002f06f4091400b802e011c35887530d5e014400b86b100162364094816901de440a005c017004e00bc358800b001e0742005c81106020c8c102871b0bde22e487982310a32002c4fa859701cd002e02080fb022e146c0058129031a42f40b4404181f6066c00781d1022e146c0054017804e18fc3198047005e1adc35886b90e360f440208987009e012c0cd88371072204442a93a121e6081430c801701ae05142704027808e1adc35886b9004e011c18086b10ea61abc094805102d203bc94b4051878a05ac3e6828c808f1ab4017c6b1008e070407f80470d621abc4b6826f00a2203c8c79701010a00bc2fc936d039a117c0f581e103cd01469d081fb01fe4cb2023c04706021c6c0298639046201444c3805521ce229c9d090f30402015ca51805f033603ec3da800b0f92146c084405f828a43ca02bc04700a60154873950880ab1c6c35b80470c7201444c383d1060220e446d841508263b740c882df21820a5c191880f0f2203ec45a405187a20142029c3d10602434c028c81b103a204441c93d2808f1ac402381c10b9e05aa023c6b107a20c0435b86b90e36010486989870462013c0cd804b106e204419293a1008e08243f487c7072601843da404b882a012c209404f93de528c025c18d021d01063ce881d11be20e43ad84150082104a013c30107a21c6c0138345252e064440e8839021e104a024c30111b2236c46f8811103a20f419296c7130d000606d8000807f0384000403d82ee0002016c0d100010016039812900020bbc092802d01a2076c0da817303b206cc4468167065e0a0c0bc817b00da1344266800500a212ac34d826104a20324000800d024a15a428b8e5f0f0e00f40778103184e2e8201ec00f0f0e03bc8fb92f1280601fc56b403b93ba154412c4039800203440ec402d85ce04a40da800102ae049400685f701a2076c0078059265a4aec17081eb046e07ec23181b301ce0cbc17f86af005a241c43c8871102e2244320832326ba17541518baa805b01ac12d821503a202a440982a3024d00a60a6876b02c500665b0819307a22eaa00ac125000100160fa80048027000435486ad0ea600340928ae9131a2d840c08449011a2ed2003c1132b421984944819100e1000e0008177013a029a000c00703ee03fc00a8003000e0004009826306c209d200ac0070002078c0018015001e455cbd5801903da0d7413a4013800e07bc00081e300064f4400a800d065a00e401680190cd60b2c10c80c6800700e401680150032001c0f7800103c6003401d83bf00062a5400982630cd60862009c03b000e00540f78001056246040f1800306da53d43b6800f12e1000e0038013002a003c00081e300760d6c0e4804f03ee0ffc129825707f207bcbd58129001a4af4143802900061a8a009c015001e00040f1800700760d6c0e4804f056207dc1ff825304ae0fe40f791812f5604a4006876d0ad24af43818287295200a4001c4c10006004c59d8a65164e05ac94a8ad28077001c00081f703de078c105836b09125a1c1b382ff0626095ca8982530032001c2e2815d00760f0c7af403b802a000400791572f56006409481e3001a0a1c04094a9009e1304014800300262994593940315a500e600385c3000e0894016828b000e085c27881f70452030c05993b3044a03d2016c007005a00540079157006e5eac0f781b303b200e406e8703295100e600a800f000e455c01b8272805b001c00a800f22ae00b401bc1ab05c60a42016c15d000d006600a8019005a00dc007847c806f04540034015801e001c0fb812903de00040f18015022200dc02f80af036a00cc8e7851501c6508c01d803d07f20d84a5e803f030e00e41298e3f04fa4af4895802914ca1aa4161403f800e04a4019851501c6487400081e30a96083406f817e807300040038129002a044401b80af0066473c28a80e3284600ec01e83f900be06d401c403d800e07dc00081e3041615542a5825306d6061c02b831706264af4103403b800e04a400090131b9e00dc057805f036a00540888039800e04a4019851501c648740bf8291016100de00a8111000e07bc00081e31e3a42cc2a68551006e01240e3820b005a11641df86cd04f609e4154800305d601a200ac00703de00040f18015016e3c742a68551006e01240e38e9f0416116474d86cd1caa039a00ac00703ee0034902803701fe005201bc00703ee04743288551042d00560069597000e04a40f7805f015e06cc0ec86771d520a1c08c8033002a47da019c5c309e2085a00ac007025219dc0748263000206d428a80e300520b0c00a820b06c20a6a00ac5550535001e09480070002092403997a504d2065400a83671daa4f3c18b91a51cf6026412081cb053207cc95480b508b20b9200ac001000e092400a8073006617fc10140338002078c1b388c706d10056000854f1c81004e00782a9054600cc5304007800e004c96c867716122382009c007002a000c152800726fa15442ac800f215202e406280b303ea004c01b80ff248e013c2664037a08e3e047818ea10b96239a009c001001e0034acb8a950272014c7578621036209b2003c00d000e00ec0098003010e02bc09c80d88027000401c803f007a) (ReplayFast.packedGroup 5 0x2421882a30baa223c846803100b6063a018c1db08621c74b4f875902561abc449832e804f0cf40888bab0e3a282c2cb859b041a04ac03381c51da202ea010c009004200545b08b630d562b0c0078431054600c400f40218496005456186ab16c1005e00780f11719000e00783b5012e054c0b18707063609dc03d82812b2a08bc11985df09ea51940029205092a000a009c6dd0db6009a000c0390026005c00680010385005e000800d00261aa44da4001801a004c00b80010252003c21882a3037a4cd4448889910e220f46fc8ac9219214fa000c00f002a004c004801703e2063c0948431054600840aa82d70cee265c017819d1612002c07c8fa5028e0004793402f8436022ca94810b09820a0200bc00d0252002400984311756064c00a80170235004e007803503a200cc0178015002603cc0c14035801e00cc01b81bd2b3600d4017801517aa2ed40668a51041a041a01bc035025200bc00a8be6806b04a401a802f0d561aa400a8be50b9e2b8a01ac02f004b003c00a8025106e01340324025801e06f400a8df9006a00948ad4035809a0222019c00f005e00240948033002a2f645fd80a117d100ce0178009002a057a018c00f037d00be094800f005e074418085af27fe118c13980e7006208e4a9c402f801e00bc01988ad025201aa019c00f001200bc8798811106e205444a8caf025201dc035402fa1e6205443b940b102220dc44a880f211a0c049ff800902520564019812f230e0f4497c802e80670aa499a402f833e3b745138ccf0086265a004c00f001200540eb802f053a00ccb4e81a900b200d401b85f9034500de0078009005e0a74019969d03de00540eb81a90366003499d80590e0a0c74080817f098a52a201ac129001a14b42978e85052600d2019c00f03fa02ac09482b9052a0bbc0fa913505ae00140da802f0012118c00a800d03de075c17182dd04e207942cb854b04ca05f4133832703f608f426682ff095600cc0e8806b0ba2224444c8811107a0c8c20a8b5b078e2da2019c90721da4b5a017c02f035600540f781d702ba058c138402f801200dc00781d722ae17e40864009825200540f781d70012487433b8033005e06cc16c803b006e043434b95388077003c094801503ae07bc004921d036609c42a581d90066145407191cf05d605fc01d92bb02fa00fc133402f802a07bc0eb815d053a082c138839b02cd00260f780030a9a154478e81e9005e002401d937c8013002413d402f841600540f781d7074206ac1384027837a105c99a400b802a00bc00586b101fe009a017c02f00160054358811b14fe1abc9b6932d257607ec231847504e6))) (q (q (ReplayFast.packedGroup 4 0x225441b80768033003c000811703a206f40048caf03f60a8c2ea8899107a12cc6fc8b2a802f003c0008003022e074409480ad037a00240098bd9060232bc40981fb265a0482009c00f0006000408b81d10026005c5ea83010092461c38e91030016139c00c8987068a050c09882c1022604a40ee80ad06660aac02d4019801e0004001811703a2207441c9101025202b200bc00f0026000c000811703a204a4007812d0159004e00780030002045c0e8800904b60f445ea82f1001e045c0e880250159000e0048013002a00640078021025210c40048013002a005c015800102220a8c2ea8891113220f40018029003e0b5c2864003878a00ac00e8017031e37e456b818b0005008609484310012004c00a8017000200ac08881b5037a04ac0c784310b36064c15180cb2afe0ad423181592a520a9a009c12900420cf40048431004e06d4002814b059e0b5c0098bab03262e8c38e800b217a571405e8b6d034232ea009c00f0546007c82d90590026063a013c43100420cf40048027005e06f47c4802d03660712017c4310326063c151871d01de47ea013c00f0862008419e80090cf2009c0de8193031e0a8c07c829f0e3a007c16a82a71b9600bc4cb40278862008400480010222009c15185d5111e423401880f9056a2e9c00991868063) (ReplayFast.packedGroup 3 0x4400d401380060024000800b8016173c7ce400b800a000c000800d05b6002c00a805d1bde143a005c5cf000500160018001008a06b2001c001000606bc00780050006003400082db0012002c1e180932b9a1aa455d84490bc209fc0118a750425002e00091f6800b000412591f680070024000800d05b62b04001801514fd000e0078ab7035a2a941e88003022247dc1e1889301262d940da8005030a178420a8abd02c6242c41a400387a243cc4078811211a206441b91871dba261c20984150016139c15b819b012100060068015001e000400181170012004c5ec8caf03a204a4056801704b600649d088151022)) (q (ReplayFast.packedGroup 1 0x3416d80050006005453f8def000d003e00a800f0002004c5598915154a002456080050006003416d8a7f07a24cb40fd95a10b2e4aec23189971382) (ReplayFast.packedGroup 0 0x3d00020024001800b0002003c0048ac10b92)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43296 : (runProg 6 (evenMask 217) (s43296,get4 s43296 0) p43296).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h4 h28 h30 h46 h54 h64 h68 h76 h78 h84 h100 h102 h107 h108 h117 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u110 := (R u126 (R u102 (R u78 Z2394 78) 102) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s43296 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3522,Z7667,(R u1 Z4 1)⟩,⟨Z881,Z4587,Z881,Z881⟩,⟨Z1598,Z5511,Z1598,Z1598⟩,⟨(R u121 Z2547 121),Z6950,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R Z268 u14 14),Z3739,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u117 Z1062 117),(R Z4812 u76 76),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1768,(R Z5688 u100 100),Z1768,Z1768⟩,⟨Z2677,Z7100,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z421 65),(R Z4010 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1239 57),Z5234,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2035,Z6082,Z2035,Z2035⟩,⟨(R u121 Z2957 121),(R Z7254 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4343,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1433,(R Z5358 u100 100),Z1433,Z1433⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6546 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R u126 Z3306 126),(R Z7451 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3589,Z7732,(R u65 Z24 65)⟩,⟨(R u84 Z905 84),Z4655,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1637,(R Z5569 u120 120),Z1637,Z1637⟩,⟨Z2596,Z6990,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z310 7),Z3787,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1114,(R Z4860 u76 76),Z1114,Z1114⟩,⟨Z1830,Z5774,Z1830,Z1830⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7135 u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u78 Z473 78),Z4199,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1296,Z5269,Z1296,Z1296⟩,⟨(R u57 Z2102 57),Z6202,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3045 121),Z7284,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z736 71),Z4399,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1485,Z5407,Z1485,Z1485⟩,⟨Z2415,Z6646,Z2415,Z2415⟩,⟨Z3351,Z7481,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3632,(R Z7757 u28 28),(R u1 Z40 1)⟩,⟨(R u84 Z945 84),Z4702,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1656,Z5615,Z1656,Z1656⟩,⟨Z2633,Z7038,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z330 71),Z3858,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1148 7),(R (R Z4902 u76 76) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u102 Z1951 102),Z5827,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2850,Z7170,Z2850,Z2850⟩⟩,⟨⟨(R Z540 u76 76),Z4251,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1355,Z5298,Z1355,Z1355⟩,⟨(R u108 Z2164 108),(R Z6362 u28 28),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u108 Z3107 108),Z7340,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z779 u14 14),Z4451,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u126 (R u78 Z1545 78) 126),(R Z5440 u120 120),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2441,(R Z6891 u28 28),Z2441,Z2441⟩,⟨Z3390,Z7534,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),Z3670,Z7800,(R u4 Z159 4)⟩,⟨(R u84 Z1014 84),(R Z4777 u76 76),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1706,(R Z5644 u120 120),Z1706,Z1706⟩,⟨Z2657,Z7071,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z363 71),(R Z3895 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1197,Z5214,Z1197,Z1197⟩,⟨(R u7 Z1993 7),Z5856,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u54 Z2890 54),Z7203,(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨(R u78 Z632 78),Z4294,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1384,(R Z5324 u120 120),Z1384,Z1384⟩,⟨(R u107 Z2232 107),Z6446,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3244,Z7406,Z3244,Z3244⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4503 u100 100) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1579,(R Z5485 u120 120),Z1579,Z1579⟩,⟨Z2490,Z6912,Z2490,Z2490⟩,⟨Z3470,(R Z7595 u28 28),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3547,(R Z7689 u28 28),(R u1 Z12 1)⟩,⟨(R Z887 u20 20),Z4630,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1603,(R Z5526 u100 100),Z1603,Z1603⟩,⟨Z2560,(R Z6961 u28 28),Z2560,Z2560⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z3754,(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨Z1076,(R Z4825 u76 76),Z1076,Z1076⟩,⟨(R (R Z1789 u3 3) u43 43),(R Z5696 u100 100),(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,⟨(R Z2689 u20 20),Z7107,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4023 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1254 57),Z5241,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2052 u38 38),Z6114,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7260,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z705,(R Z4358 u120 120),Z705,Z705⟩,⟨Z1447,Z5376,Z1447,Z1447⟩,⟨Z2336,(R Z6566 u28 28),Z2336,Z2336⟩,⟨Z3319,Z7459,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3596,(R Z7741 u28 28),(R u65 Z28 65)⟩,⟨Z909,Z4666,Z909,Z909⟩,⟨Z1641,(R Z5578 u120 120),Z1641,Z1641⟩,⟨Z2610,(R Z6996 u28 28),Z2610,Z2610⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z3818,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R Z1126 u118 118),(R Z4876 u76 76),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z1839 u44 44),(R Z5780 u120 120),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u62 (R u54 Z2783 54) 62),Z7147,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨(R u78 Z485 78),Z4215,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5275,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2119 121),Z6226,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3055 121),Z7295,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4412 u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1496 u125 125),(R Z5415 u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2427 u43 43),Z6670,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3357,Z7494,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3642,(R Z7768 u28 28),(R u1 Z44 1)⟩,⟨(R u84 Z952 84),(R Z4722 u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u1 Z1663 1),Z5627,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2640,(R Z7043 u28 28),Z2640,Z2640⟩⟩,⟨⟨Z334,Z3862,Z334,Z334⟩,⟨(R u71 Z1163 71),Z5198,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),(R Z5835 u120 120),(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,⟨(R u117 Z2864 117),Z7183,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u4 Z557 4),Z4259,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1368,(R Z5304 u120 120),Z1368,Z1368⟩,⟨(R Z2187 u110 110),Z6378,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3119,(R Z7355 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R Z784 u14 14),Z4467,(R Z784 u14 14),(R Z784 u14 14)⟩,⟨Z1555,(R Z5449 u100 100),Z1555,Z1555⟩,⟨Z2454,Z6895,Z2454,Z2454⟩,⟨Z3424,Z7549,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z165 u3 3) 4) u20 20),Z3691,Z7809,(R (R u4 (R Z165 u3 3) 4) u20 20)⟩,⟨(R u84 (R Z1020 u68 68) 84),(R Z4783 u76 76),(R u84 (R Z1020 u68 68) 84),(R u84 (R Z1020 u68 68) 84)⟩,⟨(R Z1734 u38 38),Z5652,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2661,Z7077,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z370 71),Z3955,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1205 u20 20),(R Z5219 u120 120),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1998,(R Z5866 u120 120),Z1998,Z1998⟩,⟨(R u57 Z2940 57),Z7212,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z651,(R Z4304 u120 120),Z651,Z651⟩,⟨Z1389,Z5330,Z1389,Z1389⟩,⟨(R u107 Z2241 107),Z6482,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3254,Z7418,Z3254,Z3254⟩⟩,⟨⟨(R u65 Z843 65),(R Z4510 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1583,Z5493,Z1583,Z1583⟩,⟨Z2500,(R Z6922 u28 28),Z2500,Z2500⟩,⟨Z3488,Z7607,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3564,(R Z7695 u28 28),(R u1 Z16 1)⟩,⟨(R u84 Z894 84),(R Z4639 u120 120),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1614,(R Z5531 u100 100),Z1614,Z1614⟩,⟨(R u54 Z2567 54),(R Z6972 u28 28),(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u102 Z292 102),Z3759,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1082,(R Z4832 u76 76),Z1082,Z1082⟩,⟨(R u107 Z1805 107),(R Z5701 u100 100),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u84 Z2701 84),Z7122,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z440,(R (R Z4038 u76 76) u120 120),Z440,Z440⟩,⟨(R u121 Z1271 121),Z5246,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u102 Z2058 102),Z6150,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7269,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4366,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5394 u120 120),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6602,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3323,Z7466,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3612,(R Z7746 u28 28),(R u65 Z32 65)⟩,⟨Z932,(R Z4684 u120 120),Z932,Z932⟩,⟨Z1646,Z5586,Z1646,Z1646⟩,⟨Z2619,Z7011,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z321 71),Z3824,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1132 7),(R Z4882 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1897 u53 53),Z5788,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2830,Z7155,Z2830,Z2830⟩⟩,⟨⟨Z499,Z4231,Z499,Z499⟩,⟨Z1326,Z5287,Z1326,Z1326⟩,⟨(R u121 Z2126 121),Z6306,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3059 121),Z7320,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4422 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u126 Z1530 126),Z5423,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u107 Z2432 107),Z6710,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3375,(R Z7512 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3649,Z7776,(R u65 Z69 65)⟩,⟨(R u84 Z998 84),Z4730,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u65 Z1689 65),Z5632,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2645,Z7050,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z338 7),Z3868,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1171 71),Z5203,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),Z5841,(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,⟨Z2869,Z7191,Z2869,Z2869⟩⟩,⟨⟨Z618,(R Z4268 u100 100),Z618,Z618⟩,⟨Z1373,(R Z5311 u120 120),Z1373,Z1373⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6398,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126),Z7365,(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126)⟩⟩,⟨⟨(R u78 Z798 78),(R Z4486 u100 100),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1560,Z5467,Z1560,Z1560⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6900,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3430,(R Z7578 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3708,Z7820,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1044,(R (R Z4796 u76 76) u120 120),Z1044,Z1044⟩,⟨(R u102 Z1744 102),(R Z5670 u100 100),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2665,Z7083,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z392 1),(R Z3983 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1210,(R Z5223 u100 100),Z1210,Z1210⟩,⟨(R u71 Z2013 71),Z6030,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2947 57),Z7224,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4314,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1393,(R Z5340 u100 100),Z1393,Z1393⟩,⟨(R u108 Z2280 108),Z6506,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R Z3259 u125 125),Z7436,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u65 Z851 65),Z4567,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1588,Z5498,Z1588,Z1588⟩,⟨(R u57 Z2515 57),Z6929,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3500,Z7616,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3572,Z7712,(R u65 Z20 65)⟩,⟨(R u84 Z901 84),Z4647,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5560,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u54 Z2579 54),Z6981,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u7 Z305 7),Z3764,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1103,(R (R Z4843 u76 76) u100 100),Z1103,Z1103⟩,⟨(R u4 Z1822 4),(R Z5765 u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2758 117),(R Z7130 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z460,(R Z4046 u76 76),Z460,Z460⟩,⟨(R u121 Z1279 121),(R Z5253 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2089 57),Z6178,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3022 57),Z7275,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z722 7),Z4382,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1475,(R Z5400 u120 120),Z1475,Z1475⟩,⟨Z2403,Z6626,Z2403,Z2403⟩,⟨Z3333,Z7472,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3616,(R Z7751 u28 28),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z941 u3 3) u20 20),Z4691,(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨Z1652,(R Z5596 u100 100),Z1652,Z1652⟩,⟨Z2626,Z7024,Z2626,Z2626⟩⟩,⟨⟨(R u71 Z326 71),Z3835,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1141 7),(R Z4892 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z5822,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨Z2843,Z7161,Z2843,Z2843⟩⟩,⟨⟨(R (R Z518 u3 3) u43 43),(R Z4244 u120 120),(R (R Z518 u3 3) u43 43),(R (R Z518 u3 3) u43 43)⟩,⟨Z1339,Z5292,Z1339,Z1339⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6338,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7333 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z768,Z4439,Z768,Z768⟩,⟨(R u126 Z1539 126),Z5430,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2437,Z6887,Z2437,Z2437⟩,⟨Z3384,(R Z7524 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3661,Z7789,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1005 84),(R Z4771 u76 76),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u65 Z1698 65),Z5638,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2651,Z7063,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z342 7),Z3882,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1182,Z5208,Z1182,Z1182⟩,⟨(R u7 Z1986 7),(R Z5850 u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u54 Z2882 54),Z7195,(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨(R u78 Z626 78),Z4283,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1377,(R Z5315 u100 100),Z1377,Z1377⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6422,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7377,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z809 u76 76),(R Z4494 u100 100),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1571,Z5472,Z1571,Z1571⟩,⟨(R u108 Z2486 108),Z6906,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3445,(R Z7590 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3715,Z7830,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u117 Z1053 117),(R Z4805 u76 76),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u102 Z1757 102),(R (R Z5684 u100 100) u120 120),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2669,Z7092,Z2669,Z2669⟩⟩,⟨⟨(R u1 Z401 1),(R Z3995 u76 76),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1222,Z5229,Z1222,Z1222⟩,⟨(R u71 Z2021 71),Z6058,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2952 121),Z7243,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u78 Z690 78),Z4330,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u84 Z1425 84),(R Z5349 u120 120),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2308,Z6530,Z2308,Z2308⟩,⟨(R u126 Z3293 126),(R Z7446 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z859,(R Z4578 u120 120),Z859,Z859⟩,⟨Z1592,(R Z5506 u120 120),Z1592,Z1592⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6939,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3506,(R Z7645 u28 28),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3524,Z7668,(R u1 Z5 1)⟩,⟨Z882,Z4623,Z882,Z882⟩,⟨Z1600,Z5515,Z1600,Z1600⟩,⟨(R u121 Z2548 121),Z6953,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z3741,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u117 Z1064 117),(R Z4813 u76 76),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1771,(R (R Z5690 u100 100) u120 120),Z1771,Z1771⟩,⟨Z2678,Z7102,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z422 65),(R Z4018 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1242 57),(R Z5235 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2038,Z6090,Z2038,Z2038⟩,⟨(R u121 Z2961 121),(R Z7255 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4347,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u84 Z1435 84),(R (R Z5360 u100 100) u120 120),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6550 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R Z3315 u120 120),(R Z7452 u28 28),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3591,(R Z7734 u28 28),(R u65 Z25 65)⟩,⟨(R u84 Z906 84),(R Z4662 u120 120),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1638,(R Z5574 u120 120),Z1638,Z1638⟩,⟨Z2602,(R Z6993 u28 28),Z2602,Z2602⟩⟩,⟨⟨(R u7 Z314 7),Z3789,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1119,(R Z4862 u76 76),Z1119,Z1119⟩,⟨(R u4 Z1831 4),(R Z5776 u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7138,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z476,Z4203,Z476,Z476⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5270,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6206,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z3046 121),Z7285,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z739 71),Z4403,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1487,(R Z5409 u120 120),Z1487,Z1487⟩,⟨Z2417,Z6650,Z2417,Z2417⟩,⟨Z3352,Z7486,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3633,(R Z7760 u28 28),(R u1 Z41 1)⟩,⟨(R u84 Z947 84),Z4703,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1657,Z5616,Z1657,Z1657⟩,⟨Z2634,Z7039,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z331 71),Z3859,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1149 7),Z5193,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u102 Z1954 102),(R Z5829 u120 120),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R Z2851 u53 53),Z7172,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z547,Z4254,Z547,Z547⟩,⟨Z1358,(R Z5300 u120 120),Z1358,Z1358⟩,⟨(R u108 Z2166 108),Z6366,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u108 Z3114 108),Z7346,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R Z780 u14 14),(R Z4459 u120 120),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5441,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u107 Z2444 107),Z6892,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3413,Z7541,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z162 u3 3) 4) u20 20),Z3686,Z7801,(R (R u4 (R Z162 u3 3) 4) u20 20)⟩,⟨(R u84 (R Z1017 u68 68) 84),(R Z4778 u76 76),(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨Z1712,Z5645,Z1712,Z1712⟩,⟨Z2658,(R Z7072 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z364 71),Z3915,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1202,Z5215,Z1202,Z1202⟩,⟨(R u7 Z1995 7),(R Z5860 u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u54 Z2891 54),Z7204,(R u54 Z2891 54),(R u54 Z2891 54)⟩⟩,⟨⟨(R u78 Z635 78),Z4295,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1385,Z5326,Z1385,Z1385⟩,⟨(R u107 Z2233 107),(R Z6454 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3245,(R Z7413 u28 28),Z3245,Z3245⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4504 u100 100) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1580,Z5487,Z1580,Z1580⟩,⟨(R u108 Z2497 108),Z6918,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3471,(R Z7596 u28 28),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3548,(R Z7690 u28 28),(R u1 Z13 1)⟩,⟨(R Z888 u20 20),Z4631,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1604,(R Z5527 u100 100),Z1604,Z1604⟩,⟨(R u54 Z2561 54),Z6962,(R u54 Z2561 54),(R u54 Z2561 54)⟩⟩,⟨⟨(R u102 Z289 102),Z3756,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1077,(R Z4828 u76 76),Z1077,Z1077⟩,⟨(R (R Z1790 u3 3) u43 43),(R Z5697 u100 100),(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,⟨(R Z2691 u20 20),(R Z7108 u28 28),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4026 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1265 121),Z5242,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2053 u38 38),Z6126,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7262,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4359 u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1461,(R Z5379 u120 120),Z1461,Z1461⟩,⟨Z2339,Z6570,Z2339,Z2339⟩,⟨Z3320,Z7461,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3606,(R Z7742 u28 28),(R u65 Z29 65)⟩,⟨Z910,Z4675,Z910,Z910⟩,⟨Z1642,Z5579,Z1642,Z1642⟩,⟨(R Z2611 u118 118),(R Z6999 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u71 Z318 71),Z3821,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1127 u118 118),(R Z4877 u76 76),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1871,Z5781,Z1871,Z1871⟩,⟨(R u62 (R u54 Z2787 54) 62),Z7149,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨Z486,Z4223,Z486,Z486⟩,⟨Z1316,Z5276,Z1316,Z1316⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6254 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7297 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u71 Z746 71),Z4414,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1497 u125 125),(R Z5416 u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u107 Z2428 107),Z6682,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3359,(R Z7502 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3644,Z7769,(R u65 Z66 65)⟩,⟨Z958,(R Z4723 u120 120),Z958,Z958⟩,⟨(R u1 Z1666 1),(R Z5629 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2642,Z7045,Z2642,Z2642⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),Z3863,(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u71 Z1165 71),Z5200,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R u102 Z1973 102) u118 118),(R Z5836 u120 120),(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u117 Z2865 117),Z7185,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4263,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1369,Z5305,Z1369,Z1369⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6382,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u126 Z3200 126),(R Z7356 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u78 Z787 78),(R Z4474 u100 100),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1557,(R (R Z5451 u100 100) u120 120),Z1557,Z1557⟩,⟨Z2463,Z6896,Z2463,Z2463⟩,⟨Z3425,Z7550,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z166 u3 3) 4) u20 20),Z3694,Z7810,(R (R u4 (R Z166 u3 3) 4) u20 20)⟩,⟨(R u84 (R Z1021 u68 68) 84),(R Z4789 u76 76),(R u84 (R Z1021 u68 68) 84),(R u84 (R Z1021 u68 68) 84)⟩,⟨(R Z1735 u38 38),(R Z5666 u100 100),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2662,Z7079,Z2662,Z2662⟩⟩,⟨⟨(R Z386 u68 68),Z3967,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R Z1207 u20 20),Z5220,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2007 71),(R Z5867 u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2941 57),(R Z7217 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4306,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1390,Z5334,Z1390,Z1390⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6486,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3255,Z7421,Z3255,Z3255⟩⟩,⟨⟨(R u65 Z845 65),Z4558,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1584,Z5494,Z1584,Z1584⟩,⟨(R Z2504 u110 110),Z6923,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3489,Z7612,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3566,Z7698,(R u1 Z17 1)⟩,⟨Z895,(R Z4640 u120 120),Z895,Z895⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5545,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u54 Z2572 54),Z6976,(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z3760,(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨(R u54 Z1083 54),(R (R Z4835 u76 76) u120 120),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u107 Z1808 107),(R (R Z5705 u100 100) u120 120),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u84 Z2707 84),Z7123,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z450,(R (R Z4039 u76 76) u120 120),Z450,Z450⟩,⟨(R u121 Z1274 121),(R Z5248 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u102 Z2071 102),Z6158,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z3018,Z7270,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z716 7),Z4367,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5396,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6610,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3325,Z7468,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3613,(R Z7747 u28 28),(R u65 Z33 65)⟩,⟨Z935,Z4686,Z935,Z935⟩,⟨Z1649,(R Z5592 u100 100),Z1649,Z1649⟩,⟨Z2620,Z7016,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z322 71),Z3825,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1135 7),(R (R Z4886 u76 76) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u102 Z1899 102),Z5817,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2831,Z7156,Z2831,Z2831⟩⟩,⟨⟨(R Z514 u3 3),Z4232,(R Z514 u3 3),(R Z514 u3 3)⟩,⟨Z1328,(R Z5289 u120 120),Z1328,Z1328⟩,⟨(R u121 Z2128 121),(R Z6310 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7322 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z754,(R Z4423 u100 100),Z754,Z754⟩,⟨(R u126 Z1533 126),Z5425,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u107 Z2433 107),Z6884,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3376,Z7513,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3651,Z7777,(R u65 Z70 65)⟩,⟨(R u84 Z1000 84),(R Z4768 u76 76),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u65 Z1692 65),Z5633,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2646,Z7051,Z2646,Z2646⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),Z3875,(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u71 Z1172 71),(R Z5205 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1977,Z5842,Z1977,Z1977⟩,⟨(R Z2876 u120 120),(R Z7192 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R Z620 u14 14),Z4274,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1374,Z5312,Z1374,Z1374⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6406,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3211,Z7370,Z3211,Z3211⟩⟩,⟨⟨(R u78 Z799 78),(R Z4490 u100 100),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1566,Z5468,Z1566,Z1566⟩,⟨(R (R Z2479 u44 44) u64 64),Z6902,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3433,Z7581,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3710,Z7821,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1046 u53 53),(R Z4799 u76 76),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1746,(R Z5671 u100 100),Z1746,Z1746⟩,⟨Z2666,Z7084,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z395 1),(R Z3986 u76 76),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u84 Z1213 84),Z5225,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2016 71),Z6034,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7227,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u78 Z684 78),Z4315,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1421,Z5344,Z1421,Z1421⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6514,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R Z3260 u125 125),Z7437,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u65 Z853 65),Z4568,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1589,(R Z5500 u120 120),Z1589,Z1589⟩,⟨(R u57 Z2521 57),Z6931,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3501,Z7625,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3574,Z7713,(R u65 Z21 65)⟩,⟨(R u84 Z902 84),Z4648,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1633,(R Z5563 u120 120),Z1633,Z1633⟩,⟨(R Z2584 u58 58),(R Z6982 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 Z306 7),Z3776,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1105,(R (R Z4844 u76 76) u100 100),Z1105,Z1105⟩,⟨Z1824,Z5767,Z1824,Z1824⟩,⟨(R u117 Z2761 117),(R Z7131 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R Z461 u14 14),Z4191,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u121 Z1280 121),(R (R Z5255 u100 100) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2091 57),Z6182,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3029 57),Z7276,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z723 7),Z4383,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1476,Z5403,Z1476,Z1476⟩,⟨Z2404,Z6630,Z2404,Z2404⟩,⟨Z3337,Z7474,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3618,(R Z7752 u28 28),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z942 u3 3) u20 20),(R Z4698 u120 120),(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨Z1653,(R Z5597 u100 100),Z1653,Z1653⟩,⟨Z2629,Z7025,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z327 71),Z3837,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1143 7),(R Z4893 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z5823,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R Z2847 u53 53),Z7164,(R Z2847 u53 53),(R Z2847 u53 53)⟩⟩,⟨⟨(R (R Z519 u3 3) u43 43),Z4246,(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨Z1340,(R Z5295 u120 120),Z1340,Z1340⟩,⟨(R (R Z2160 u44 44) u58 58),Z6342,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7334,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z775,Z4443,Z775,Z775⟩,⟨(R u126 Z1541 126),(R Z5431 u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u107 Z2438 107),Z6888,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3385,(R Z7526 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3663,Z7790,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1007 84),(R (R Z4772 u76 76) u100 100),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u65 Z1700 65),(R Z5640 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2652,Z7065,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z343 7),Z3883,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1184,Z5209,Z1184,Z1184⟩,⟨(R u7 Z1987 7),(R Z5851 u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2884,Z7197,Z2884,Z2884⟩⟩,⟨⟨(R u78 Z628 78),Z4284,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1378,Z5317,Z1378,Z1378⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6430,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7386,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z811,(R Z4495 u100 100),Z811,Z811⟩,⟨Z1572,Z5481,Z1572,Z1572⟩,⟨(R u108 Z2487 108),(R Z6907 u28 28),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3446,(R Z7591 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3733,Z7834,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1054,(R Z4806 u76 76),Z1054,Z1054⟩,⟨Z1758,(R Z5685 u100 100),Z1758,Z1758⟩,⟨Z2671,Z7096,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z402 1),(R Z3998 u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1225 84),Z5230,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2022 71),(R Z6062 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2953 121),(R Z7249 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u78 Z692 78),Z4331,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1427,Z5351,Z1427,Z1427⟩,⟨Z2310,(R Z6534 u28 28),Z2310,Z2310⟩,⟨(R u126 Z3294 126),(R Z7447 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z864,(R Z4579 u120 120),Z864,Z864⟩,⟨Z1594,(R Z5507 u120 120),Z1594,Z1594⟩,⟨(R u121 Z2541 121),Z6941,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3517,(R Z7646 u28 28),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3545,Z7671,(R u1 Z6 1)⟩,⟨Z884,Z4627,Z884,Z884⟩,⟨Z1601,(R Z5518 u120 120),Z1601,Z1601⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6957,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z270 u38 38),Z3750,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u117 Z1067 117),(R Z4820 u76 76),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z1787 u3 3) u43 43),(R Z5693 u100 100),(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,⟨Z2680,Z7104,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z424 65),(R Z4019 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1248 57),Z5237,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2047,Z6094,Z2047,Z2047⟩,⟨(R u121 Z2962 121),(R Z7256 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4350,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u84 Z1438 84),(R Z5361 u100 100),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2321 u61 61),(R Z6558 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3317,Z7454,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3593,(R Z7735 u28 28),(R u65 Z26 65)⟩,⟨Z907,(R Z4663 u120 120),Z907,Z907⟩,⟨Z1639,Z5575,Z1639,Z1639⟩,⟨(R Z2607 u118 118),(R Z6994 u28 28),(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u7 Z315 7),Z3795,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1124 u118 118),(R (R Z4865 u76 76) u120 120),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u4 Z1834 4),Z5777,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7140,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u78 Z483 78),(R Z4206 u100 100),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5271,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2115 121),Z6214,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7290,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4410 u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1490,Z5410,Z1490,Z1490⟩,⟨(R Z2423 u43 43),Z6654,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3353,Z7488,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3635,(R Z7761 u28 28),(R u1 Z42 1)⟩,⟨(R u84 Z948 84),Z4704,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1658,Z5625,Z1658,Z1658⟩,⟨Z2635,Z7040,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z332 71),Z3860,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1158 71),Z5195,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u102 Z1957 102),Z5830,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u117 Z2862 117),Z7176,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4255,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1363 u28 28),Z5301,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2171,Z6370,Z2171,Z2171⟩,⟨(R u108 Z3116 108),Z7347,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z782 u14 14),(R Z4460 u120 120),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1553,Z5442,Z1553,Z1553⟩,⟨(R u107 Z2446 107),Z6893,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3415,Z7546,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z3689,Z7803,(R u4 (R Z163 u3 3) 4)⟩,⟨(R u84 Z1018 84),(R (R Z4781 u76 76) u120 120),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1714,(R Z5650 u120 120),Z1714,Z1714⟩,⟨Z2659,Z7074,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z368 71),Z3935,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1203 u20 20),Z5216,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1996 7),(R Z5861 u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u54 Z2894 54),Z7208,(R u54 Z2894 54),(R u54 Z2894 54)⟩⟩,⟨⟨Z641,(R Z4302 u120 120),Z641,Z641⟩,⟨Z1386,Z5327,Z1386,Z1386⟩,⟨(R u107 Z2234 107),Z6462,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3246,Z7415,Z3246,Z3246⟩⟩,⟨⟨(R u1 Z827 1),(R Z4506 u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1581,Z5488,Z1581,Z1581⟩,⟨(R u108 Z2498 108),Z6919,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3472,Z7598,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3550,(R Z7691 u28 28),(R u1 Z14 1)⟩,⟨(R u84 Z891 84),Z4632,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1605,(R (R Z5529 u100 100) u120 120),Z1605,Z1605⟩,⟨Z2564,Z6964,Z2564,Z2564⟩⟩,⟨⟨(R u78 Z290 78),Z3757,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1079,(R Z4830 u76 76),Z1079,Z1079⟩,⟨(R (R Z1791 u3 3) u43 43),(R (R Z5699 u100 100) u120 120),(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,⟨Z2694,Z7112,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z431 65),(R Z4030 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1268 121),(R Z5244 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2054 u38 38),Z6138,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7265,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4360 u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5381,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6574,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3321,Z7463,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3609,(R Z7743 u28 28),(R u65 Z30 65)⟩,⟨Z915,Z4676,Z915,Z915⟩,⟨Z1643,(R Z5584 u120 120),Z1643,Z1643⟩,⟨(R Z2612 u118 118),(R Z7000 u28 28),(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R u71 Z319 71),Z3822,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1128 u118 118),(R Z4878 u76 76),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z5786 u120 120),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7152,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R Z490 u76 76),Z4224,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1317,Z5285,Z1317,Z1317⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6294,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z3057 121),Z7301,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z748 71),Z4418,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1498 u125 125),(R Z5419 u100 100),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2429,Z6686,Z2429,Z2429⟩,⟨Z3372,Z7506,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3645,Z7771,(R u65 Z67 65)⟩,⟨Z969,(R Z4724 u120 120),Z969,Z969⟩,⟨(R u1 Z1672 1),Z5630,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2643,Z7046,Z2643,Z2643⟩⟩,⟨⟨(R u7 Z336 7),Z3864,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1167 71),Z5201,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),Z5837,(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,⟨(R u117 Z2866 117),Z7188,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z599,Z4264,Z599,Z599⟩,⟨Z1370,Z5306,Z1370,Z1370⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6390,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u126 Z3203 126),(R Z7357 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u78 Z788 78),(R Z4482 u100 100),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1558,(R Z5452 u100 100),Z1558,Z1558⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6898,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3427,Z7558,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z194,Z3696,Z7815,Z194⟩,⟨(R u84 (R Z1022 u68 68) 84),(R Z4793 u76 76),(R u84 (R Z1022 u68 68) 84),(R u84 (R Z1022 u68 68) 84)⟩,⟨(R Z1738 u38 38),(R Z5667 u100 100),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2663,Z7080,Z2663,Z2663⟩⟩,⟨⟨Z387,Z3971,Z387,Z387⟩,⟨(R Z1208 u20 20),Z5221,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u71 Z2010 71),Z5868,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2945 57),Z7220,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4310,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1391,(R Z5337 u120 120),Z1391,Z1391⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z6494 u28 28),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3257,(R Z7424 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u65 Z847 65),Z4559,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1585,(R Z5496 u120 120),Z1585,Z1585⟩,⟨Z2507,Z6925,Z2507,Z2507⟩,⟨Z3491,Z7613,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3569,Z7707,(R (R u1 Z18 1) u3 3)⟩,⟨Z897,Z4642,Z897,Z897⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5548 u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u54 Z2573 54),Z6977,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u7 Z302 7),Z3762,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1088,(R Z4837 u76 76),Z1088,Z1088⟩,⟨(R Z1814 u100 100),(R (R Z5706 u100 100) u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2713 u100 100) u120 120),Z7126,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨Z455,(R (R Z4040 u76 76) u120 120),Z455,Z455⟩,⟨(R u121 Z1276 121),(R Z5250 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2081 u100 100) u120 120),Z6162,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u57 Z3019 57),Z7272,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z719 7),Z4371,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1473 u61 61),Z5397,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2347 u125 125),Z6618,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3326,Z7469,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3614,(R Z7748 u28 28),(R u65 Z34 65)⟩,⟨(R (R Z938 u3 3) u20 20),Z4687,(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨Z1650,(R Z5593 u100 100),Z1650,Z1650⟩,⟨Z2623,Z7017,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z324 71),Z3830,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1137 7),(R Z4889 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u117 (R u102 Z1900 102) 117),Z5818,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨Z2834,Z7158,Z2834,Z2834⟩⟩,⟨⟨(R (R Z515 u3 3) u43 43),Z4235,(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,⟨Z1336,Z5290,Z1336,Z1336⟩,⟨Z2136,Z6322,Z2136,Z2136⟩,⟨Z3071,Z7326,Z3071,Z3071⟩⟩,⟨⟨Z758,Z4430,Z758,Z758⟩,⟨(R u126 Z1535 126),(R Z5428 u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u107 Z2434 107),Z6885,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3378,Z7520,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3654,Z7780,(R u65 Z71 65)⟩,⟨(R u84 Z1001 84),(R Z4769 u76 76),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u65 Z1694 65),(R Z5635 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2647,(R Z7058 u28 28),Z2647,Z2647⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),Z3880,(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u71 Z1174 71),Z5206,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1981 7),(R Z5844 u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u54 Z2879 54),Z7193,(R u54 Z2879 54),(R u54 Z2879 54)⟩⟩,⟨⟨(R Z621 u14 14),Z4275,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1375,Z5313,Z1375,Z1375⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z6410 u28 28),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3231,Z7372,Z3231,Z3231⟩⟩,⟨⟨(R u78 Z800 78),(R Z4491 u100 100),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1568,(R Z5470 u120 120),Z1568,Z1568⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6903,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3441,(R Z7588 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3712,Z7824,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1049 u53 53),(R Z4800 u76 76),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u102 Z1755 102),(R Z5681 u100 100),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2667,Z7088,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z396 1),(R Z3990 u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u84 Z1219 84),Z5227,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2018 71),Z6046,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2949 121),Z7231,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u78 Z686 78),Z4319,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u84 Z1422 84),Z5346,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2295,Z6522,Z2295,Z2295⟩,⟨(R Z3263 u125 125),Z7439,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u65 Z854 65),Z4570,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1590,Z5501,Z1590,Z1590⟩,⟨(R u57 Z2522 57),Z6934,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3503,(R Z7633 u28 28),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,Z7715,(R u65 Z22 65)⟩,⟨(R u84 Z903 84),Z4650,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1634,Z5565,Z1634,Z1634⟩,⟨Z2589,Z6983,Z2589,Z2589⟩⟩,⟨⟨(R u7 Z308 7),Z3780,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1107,(R (R (R Z4846 u76 76) u100 100) u120 120),Z1107,Z1107⟩,⟨(R u4 Z1825 4),Z5768,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2764 117),(R Z7132 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R Z462 u14 14),Z4192,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1282,(R Z5256 u100 100),Z1282,Z1282⟩,⟨(R u57 Z2093 57),Z6190,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3031 57),Z7278,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z725 7),Z4391,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1478,(R Z5405 u120 120),Z1478,Z1478⟩,⟨Z2409,Z6634,Z2409,Z2409⟩,⟨Z3339,Z7477,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3619,(R Z7753 u28 28),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z943 u3 3),(R Z4699 u120 120),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1654,Z5611,Z1654,Z1654⟩,⟨Z2630,Z7026,Z2630,Z2630⟩⟩,⟨⟨(R u71 Z328 71),Z3840,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1145 7),(R (R Z4895 u76 76) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u117 Z1911 117),(R Z5825 u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2848 u53 53),Z7165,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u107 Z535 107),Z4247,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1341,Z5296,Z1341,Z1341⟩,⟨(R (R Z2161 u46 46) u58 58),Z6350,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7337,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z777,Z4447,Z777,Z777⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5433,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u107 Z2439 107),Z6889,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3386,(R Z7529 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3665,Z7797,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1009 84),(R Z4774 u76 76),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u65 Z1701 65),Z5641,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2655,Z7068,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z344 7),Z3885,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1191,(R Z5210 u100 100),Z1191,Z1191⟩,⟨(R u7 Z1990 7),(R Z5854 u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2885,Z7199,Z2885,Z2885⟩⟩,⟨⟨(R u78 Z629 78),Z4291,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1379,Z5321,Z1379,Z1379⟩,⟨(R u107 Z2226 107),Z6438,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7390,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4496 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1574,Z5482,Z1574,Z1574⟩,⟨Z2488,Z6910,Z2488,Z2488⟩,⟨Z3449,(R Z7592 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3735,Z7835,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u117 Z1056 117),(R Z4807 u76 76),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1762 u100 100),(R Z5686 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2672,(R Z7097 u28 28),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z415 65),(R Z3999 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1232 u120 120),(R Z5232 u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u71 Z2023 71),Z6070,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2955 121),(R Z7250 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u78 Z695 78),Z4339,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u84 Z1429 84),(R Z5355 u100 100),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6538 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u126 Z3302 126),(R Z7448 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z869,Z4582,Z869,Z869⟩,⟨Z1595,Z5508,Z1595,Z1595⟩,⟨(R u121 Z2542 121),Z6947,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3519,(R Z7647 u28 28),Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3546,Z7687,(R u1 Z7 1)⟩,⟨(R Z885 u20 20),Z4628,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1602,Z5519,Z1602,Z1602⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6958,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u78 Z287 78),Z3752,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1070,(R (R Z4823 u76 76) u120 120),Z1070,Z1070⟩,⟨(R Z1788 u3 3),(R (R Z5695 u100 100) u120 120),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2683,Z7105,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z427 65),(R Z4022 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1253 57),Z5239,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2048,Z6098,Z2048,Z2048⟩,⟨(R u121 Z2963 121),Z7258,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4351,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R Z1443 u76 76),(R Z5362 u100 100),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2334,(R Z6562 u28 28),Z2334,Z2334⟩,⟨Z3318,Z7456,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3595,(R Z7739 u28 28),(R u65 Z27 65)⟩,⟨Z908,(R Z4664 u120 120),Z908,Z908⟩,⟨Z1640,Z5576,Z1640,Z1640⟩,⟨(R Z2608 u118 118),(R Z6995 u28 28),(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R u7 Z316 7),Z3799,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1125 u118 118),(R Z4867 u76 76),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u4 Z1837 4),Z5778,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7145,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u78 Z484 78),(R Z4208 u100 100),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5274 u120 120),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 Z2117 121),Z6222,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3048 121),Z7292,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4411 u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1495 u125 125),Z5411,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2426 u43 43),Z6666,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3355,(R Z7491 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3639,(R Z7766 u28 28),(R u1 Z43 1)⟩,⟨(R u84 Z950 84),Z4707,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1659,Z5626,Z1659,Z1659⟩,⟨Z2637,Z7042,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z333 71),Z3861,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1161 71),(R Z5196 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u102 Z1963 102),Z5831,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u117 Z2863 117),Z7181,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4258,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1364 u28 28),Z5302,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2177 108),Z6374,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u108 Z3117 108),(R Z7354 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z783,Z4462,Z783,Z783⟩,⟨Z1554,(R Z5448 u100 100),Z1554,Z1554⟩,⟨Z2451,Z6894,Z2451,Z2451⟩,⟨Z3422,Z7547,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z164 u3 3) 4) u20 20),Z3690,Z7806,(R (R u4 (R Z164 u3 3) 4) u20 20)⟩,⟨(R u84 (R Z1019 u68 68) 84),(R Z4782 u76 76),(R u84 (R Z1019 u68 68) 84),(R u84 (R Z1019 u68 68) 84)⟩,⟨Z1726,(R Z5651 u120 120),Z1726,Z1726⟩,⟨Z2660,Z7075,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z369 71),Z3943,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1204 u20 20),Z5217,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u7 Z1997 7),Z5862,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2897,Z7210,Z2897,Z2897⟩⟩,⟨⟨Z644,(R Z4303 u120 120),Z644,Z644⟩,⟨Z1388,(R Z5328 u100 100),Z1388,Z1388⟩,⟨(R u107 Z2235 107),Z6466,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3247,Z7416,Z3247,Z3247⟩⟩,⟨⟨(R u65 Z840 65),(R Z4508 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1582,(R Z5491 u120 120),Z1582,Z1582⟩,⟨(R u108 Z2499 108),Z6920,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3475,Z7605,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3563,(R Z7692 u28 28),(R u1 Z15 1)⟩,⟨(R u84 Z892 84),(R Z4638 u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1606,(R Z5530 u100 100),Z1606,Z1606⟩,⟨(R u54 Z2566 54),Z6965,(R u54 Z2566 54),(R u54 Z2566 54)⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z3758,(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R u54 Z1080 54),(R Z4831 u76 76),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u107 Z1802 107),(R Z5700 u100 100),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u84 Z2696 84),Z7121,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z436,(R Z4031 u76 76),Z436,Z436⟩,⟨(R u121 Z1270 121),Z5245,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2055,Z6142,Z2055,Z2055⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7267,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4362,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5391,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6594,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3322,Z7465,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3611,(R Z7745 u28 28),(R u65 Z31 65)⟩,⟨Z917,(R Z4683 u120 120),Z917,Z917⟩,⟨Z1644,(R Z5585 u120 120),Z1644,Z1644⟩,⟨Z2613,Z7003,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z320 71),Z3823,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1129,(R (R Z4880 u76 76) u120 120),Z1129,Z1129⟩,⟨(R (R Z1895 u38 38) u53 53),(R Z5787 u120 120),(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨Z2825,Z7153,Z2825,Z2825⟩⟩,⟨⟨Z496,Z4227,Z496,Z496⟩,⟨Z1325,Z5286,Z1325,Z1325⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6298,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7314,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z749 71),Z4419,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1499 u125 125),Z5421,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2430,Z6702,Z2430,Z2430⟩,⟨Z3373,Z7510,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3647,Z7774,(R u65 Z68 65)⟩,⟨(R u84 Z997 84),(R Z4727 u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u1 Z1674 1),Z5631,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2644,Z7048,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z337 7),Z3866,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1169 71),Z5202,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R Z5840 u120 120),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨Z2868,Z7189,Z2868,Z2868⟩⟩,⟨⟨Z615,(R Z4266 u100 100),Z615,Z615⟩,⟨Z1372,(R Z5310 u120 120),Z1372,Z1372⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6394,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u126 Z3206 126),Z7364,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z794,(R Z4483 u100 100),Z794,Z794⟩,⟨Z1559,(R Z5453 u100 100),Z1559,Z1559⟩,⟨(R (R Z2476 u44 44) u46 46),Z6899,(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,⟨Z3428,(R Z7568 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3707,Z7818,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,(R Z4794 u76 76),Z1023,Z1023⟩,⟨(R u102 Z1743 102),(R (R Z5669 u100 100) u120 120),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2664,Z7082,Z2664,Z2664⟩⟩,⟨⟨(R u1 Z389 1),(R Z3982 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1209 84),Z5222,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2012 71),(R Z5872 u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2946 57),Z7222,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u78 Z681 78),Z4311,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1392,Z5339,Z1392,Z1392⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6502,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R Z3258 u125 125),Z7427,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u65 Z849 65),Z4562,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1586,Z5497,Z1586,Z1586⟩,⟨(R u57 Z2509 57),Z6926,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3498,Z7615,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3570,Z7709,(R u65 Z19 65)⟩,⟨Z899,Z4646,Z899,Z899⟩,⟨(R (R Z1631 u28 28) u64 64),Z5550,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2576,Z6980,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z304 7),Z3763,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u54 Z1089 54),(R (R Z4842 u76 76) u100 100),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1819,(R Z5707 u100 100),Z1819,Z1819⟩,⟨(R u117 Z2757 117),(R Z7129 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z456,(R Z4042 u76 76),Z456,Z456⟩,⟨(R u121 Z1277 121),(R Z5252 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2083,Z6174,Z2083,Z2083⟩,⟨(R u57 Z3020 57),Z7273,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4374 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1474,Z5398,Z1474,Z1474⟩,⟨Z2401,Z6622,Z2401,Z2401⟩,⟨Z3328,Z7471,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z35,Z3615,(R Z7749 u28 28),Z35⟩,⟨(R (R Z940 u3 3) u20 20),Z4688,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨Z1651,(R (R Z5595 u100 100) u120 120),Z1651,Z1651⟩,⟨Z2625,Z7020,Z2625,Z2625⟩⟩,⟨⟨(R u71 Z325 71),Z3833,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1139 7),(R (R Z4891 u76 76) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u102 Z1902 102),(R Z5820 u120 120),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2842,Z7160,Z2842,Z2842⟩⟩,⟨⟨(R (R Z517 u3 3) u43 43),(R Z4243 u120 120),(R (R Z517 u3 3) u43 43),(R (R Z517 u3 3) u43 43)⟩,⟨Z1337,Z5291,Z1337,Z1337⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6330,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7332,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z764,Z4431,Z764,Z764⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5429,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨Z2435,Z6886,Z2435,Z2435⟩,⟨Z3382,(R Z7523 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3656,Z7788,(R Z87 u68 68)⟩,⟨(R u84 Z1003 84),(R Z4770 u76 76),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u65 Z1695 65),Z5637,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2649,Z7062,Z2649,Z2649⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),Z3881,(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u71 Z1175 71),Z5207,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1984 7),Z5845,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u54 Z2881 54),Z7194,(R u54 Z2881 54),(R u54 Z2881 54)⟩⟩,⟨⟨Z625,Z4282,Z625,Z625⟩,⟨Z1376,Z5314,Z1376,Z1376⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6418,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7375,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z804,(R Z4492 u100 100),Z804,Z804⟩,⟨Z1569,Z5471,Z1569,Z1569⟩,⟨(R u108 Z2485 108),Z6905,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3443,(R Z7589 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3713,Z7825,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1051,(R Z4803 u76 76),Z1051,Z1051⟩,⟨(R u102 Z1756 102),(R Z5682 u100 100),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2668,Z7090,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z398 1),(R Z3994 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1220 84),Z5228,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2019 71),Z6050,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2951 121),Z7241,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4322 u100 100),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1424,Z5347,Z1424,Z1424⟩,⟨Z2306,Z6526,Z2306,Z2306⟩,⟨(R u126 Z3291 126),(R Z7445 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u65 Z856 65),Z4571,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1591,Z5502,Z1591,Z1591⟩,⟨(R u121 Z2535 121),(R Z6936 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3505,Z7641,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3579,Z7716,(R u65 Z23 65)⟩,⟨(R u84 Z904 84),Z4654,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1635,Z5566,Z1635,Z1635⟩,⟨Z2590,Z6987,Z2590,Z2590⟩⟩,⟨⟨(R u7 Z309 7),Z3784,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1108,(R (R Z4848 u76 76) u100 100),Z1108,Z1108⟩,⟨(R u4 Z1828 4),(R Z5771 u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7134 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u78 Z472 78),Z4195,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1288,(R Z5257 u100 100),Z1288,Z1288⟩,⟨(R u57 Z2100 57),(R Z6194 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3033 57),Z7281,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z733 71),Z4392,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1484,Z5406,Z1484,Z1484⟩,⟨Z2411,Z6642,Z2411,Z2411⟩,⟨Z3341,Z7480,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3620,(R Z7754 u28 28),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u84 Z944 84),(R Z4700 u120 120),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1655,(R Z5614 u120 120),Z1655,Z1655⟩,⟨Z2632,Z7036,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z329 71),Z3854,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1146 7),(R (R Z4901 u76 76) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u117 Z1914 117),Z5826,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2849 u53 53),Z7166,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R u107 Z538 107),Z4248,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1353,Z5297,Z1353,Z1353⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6358,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u108 Z3105 108),Z7338,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z778,Z4450,Z778,Z778⟩,⟨(R u126 Z1544 126),Z5437,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u107 Z2440 107),Z6890,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3388,Z7532,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3666,Z7798,(R u4 Z156 4)⟩,⟨(R u84 Z1011 84),(R Z4776 u76 76),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u65 Z1704 65),Z5642,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2656,Z7069,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z362 71),Z3886,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1196,Z5212,Z1196,Z1196⟩,⟨(R u7 Z1992 7),Z5855,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2888,Z7200,Z2888,Z2888⟩⟩,⟨⟨(R u78 Z631 78),Z4292,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1381,Z5322,Z1381,Z1381⟩,⟨(R u107 Z2230 107),Z6442,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3243,Z7404,Z3243,Z3243⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4502 u100 100) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1578,Z5483,Z1578,Z1578⟩,⟨Z2489,Z6911,Z2489,Z2489⟩,⟨Z3469,(R Z7594 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z247,Z3737,Z7846,Z247⟩,⟨(R u117 Z1058 117),(R (R Z4810 u76 76) u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1765,(R Z5687 u100 100),Z1765,Z1765⟩,⟨Z2674,Z7098,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4002 u76 76) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,Z5233,Z1235,Z1235⟩,⟨Z2030,Z6074,Z2030,Z2030⟩,⟨(R u121 Z2956 121),(R Z7252 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4342,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u84 Z1431 84),(R Z5357 u100 100),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6542 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u126 Z3303 126),(R Z7450 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z873,Z4586,Z873,Z873⟩,⟨Z1597,(R Z5509 u100 100),Z1597,Z1597⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6949 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3521,(R Z7649 u28 28),Z3521,Z3521⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43296 ok43296)
