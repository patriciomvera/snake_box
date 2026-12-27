import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def s34847 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391821) (lf 57349) (lf 57349)) (node (lf 1335331) (lf 837764092583641132) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 134701315481638) (lf 1613893) (lf 1613893)) (node (lf 15504007363) (lf 8191048005539336503318) (lf 15504007363) (lf 15504007363))) (node (node (lf 106507) (lf 3441023) (lf 106507) (lf 106507)) (node (lf 90067113590792198824411146) (lf 981886979388424244) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48933703852041) (lf 134700912476192) (lf 48933703852041) (lf 48933703852041)) (node (lf 1958095) (lf 828753601907441700) (lf 1958095) (lf 1958095))) (node (node (lf 1812111379) (lf 918834388602028086) (lf 1812111379) (lf 1812111379)) (node (lf 106114751766673) (lf 8412670160794827784246) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436465229) (lf 666607518621007880) (lf 5436465229) (lf 5436465229)) (node (lf 1153058410180837560) (lf 7969903260431649685546) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 50031738740763) (lf 981894678989979720) (lf 50031738740763) (lf 50031738740763)) (node (lf 855786745484361882) (lf 954868682575216704) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14564368585) (lf 999873891047030792) (lf 14564368585) (lf 14564368585)) (lf 3244315))) (node (node (node (lf 1597573) (lf 3473755) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 7084387488397454164012) (lf 1351717) (lf 1351717)) (node (lf 125907840311491) (lf 1103500665089097736) (lf 125907840311491) (lf 125907840311491)) (node (lf 134155788370084) (lf 909809593470238742) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 11611021453) (lf 954857684640038919) (lf 11611021453) (lf 11611021453)) (node (lf 24741897609229) (lf 954875276826345524) (lf 24741897609229) (lf 24741897609229)) (node (lf 99739700883462732043010058) (lf 1103512761596231716) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1007715) (lf 891802893152731172) (lf 1007715) (lf 1007715))) (node (node (lf 1220755) (lf 100064618856502) (lf 1220755) (lf 1220755)) (node (lf 12550824099) (lf 7822284280641524072506) (lf 12550824099) (lf 12550824099)) (node (lf 1728659) (lf 6125057697579801018376) (lf 1728659) (lf 1728659)) (node (lf 69826438225983) (lf 909831590682116158) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 8043618172539877081226) (lf 1026932874287022156) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 96114251522628260181950494) (lf 918844283602698312) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 999920078253801626) (lf 666609717644263436) (lf 999920078253801626) (lf 999920078253801626)) (lf 3244331))) (node (node (node (lf 4630585349) (lf 3359079) (lf 4630585349) (lf 4630585349)) (node (lf 1026915284114751620) (lf 7822320301741961707564) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670172895966150788) (lf 134699570495500) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407143297191) (lf 765696606027989018) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433745) (lf 100059182432267) (lf 1433745) (lf 1433745)) (node (lf 846773498580123788) (lf 125352782102580) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 42336231399437) (lf 16443179088) (lf 42336231399437) (lf 42336231399437)) (node (lf 1728691) (lf 882806693175001126) (lf 1728691) (lf 1728691))) (node (node (lf 12282224791) (lf 1035930175722176523) (lf 12282224791) (lf 12282224791)) (node (lf 101717107859607) (lf 918836587021303866) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002017000365523092) (lf 747672311913824264) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3547567) (lf 122058139566174) (lf 3547567) (lf 3547567))) (node (node (lf 1302559) (lf 1117009263874179083) (lf 1302559) (lf 1302559)) (node (lf 175926223028272) (lf 8486457149184428113996) (lf 175926223028272) (lf 175926223028272)) (node (lf 1826911) (lf 972878683977744396) (lf 1826911) (lf 1826911)) (lf 3522871))) (node (node (node (lf 7231862348606289805445) (lf 3449251) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 2617548809) (lf 8412697176895033917484) (lf 2617548809) (lf 2617548809)) (node (lf 44535120453701) (lf 134702523662358) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040878251) (lf 7453232291282698944544) (lf 16040878251) (lf 16040878251))) (node (node (lf 5435957261) (lf 125351036878859) (lf 5435957261) (lf 5435957261)) (node (lf 12819243183) (lf 8486367065097252634678) (lf 12819243183) (lf 12819243183)) (node (lf 1695823) (lf 16442523728) (lf 1695823) (lf 1695823)) (node (lf 7986798647) (lf 7969903258232626429990) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416458901) (lf 981890281211904064) (lf 12416458901) (lf 12416458901)) (node (lf 1531963) (lf 7822320312737077985344) (lf 1531963) (lf 1531963)) (node (lf 999917878626533526) (lf 882780299124572168) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3260687) (lf 8191327257303536304202) (lf 3260687) (lf 3260687))) (node (node (lf 12819095707) (lf 1117018059967332363) (lf 12819095707) (lf 12819095707)) (node (lf 9445602263833815416992) (lf 8486529211176512684116) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 5973352481) (lf 765693307493105684) (lf 5973352481) (lf 5973352481)) (lf 3547567)))) (node (node (node (node (lf 548869) (lf 3211601) (lf 548869) (lf 548869)) (node (lf 3422871587) (lf 981879282806980652) (lf 3422871587) (lf 3422871587)) (node (lf 46734412161093) (lf 1103466580228128776) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 828753600967917590) (lf 1876069) (lf 1876069))) (node (node (lf 1155211) (lf 126452897726475) (lf 1155211) (lf 1155211)) (node (lf 11745468587) (lf 918839882200645684) (lf 11745468587) (lf 11745468587)) (node (lf 119310502125765) (lf 1103473179177041956) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911055) (lf 8191102056431446442020) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403094675) (lf 954863182198259723) (lf 10403094675) (lf 10403094675)) (node (lf 864788446912544912) (lf 8412697182392592056374) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12396576851988690042896) (lf 675614717875765256) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1007725) (lf 855785096081817648) (lf 1007725) (lf 1007725))) (node (node (lf 10404369013426501148682) (lf 1035937872303685643) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12953559213) (lf 981890280339488832) (lf 12953559213) (lf 12953559213)) (node (lf 52232909840411) (lf 6051198665889813790732) (lf 52232909840411) (lf 52232909840411)) (lf 3178785))) (node (node (node (lf 1597575) (lf 3318163) (lf 1597575) (lf 1597575)) (node (lf 55528894275619) (lf 8043618180232095678508) (lf 55528894275619) (lf 55528894275619)) (node (lf 112713432342661) (lf 1103463281961631756) (lf 112713432342661) (lf 112713432342661)) (node (lf 57731273482311) (lf 82470352060438) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 13758472325) (lf 981879282806915083) (lf 13758472325) (lf 13758472325)) (node (lf 59926672416805) (lf 112158642372660) (lf 59926672416805) (lf 59926672416805)) (node (lf 13893214411) (lf 1103492970520854566) (lf 13893214411) (lf 13893214411)) (node (lf 811059) (lf 8191327236412815376420) (lf 811059) (lf 811059))) (node (node (lf 1745045) (lf 900822189115768890) (lf 1745045) (lf 1745045)) (node (lf 11363716796102272647188) (lf 9150449853951027707962) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 48933972369429) (lf 7305649318299359805448) (lf 48933972369429) (lf 48933972369429)) (node (lf 14093884496544365527102) (lf 107764488405060) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10403094669) (lf 1035940071326973963) (lf 10403094669) (lf 10403094669)) (node (lf 106115691372719) (lf 9150539933640156676168) (lf 106115691372719) (lf 106115691372719)) (node (lf 761947) (lf 6125012663782550487052) (lf 761947) (lf 761947)) (lf 3391789))) (node (node (node (lf 2483200005) (lf 3309935) (lf 2483200005) (lf 2483200005)) (node (lf 56628003266595) (lf 900814491930394668) (lf 56628003266595) (lf 56628003266595)) (node (lf 12027628456416746422278) (lf 1103472078591655956) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1108012517094375590) (lf 101165405372442) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1695883) (lf 105562176487476) (lf 1695883) (lf 1695883)) (node (lf 3288719403) (lf 7379535399074901999670) (lf 3288719403) (lf 3288719403)) (node (lf 100344827939109294114947140) (lf 16443179112) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 958565) (lf 972878685722574886) (lf 958565) (lf 958565))) (node (node (lf 12282224791) (lf 1116994970222805003) (lf 12282224791) (lf 12282224791)) (node (lf 135802505322663) (lf 954865384040333370) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564352151) (lf 828759097586614280) (lf 14564352151) (lf 14564352151)) (node (lf 3227913) (lf 8781560010671462629438) (lf 3227913) (lf 3227913))) (node (node (lf 6375612447) (lf 116556688949259) (lf 6375612447) (lf 6375612447)) (node (lf 106115691421857) (lf 8486484170782192386124) (lf 106115691421857) (lf 106115691421857)) (node (lf 8523603999) (lf 8191264172823892541452) (lf 8523603999) (lf 8523603999)) (lf 3473723))) (node (node (node (lf 319495) (lf 3187075) (lf 319495) (lf 319495)) (node (lf 7046750217) (lf 9150611975841031946284) (lf 7046750217) (lf 7046750217)) (node (lf 57729796874311) (lf 1103472078994309146) (lf 57729796874311) (lf 57729796874311)) (node (lf 15973761194) (lf 7453250305681208459296) (lf 15973761194) (lf 15973761194))) (node (node (lf 3288604689) (lf 126453166161972) (lf 3288604689) (lf 3288604689)) (node (lf 16040452267) (lf 7822320307239519846454) (lf 16040452267) (lf 16040452267)) (node (lf 7449747535) (lf 5460866824533992112136) (lf 7449747535) (lf 7449747535)) (node (lf 2023655) (lf 91266445082662) (lf 2023655) (lf 2023655))) (node (node (lf 14564139157) (lf 1035933476472012864) (lf 14564139157) (lf 14564139157)) (node (lf 11585104751532957909034) (lf 9150485886046581620800) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1108007568218308758) (lf 7969885227341442498568) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3195157) (lf 130849266532432) (lf 3195157) (lf 3195157))) (node (node (lf 14966841503) (lf 125352782102539) (lf 14966841503) (lf 14966841503)) (node (lf 5033746499) (lf 1035944470984310868) (lf 5033746499) (lf 5033746499)) (node (lf 1585318751787155488) (lf 7453340371076686266388) (lf 1585318751787155488) (lf 1585318751787155488)) (lf 3342661)))) (node (node (node (node (lf 548875) (lf 3391829) (lf 548875) (lf 548875)) (node (lf 12013838499) (lf 6863008545114027376684) (lf 12013838499) (lf 12013838499)) (node (lf 55531042021381) (lf 1103475376321282056) (lf 55531042021381) (lf 55531042021381)) (node (lf 59930162274341) (lf 7453277321781414592534) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1155085) (lf 819749693805658123) (lf 1155085) (lf 1155085)) (node (lf 11745452195) (lf 1116998268757737524) (lf 11745452195) (lf 11745452195)) (node (lf 118760746303684) (lf 1103486373316771876) (lf 118760746303684) (lf 118760746303684)) (node (lf 17181819056) (lf 7010555471708161441828) (lf 17181819056) (lf 17181819056))) (node (node (lf 12013756563) (lf 1026920779659116598) (lf 12013756563) (lf 12013756563)) (node (lf 3557187619) (lf 8486529194683838267446) (lf 3557187619) (lf 3557187619)) (node (lf 5704933395) (lf 7453178234893030866952) (lf 5704933395) (lf 5704933395)) (node (lf 1711434936395595868) (lf 7453340386469849055280) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 12550660251) (lf 109960223506504) (lf 12550660251) (lf 12550660251)) (node (lf 35738356244535) (lf 9150620994035402981440) (lf 35738356244535) (lf 35738356244535)) (node (lf 104576584816600607743361050) (lf 828743704692031500) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3211559))) (node (node (node (lf 1335443) (lf 3490145) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 7379562415175108132908) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377247941) (lf 1103472078054785036) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029808136231) (lf 7453223280784909303834) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 139275) (lf 1026915279751708683) (lf 139275) (lf 139275)) (node (lf 11068532857727317475340) (lf 1117009263874179124) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13893198019) (lf 134701315325990) (lf 13893198019) (lf 13893198019)) (node (lf 2007267) (lf 828755801064947750) (lf 2007267) (lf 2007267))) (node (node (lf 10256632915856606773254) (lf 918836587893719098) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11437260579116744491030) (lf 8043681238323460374586) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 102762974726248130400632852) (lf 6272640657369000624136) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3195139) (lf 1071965575314260038) (lf 3195139) (lf 3195139))) (node (node (lf 12684894349) (lf 112159515197516) (lf 12684894349) (lf 12684894349)) (node (lf 7084410014100092207262) (lf 981894678385999944) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 761933) (lf 7010501415318493364236) (lf 761933) (lf 761933)) (lf 3391797))) (node (node (node (lf 11074084997) (lf 3391859) (lf 11074084997) (lf 11074084997)) (node (lf 127005875298467) (lf 8486421102795223040044) (lf 127005875298467) (lf 127005875298467)) (node (lf 13490512067) (lf 1103486372243030036) (lf 13490512067) (lf 13490512067)) (node (lf 66527500755017) (lf 909811792493494298) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1433759) (lf 112155286732811) (lf 1433759) (lf 1433759)) (node (lf 3154468903) (lf 8412553067204515938358) (lf 3154468903) (lf 3154468903)) (node (lf 121509793849541) (lf 134703328395332) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007269) (lf 7305766428382346068006) (lf 2007269) (lf 2007269))) (node (node (lf 14563860629) (lf 102263910547514) (lf 14563860629) (lf 14563860629)) (node (lf 9076626847213796245654) (lf 981886981804605498) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564253847) (lf 891813890416492552) (lf 14564253847) (lf 14564253847)) (node (lf 3195149) (lf 972885278631592004) (lf 3195149) (lf 3195149))) (node (node (lf 4228112407) (lf 1117012562409111563) (lf 4228112407) (lf 4228112407)) (node (lf 141300197744817) (lf 9150611993433217990732) (lf 141300197744817) (lf 141300197744817)) (node (lf 122610177917086) (lf 7453160227091591118868) (lf 122610177917086) (lf 122610177917086)) (lf 3277119))) (node (node (node (lf 1368199) (lf 3416479) (lf 1368199) (lf 1368199)) (node (lf 7046832137) (lf 900819985864507444) (lf 7046832137) (lf 7046832137)) (node (lf 57729259986953) (lf 909811794976522266) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693645) (lf 7453340377673756033056) (lf 7315693645) (lf 7315693645))) (node (node (lf 10805715085) (lf 9060728884) (lf 10805715085) (lf 10805715085)) (node (lf 8781505959783715651750) (lf 900819989488533558) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7449731143) (lf 630578721601978376) (lf 7449731143) (lf 7449731143)) (node (lf 13872496543863466164312) (lf 855785095679164458) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14564139145) (lf 1116998268757737483) (lf 14564139145) (lf 14564139145)) (node (lf 103916399583387) (lf 8412634137495366893632) (lf 103916399583387) (lf 103916399583387)) (node (lf 66526426865737) (lf 8191264170624869285896) (lf 66526426865737) (lf 66526426865737)) (lf 3162391)) (node (node (lf 1297071879269629968) (lf 1117019160754192486) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 13624713411) (lf 1026940570264436826) (lf 13624713411) (lf 13624713411)) (node (lf 6778806339) (lf 909808493958610964) (lf 6778806339) (lf 6778806339)) (lf 3260743)))) (node (node (node (node (lf 1106053) (lf 3539285) (lf 1106053) (lf 1106053)) (node (lf 15235080355) (lf 7822239236948668891180) (lf 15235080355) (lf 15235080355)) (node (lf 112713432342723) (lf 1103490769484300296) (lf 112713432342723) (lf 112713432342723)) (node (lf 107598678076771388835266596) (lf 101165136936982) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 9887797105876965343236) (lf 864785690750451723) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1417261) (lf 981894675969933364) (lf 1417261) (lf 1417261)) (node (lf 118760746287240) (lf 134701180911652) (lf 118760746287240) (lf 118760746287240)) (node (lf 1007735) (lf 909828290805055524) (lf 1007735) (lf 1007735))) (node (node (lf 46732801122323) (lf 1035927979182309430) (lf 46732801122323) (lf 46732801122323)) (node (lf 3959840787) (lf 1035927978309894198) (lf 3959840787) (lf 3959840787)) (node (lf 14295916739) (lf 7305631303900850290696) (lf 14295916739) (lf 14295916739)) (node (lf 2007261) (lf 909823888732012592) (lf 2007261) (lf 2007261))) (node (node (lf 14698373275) (lf 954875276826345483) (lf 14698373275) (lf 14698373275)) (node (lf 69823216705591) (lf 8043699260418551283784) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610245001371) (lf 7453151215494289850380) (lf 122610245001371) (lf 122610245001371)) (lf 3408169))) (node (node (node (lf 1089541) (lf 3424613) (lf 1089541) (lf 1089541)) (node (lf 94569074278532) (lf 8412580083304722071596) (lf 94569074278532) (lf 94569074278532)) (node (lf 8412670172896167502018) (lf 1103492968776024076) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407143526599) (lf 7305658335394219212826) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 81605370723245044590002182) (lf 1116987273641295883) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 95119232770189) (lf 1117012562409111604) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 134702926594110) (lf 1679437) (lf 1679437)) (node (lf 2023635) (lf 828759099599880230) (lf 2023635) (lf 2023635))) (node (node (lf 10256632915856606773254) (lf 981886982677020730) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11437512784544503480342) (lf 7822338323837052616762) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 119311307415701) (lf 7305658325498614562824) (lf 119311307415701) (lf 119311307415701)) (node (lf 3318163) (lf 111063023288394) (lf 3318163) (lf 3318163))) (node (node (lf 990895282853200020) (lf 1026937272601968724) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 864796144030826654) (lf 9150620998433449492552) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1810651) (lf 765688909446594572) (lf 1810651) (lf 1810651)) (lf 3522869))) (node (node (node (lf 13221601413) (lf 3252619) (lf 13221601413) (lf 13221601413)) (node (lf 1035927981061849222) (lf 8412670155297269645356) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15503777987) (lf 1103466581167652886) (lf 15503777987) (lf 15503777987)) (node (lf 8121032805) (lf 6125057710773940551712) (lf 8121032805) (lf 8121032805))) (node (node (lf 1187857) (lf 116557561364532) (lf 1187857) (lf 1187857)) (node (lf 7449468967) (lf 7527136373262611120182) (lf 7449468967) (lf 7449468967)) (node (lf 112713499443340) (lf 134703462809670) (lf 112713499443340) (lf 112713499443340)) (node (lf 8121147495) (lf 882796793409601574) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416376969) (lf 954868683179196480) (lf 12416376969) (lf 12416376969)) (node (lf 136902151184567) (lf 9150620990736868098106) (lf 136902151184567) (lf 136902151184567)) (node (lf 14966907031) (lf 7305766411889671651336) (lf 14966907031) (lf 14966907031)) (node (lf 3326221) (lf 972886378143219782) (lf 3326221) (lf 3326221))) (node (node (lf 10805829783) (lf 1035953267681312868) (lf 10805829783) (lf 10805829783)) (node (lf 141300197695665) (lf 1117004866230616140) (lf 141300197695665) (lf 141300197695665)) (node (lf 6376071201) (lf 7453205263087864905748) (lf 6376071201) (lf 6376071201)) (lf 3408193))) (node (node (node (lf 13490004101) (lf 3539325) (lf 13490004101) (lf 13490004101)) (node (lf 1333122667527831560) (lf 1116992771199516724) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 57730333745221) (lf 1103472079396962336) (lf 57730333745221) (lf 57730333745221)) (node (lf 69826438291535) (lf 909815091028377632) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 11879587985) (lf 837769595577647158) (lf 11879587985) (lf 11879587985)) (node (lf 4362477585) (lf 8486421108292781178934) (lf 4362477585) (lf 4362477585)) (node (lf 16040714443) (lf 7453151213295266594824) (lf 16040714443) (lf 16040714443)) (node (lf 1153058410315284696) (lf 7453340383171314171946) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 972878684649324680) (lf 918844284206678088) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 855787295844221098) (lf 8043735284817523802176) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1777877) (lf 74773770665992) (lf 1777877) (lf 1777877)) (lf 3293463)) (node (node (lf 1319057) (lf 136348502573176) (lf 1319057) (lf 1319057)) (node (lf 14161600707) (lf 9150621013826612281444) (lf 14161600707) (lf 14161600707)) (node (lf 1876195) (lf 81370840432660) (lf 1876195) (lf 1876195)) (lf 3162443))))) (node (node (node (node (node (lf 90117) (lf 3457357) (lf 90117) (lf 90117)) (node (lf 2617548835) (lf 864785690750517292) (lf 2617548835) (lf 2617548835)) (node (lf 46734143692867) (lf 1103458883646619656) (lf 46734143692867) (lf 46734143692867)) (node (lf 15504007331) (lf 7453205264187376533526) (lf 15504007331) (lf 15504007331))) (node (node (lf 221195) (lf 3506559) (lf 221195) (lf 221195)) (node (lf 10994466657705893576714) (lf 1026922976333217844) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 57729796874249) (lf 1103500666699710496) (lf 57729796874249) (lf 57729796874249)) (node (lf 1958063) (lf 7453232293481722200100) (lf 1958063) (lf 1958063))) (node (node (lf 5570207763) (lf 918834384642424843) (lf 5570207763) (lf 5570207763)) (node (lf 12953460909) (lf 8486457137089800208438) (lf 12953460909) (lf 12953460909)) (node (lf 5436465225) (lf 7305586267904576503816) (lf 5436465225) (lf 5436465225)) (node (lf 1040507) (lf 909820590197129258) (lf 1040507) (lf 1040507))) (node (node (lf 50031738707987) (lf 981894679258415176) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953559227) (lf 8412697187890150195264) (lf 12953559227) (lf 12953559227)) (node (lf 16711885001) (lf 5534689831825006821388) (lf 16711885001) (lf 16711885001)) (lf 3277083))) (node (node (node (lf 1138823) (lf 3490139) (lf 1138823) (lf 1138823)) (node (lf 3557072931) (lf 7379535393577343860780) (lf 3557072931) (lf 3557072931)) (node (lf 125908377182403) (lf 1103503963624030216) (lf 125908377182403) (lf 125908377182403)) (node (lf 1099004218327990436) (lf 7969903249436533407766) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 13758505101) (lf 954857684640038923) (lf 13758505101) (lf 13758505101)) (node (lf 59926403964965) (lf 981896874993221684) (lf 59926403964965) (lf 59926403964965)) (node (lf 12175202411205714526218) (lf 134702523793446) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1007699) (lf 909817291662245924) (lf 1007699) (lf 1007699))) (node (node (lf 14295408787) (lf 864793392096739386) (lf 14295408787) (lf 14295408787)) (node (lf 12550824083) (lf 8043645209526441345082) (lf 12550824083) (lf 12550824083)) (node (lf 14698569923) (lf 6493992579054663139336) (lf 14698569923) (lf 14698569923)) (node (lf 14093884496544902529118) (lf 104465953325118) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10805797013) (lf 1026932871938015243) (lf 10805797013) (lf 10805797013)) (node (lf 106115691405495) (lf 8043735289215570313288) (lf 106115691405495) (lf 106115691405495)) (node (lf 990912328639266970) (lf 8781316788803793485836) (lf 990912328639266970) (lf 990912328639266970)) (lf 3260715))) (node (node (node (lf 1409392645) (lf 3424615) (lf 1409392645) (lf 1409392645)) (node (lf 125355869642884) (lf 8043681230626878980140) (lf 125355869642884) (lf 125355869642884)) (node (lf 8412670172896167501956) (lf 1103464382010146836) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 135805189808295) (lf 7453277323980437848090) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695889) (lf 102263641554996) (lf 1695889) (lf 1695889)) (node (lf 846771849111306380) (lf 1117019159478976564) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928551710733) (lf 134704671424600) (lf 59928551710733) (lf 59928551710733)) (node (lf 1108019663920054450) (lf 891813892429758502) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1302679) (lf 1035930178205564986) (lf 1302679) (lf 1302679)) (node (lf 135802102669479) (lf 8043735281518988918842) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002018649834291348) (lf 7010528434717234380808) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3383707) (lf 891817186803892286) (lf 3383707) (lf 3383707))) (node (node (lf 2214846491) (lf 1117009265149542484) (lf 2214846491) (lf 2214846491)) (node (lf 175926223028256) (lf 9150539935839179931724) (lf 175926223028256) (lf 175926223028256)) (node (lf 6376087631) (lf 101164465848332) (lf 6376087631) (lf 6376087631)) (lf 3359035))) (node (node (node (lf 1105927) (lf 3473785) (lf 1105927) (lf 1105927)) (node (lf 7046750245) (lf 9150566939844758159404) (lf 7046750245) (lf 7046750245)) (node (lf 57729259987013) (lf 1103500666028621846) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040681643) (lf 747685504442744864) (lf 16040681643) (lf 16040681643))) (node (node (lf 2214731785) (lf 125353654517812) (lf 2214731785) (lf 2214731785)) (node (lf 16040468655) (lf 9150449851752004452406) (lf 16040468655) (lf 16040468655)) (node (lf 5436465227) (lf 1103503968992739416) (lf 5436465227) (lf 5436465227)) (node (lf 16712130791) (lf 8191264187117543702566) (lf 16712130791) (lf 16712130791))) (node (node (lf 14563942549) (lf 1026926274868150279) (lf 14563942549) (lf 14563942549)) (node (lf 34638576115739) (lf 8043681241621995257920) (lf 34638576115739) (lf 34638576115739)) (node (lf 1108007568621060246) (lf 882780300735184904) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3293455) (lf 972888577166475338) (lf 3293455) (lf 3293455))) (node (node (lf 14966579355) (lf 1117018061242564708) (lf 14966579355) (lf 14966579355)) (node (lf 1597507) (lf 9150611997831264501844) (lf 1597507) (lf 1597507)) (node (lf 1585318752055656528) (lf 7453277320681902964756) (lf 1585318752055656528) (lf 1585318752055656528)) (lf 3457347)))) (node (node (node (node (lf 286727) (lf 3244369) (lf 286727) (lf 286727)) (node (lf 3422904355) (lf 1026915279751774252) (lf 3422904355) (lf 3422904355)) (node (lf 55530505183301) (lf 1103469878763061256) (lf 55530505183301) (lf 55530505183301)) (node (lf 59930430971973) (lf 7453232285785140805654) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 1269899) (lf 136348770959367) (lf 1269899) (lf 1269899)) (node (lf 102815948431523) (lf 954868679756480564) (lf 102815948431523) (lf 102815948431523)) (node (lf 110514274869385) (lf 1103475378200330276) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911023) (lf 747687705076613156) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013707411) (lf 954863185889493046) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 8486484158687564480566) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 6125012661583527231496) (lf 1728595) (lf 1728595)) (node (lf 1007709) (lf 909828291610361904) (lf 1007709) (lf 1007709))) (node (node (lf 10404369013426299748362) (lf 1117002666804314119) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1581245) (lf 8486529200181396406336) (lf 1581245) (lf 1581245)) (node (lf 104576584825608357357961290) (lf 6124985642184786214924) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3211553))) (node (node (node (lf 1204363) (lf 3342687) (lf 1204363) (lf 1204363)) (node (lf 3557138469) (lf 8412553061706957799468) (lf 3557138469) (lf 3557138469)) (node (lf 125908377215173) (lf 1103464381473275916) (lf 125908377215173) (lf 125908377215173)) (node (lf 61029942616135) (lf 7453205266386399789082) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 112711552835717) (lf 981879286095626284) (lf 112711552835717) (lf 112711552835717)) (node (lf 11068262641749675245580) (lf 981901273039798324) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 120410282221763) (lf 909818392448942118) (lf 120410282221763) (lf 120410282221763)) (node (lf 679987) (lf 972867686445547556) (lf 679987) (lf 679987))) (node (node (lf 14295408773) (lf 900822189384204346) (lf 14295408773) (lf 14295408773)) (node (lf 1387172460461588500) (lf 864793391492759610) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 46734814781461) (lf 738665111048454152) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105593) (lf 909835988728627270) (lf 2105593) (lf 2105593))) (node (node (lf 12684845205) (lf 1117004866834595916) (lf 12684845205) (lf 12684845205)) (node (lf 106115691372703) (lf 954873080621727816) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241869909) (lf 7453178237092054122508) (lf 6241869909) (lf 6241869909)) (lf 3440941))) (node (node (node (lf 4630683653) (lf 3342703) (lf 4630683653) (lf 4630683653)) (node (lf 56628540203047) (lf 7822338316140471222316) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217785703672605851654) (lf 1103473178103300116) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870067985174806694) (lf 7453340374375221149722) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1302663) (lf 105557411659787) (lf 1302663) (lf 1302663)) (node (lf 3288719399) (lf 7527109351664846848054) (lf 3288719399) (lf 3288719399)) (node (lf 100344237589254090412032012) (lf 1103492972131467326) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 958549) (lf 999900283486847014) (lf 958549) (lf 958549))) (node (node (lf 10805764245) (lf 1116994971498381370) (lf 10805764245) (lf 10805764245)) (node (lf 7010591510958326464662) (lf 8412697184591615311930) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14967054535) (lf 7305703361494888349704) (lf 14967054535) (lf 14967054535)) (node (lf 3260681) (lf 104460584615998) (lf 3260681) (lf 3260681))) (node (node (lf 2080595991) (lf 1026940568519524363) (lf 2080595991) (lf 2080595991)) (node (lf 106115691389105) (lf 9150566957436944203852) (lf 106115691389105) (lf 106115691389105)) (node (lf 12913288357382577569822) (lf 909804097522712588) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3506491))) (node (node (node (lf 581639) (lf 3219847) (lf 581639) (lf 581639)) (node (lf 3288637449) (lf 1026915281496997932) (lf 3288637449) (lf 3288637449)) (node (lf 44535120453641) (lf 1103473178505953306) (lf 44535120453641) (lf 44535120453641)) (node (lf 15973564586) (lf 7453277327278972731424) (lf 15973564586) (lf 15973564586))) (node (node (lf 5436088337) (lf 136348502523956) (lf 5436088337) (lf 5436088337)) (node (lf 12819226791) (lf 8043681236124437119030) (lf 12819226791) (lf 12819226791)) (node (lf 5302214727) (lf 7010393326728413020168) (lf 5302214727) (lf 5302214727)) (node (lf 16577781943) (lf 972868785957175334) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416458889) (lf 1035933474257109003) (lf 12416458889) (lf 12416458889)) (node (lf 11585104751532957909018) (lf 900825487046672448) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1777753) (lf 8191246156226359771144) (lf 1777753) (lf 1777753)) (node (lf 3227925) (lf 1071975465952804952) (lf 3227925) (lf 3227925))) (node (node (lf 8191210140627843104918) (lf 125353654730852) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5570617411) (lf 1117009264277127252) (lf 5570617411) (lf 5570617411)) (node (lf 1585317652275527712) (lf 855765300040679444) (lf 1585317652275527712) (lf 1585317652275527712)) (lf 3162439)))) (node (node (node (node (lf 286739) (lf 3424597) (lf 286739) (lf 286739)) (node (lf 15235063971) (lf 7084369473998944649260) (lf 15235063971) (lf 15235063971)) (node (lf 97926090784102505085681668) (lf 134702523547656) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076773038304280644) (lf 792716004769005590) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 42334217707533) (lf 819749699509993516) (lf 42334217707533) (lf 42334217707533)) (node (lf 12550791339) (lf 105561572507700) (lf 12550791339) (lf 12550791339)) (node (lf 972888033719779464) (lf 1103489671851704356) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1949872) (lf 792723701350400036) (lf 1949872) (lf 1949872))) (node (node (lf 14161240211) (lf 1026920777309929483) (lf 14161240211) (lf 14161240211)) (node (lf 3557187603) (lf 9150611981338590085174) (lf 3557187603) (lf 3557187603)) (node (lf 6107586627) (lf 693629116385280008) (lf 6107586627) (lf 6107586627)) (node (lf 2105589) (lf 891809490222497840) (lf 2105589) (lf 2105589))) (node (node (lf 14698143899) (lf 109959619084299) (lf 14698143899) (lf 14698143899)) (node (lf 69823350956091) (lf 1035933475868033088) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610379350219) (lf 7010429357724455305228) (lf 122610379350219) (lf 122610379350219)) (lf 3227943))) (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 55528894275589) (lf 7527136367765052981292) (lf 55528894275589) (lf 55528894275589)) (node (lf 117111747289221) (lf 1103473177566429196) (lf 117111747289221) (lf 117111747289221)) (node (lf 108203214782563847118798918) (lf 6272640667264605274138) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 253969) (lf 1026915282369413164) (lf 253969) (lf 253969)) (node (lf 11068532859376786243596) (lf 116556688949300) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14698537163) (lf 1103500667370799146) (lf 14698537163) (lf 14698537163)) (node (lf 2007251) (lf 7010528451209908797478) (lf 2007251) (lf 2007251))) (node (node (lf 1252017190627065862) (lf 954865381221548043) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 11437512784544503578662) (lf 8412616119798322495546) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 102762974726246480931749908) (lf 6494001586253917896712) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3227907) (lf 111063023091786) (lf 3227907) (lf 3227907))) (node (node (lf 14832377997) (lf 981901273039798283) (lf 14832377997) (lf 14832377997)) (node (lf 864796144299327662) (lf 8486529204579442917448) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 6241820749) (lf 828753600296828940) (lf 6241820749) (lf 6241820749)) (lf 3424565))) (node (node (node (lf 13221568645) (lf 3424627) (lf 13221568645) (lf 13221568645)) (node (lf 127005875364007) (lf 9150503889449974857772) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893181639) (lf 134700107169812) (lf 13893181639) (lf 13893181639)) (node (lf 8121032807) (lf 8191264180520473935898) (lf 8121032807) (lf 8121032807))) (node (node (lf 1695903) (lf 112159514787892) (lf 1695903) (lf 1695903)) (node (lf 4228243499) (lf 8486340043499488362550) (lf 4228243499) (lf 4228243499)) (node (lf 112713566560397) (lf 1103500669115629636) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007253) (lf 7453340380972290916390) (lf 2007253) (lf 2007253))) (node (node (lf 10805764233) (lf 900825487650652224) (lf 10805764233) (lf 10805764233)) (node (lf 9076653869361651826838) (lf 8486529196882861523002) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14967005383) (lf 909828288926007304) (lf 14967005383) (lf 14967005383)) (node (lf 3244301) (lf 909835983359918150) (lf 3244301) (lf 3244301))) (node (node (lf 6375596055) (lf 1117012563684425818) (lf 6375596055) (lf 6375596055)) (node (lf 141300197744801) (lf 1026932873683042380) (lf 141300197744801) (lf 141300197744801)) (node (lf 6376104025) (lf 675621314945531924) (lf 6376104025) (lf 6376104025)) (lf 3309887))) (node (node (node (lf 1630343) (lf 3441021) (lf 1630343) (lf 1630343)) (node (lf 1333091880531165192) (lf 954863182198259764) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 48933703852101) (lf 1103492969715548186) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315693613) (lf 855771897110446112) (lf 7315693613) (lf 7315693613))) (node (node (lf 11879456909) (lf 8456142859) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 7822338321638029361206) (lf 1450033) (lf 1450033)) (node (lf 7449862223) (lf 6124985639985762959368) (lf 7449862223) (lf 7449862223)) (node (lf 1693419988264583272) (lf 909828291207708714) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 828750302433935496) (lf 1116998270033264704) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 105015911276715) (lf 8486421113790339317824) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120901705) (lf 909801898499457032) (lf 8120901705) (lf 8120901705)) (lf 3211543)) (node (node (lf 1319071) (lf 126452897923174) (lf 1319071) (lf 1319071)) (node (lf 14161584323) (lf 9150621008329054142554) (lf 14161584323) (lf 14161584323)) (node (lf 6778806307) (lf 8191264177221939052564) (lf 6778806307) (lf 6778806307)) (lf 3293511)))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 1138821) (lf 1138821)) (node (lf 12013887651) (lf 8412535047308448284716) (lf 12013887651) (lf 12013887651)) (node (lf 117111478853827) (lf 909801899371872264) (lf 117111478853827) (lf 117111478853827)) (node (lf 107598678076773038304034852) (lf 7453340372176197894166) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 81000834017446539126980612) (lf 900814492534374444) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131685) (lf 1026930672914726964) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663051) (lf 1103500666968145956) (lf 1663051) (lf 1663051)) (node (lf 974947) (lf 101166076461092) (lf 974947) (lf 974947))) (node (node (lf 46732801122309) (lf 1116992772206690358) (lf 46732801122309) (lf 46732801122309)) (node (lf 12550856883) (lf 1116992771602710582) (lf 12550856883) (lf 12550856883)) (node (lf 14295916691) (lf 7453205256490795139080) (lf 14295916691) (lf 14295916691)) (node (lf 2007229) (lf 96764003221552) (lf 2007229) (lf 2007229))) (node (node (lf 120407194820755) (lf 954875280517398604) (lf 120407194820755) (lf 120407194820755)) (node (lf 69823216672815) (lf 8412634141893413404744) (lf 69823216672815) (lf 69823216672815)) (node (lf 120410684874907) (lf 666609716033650700) (lf 120410684874907) (lf 120410684874907)) (lf 3457321))) (node (node (node (lf 872488965) (lf 3457381) (lf 872488965) (lf 872488965)) (node (lf 125355869642914) (lf 9150449846254446313516) (lf 125355869642914) (lf 125355869642914)) (node (lf 7822338331541218279556) (lf 134699570298892) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407143526567) (lf 7453232287984164061210) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1187979) (lf 1116987274916986924) (lf 1187979) (lf 1187979)) (node (lf 103915728511141) (lf 119855223881780) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388921925) (lf 134703329247300) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023603) (lf 7453277330577507614758) (lf 2023603) (lf 2023603))) (node (node (lf 10671546515) (lf 1026922976333217803) (lf 10671546515) (lf 10671546515)) (node (lf 101717107957927) (lf 8043699252721969889338) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834406084) (lf 7453232278088559411208) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3326211) (lf 118759604551760) (lf 3326211) (lf 3326211))) (node (node (lf 990895282853200012) (lf 1035944471588290644) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 860289795624386718) (lf 1117002667207360584) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14832804045) (lf 7010555458514021908492) (lf 14832804045) (lf 14832804045)) (lf 3359031))) (node (node (node (lf 11074183301) (lf 3375481) (lf 11074183301) (lf 11074183301)) (node (lf 1035927981531652230) (lf 8486457131592242069548) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15503843527) (lf 1103469879702585366) (lf 15503843527) (lf 15503843527)) (node (lf 7047258185) (lf 7453223284083444187168) (lf 7047258185) (lf 7047258185))) (node (node (lf 1140957193) (lf 119852807651339) (lf 1140957193) (lf 1140957193)) (node (lf 7449600047) (lf 7822284278442500816950) (lf 7449600047) (lf 7449600047)) (node (lf 120960038027404) (lf 111058526797898) (lf 120960038027404) (lf 120960038027404)) (node (lf 8121147447) (lf 891803991053746214) (lf 8121147447) (lf 8121147447))) (node (node (lf 14563860617) (lf 954868679756480523) (lf 14563860617) (lf 14563860617)) (node (lf 16711622839) (lf 1035930177333149754) (lf 16711622839) (lf 16711622839)) (node (lf 16577716375) (lf 7453340364479616499720) (lf 16577716375) (lf 16577716375)) (node (lf 3162383) (lf 999907975907491910) (lf 3162383) (lf 3162383))) (node (node (lf 12819112095) (lf 1035953265466703883) (lf 12819112095) (lf 12819112095)) (node (lf 9445602264933595545776) (lf 8412697198885266473044) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6376005665) (lf 828753600833699860) (lf 6376005665) (lf 6376005665)) (lf 3440961))) (node (node (node (lf 13490069641) (lf 3359103) (lf 13490069641) (lf 13490069641)) (node (lf 1400875) (lf 900822184887795764) (lf 1400875) (lf 1400875)) (node (lf 48933166948361) (lf 1103473178908606496) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826438291503) (lf 909815092638990368) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 792721505079361672) (lf 864791193073483830) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 106114751783085) (lf 9150503894947532996662) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966972615) (lf 666607517010395144) (lf 14966972615) (lf 14966972615)) (node (lf 1153058410315284664) (lf 855777393057972266) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 972878685320429704) (lf 954873077803057159) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 855787295844221082) (lf 8412670166292385923136) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16711885001) (lf 8191327221019652587528) (lf 16711885001) (lf 16711885001)) (lf 3326231)) (node (node (lf 1581217) (lf 136347898544139) (lf 1581217) (lf 1581217)) (node (lf 14161633475) (lf 1035953267077333092) (lf 14161633475) (lf 14161633475)) (node (lf 15369789635) (lf 972858890352525332) (lf 15369789635) (lf 15369789635)) (lf 3195211))))) (node (node (node (node (node (lf 155653) (lf 3490125) (lf 155653) (lf 155653)) (node (lf 2885984291) (lf 918828887084269612) (lf 2885984291) (lf 2885984291)) (node (lf 46734412128323) (lf 1103463281693196296) (lf 46734412128323) (lf 46734412128323)) (node (lf 1859779) (lf 7453223278585886048278) (lf 1859779) (lf 1859779))) (node (node (lf 352267) (lf 3539327) (lf 352267) (lf 352267)) (node (lf 10994520702001000833034) (lf 1116994970222805044) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 57730333745161) (lf 1103503965234642976) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911055) (lf 747687703466000420) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812127763) (lf 918834388870463542) (lf 1812127763) (lf 1812127763)) (node (lf 11879686289) (lf 9150539923744552026166) (lf 11879686289) (lf 11879686289)) (node (lf 5436448841) (lf 7453160220494521352200) (lf 5436448841) (lf 5436448841)) (node (lf 1007707) (lf 93465468338218) (lf 1007707) (lf 1007707))) (node (node (lf 10404224882845061103626) (lf 1026930675263766600) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12685107373) (lf 8486484164185122619456) (lf 12685107373) (lf 12685107373)) (node (lf 1794139) (lf 5682263784414951669772) (lf 1794139) (lf 1794139)) (lf 3293467))) (node (node (node (lf 1204359) (lf 3539291) (lf 1204359) (lf 1204359)) (node (lf 6778298403) (lf 7527109346167288709164) (lf 6778298403) (lf 6778298403)) (node (lf 117111747322053) (lf 134699302060040) (lf 117111747322053) (lf 117111747322053)) (node (lf 134155788124324) (lf 8191264178321450680342) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 112711552868493) (lf 954857688331354156) (lf 112711552868493) (lf 112711552868493)) (node (lf 59926403964941) (lf 1026932871938015284) (lf 59926403964941) (lf 59926403964941)) (node (lf 12175256455500754599946) (lf 1103490771497566246) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1007667) (lf 999889283538616356) (lf 1007667) (lf 1007667))) (node (node (lf 14295408787) (lf 864793387331960843) (lf 14295408787) (lf 14295408787)) (node (lf 1387172460461703204) (lf 8412580091001303466042) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14698569875) (lf 828752500516749320) (lf 14698569875) (lf 14698569875)) (node (lf 14093884496544902529086) (lf 972881985465417790) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805797005) (lf 1026932874555457612) (lf 10805797005) (lf 10805797005)) (node (lf 106115691405487) (lf 8412670170690432434248) (lf 106115691405487) (lf 106115691405487)) (node (lf 999919527894007962) (lf 7453160222693544607756) (lf 999919527894007962) (lf 999919527894007962)) (lf 3309867))) (node (node (node (lf 2483134469) (lf 3457383) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 8412616112101741101100) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 1103466581033435156) (lf 1630279) (lf 1630279)) (node (lf 1108016365720846534) (lf 909828290133966874) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1302667) (lf 102258474123275) (lf 1302667) (lf 1302667)) (node (lf 846773498580074636) (lf 126452293746740) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 59928820162629) (lf 118759604838488) (lf 59928820162629) (lf 59928820162629)) (node (lf 2007157) (lf 909828290939273254) (lf 2007157) (lf 2007157))) (node (node (lf 1499287) (lf 1116994970222804999) (lf 1499287) (lf 1499287)) (node (lf 100617327796375) (lf 8412670162993851039802) (lf 100617327796375) (lf 100617327796375)) (node (lf 14967054547) (lf 7305676339897124077576) (lf 14967054547) (lf 14967054547)) (node (lf 3178761) (lf 909831583702794302) (lf 3178761) (lf 3178761))) (node (node (lf 2214846487) (lf 116556688949255) (lf 2214846487) (lf 2214846487)) (node (lf 175926222913568) (lf 954875279644983372) (lf 175926222913568) (lf 175926222913568)) (node (lf 8523604059) (lf 7453340366678639755276) (lf 8523604059) (lf 8523604059)) (lf 3391803))) (node (node (node (lf 73735) (lf 3506553) (lf 73735) (lf 73735)) (node (lf 3288653833) (lf 981879285223211052) (lf 3288653833) (lf 3288653833)) (node (lf 40136939708425) (lf 134700241584150) (lf 40136939708425) (lf 40136939708425)) (node (lf 15235375275) (lf 747685506053357600) (lf 15235375275) (lf 15235375275))) (node (node (lf 3288473609) (lf 126452897726516) (lf 3288473609) (lf 3288473609)) (node (lf 11745452199) (lf 864791192469504054) (lf 11745452199) (lf 11745452199)) (node (lf 5436465223) (lf 134704670769240) (lf 5436465223) (lf 5436465223)) (node (lf 2040055) (lf 909818391173873702) (lf 2040055) (lf 2040055))) (node (node (lf 12416360585) (lf 1026926274868150283) (lf 12416360585) (lf 12416360585)) (node (lf 34638576050203) (lf 8412616123096857378880) (lf 34638576050203) (lf 34638576050203)) (node (lf 1108004269683425430) (lf 7453376393276635529224) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3326223) (lf 8781623067663315697738) (lf 3326223) (lf 3326223))) (node (node (lf 12819095703) (lf 125352782102535) (lf 12819095703) (lf 12819095703)) (node (lf 4765294659) (lf 1026937271729553492) (lf 4765294659) (lf 4765294659)) (node (lf 1585318752055656480) (lf 792714905257377812) (lf 1585318752055656480) (lf 1585318752055656480)) (lf 3178821)))) (node (node (node (node (lf 155659) (lf 3342673) (lf 155659) (lf 155659)) (node (lf 11208532131) (lf 1116987273641361452) (lf 11208532131) (lf 11208532131)) (node (lf 55531042054213) (lf 1103472077786349576) (lf 55531042054213) (lf 55531042054213)) (node (lf 59930430971941) (lf 7453250300183650320406) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 1400971) (lf 94561490010123) (lf 1400971) (lf 1400971)) (node (lf 11611234467) (lf 981890277923356724) (lf 11611234467) (lf 11611234467)) (node (lf 119310502125705) (lf 134702523777060) (lf 119310502125705) (lf 119310502125705)) (node (lf 17248936113) (lf 828755800930730020) (lf 17248936113) (lf 17248936113))) (node (node (lf 14161191059) (lf 981884780365135883) (lf 14161191059) (lf 14161191059)) (node (lf 3691421747) (lf 9150566945342316298294) (lf 3691421747) (lf 3691421747)) (node (lf 6107603027) (lf 7010456377123196321800) (lf 6107603027) (lf 6107603027)) (node (lf 958573) (lf 972878686393663536) (lf 958573) (lf 958573))) (node (node (lf 85232590957989897410068490) (lf 1117002667811340360) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1548461) (lf 9150611986836148224064) (lf 1548461) (lf 1548461)) (node (lf 104576584825608357357961242) (lf 6272559594774731063308) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3244321))) (node (node (node (lf 1335435) (lf 3408225) (lf 1335435) (lf 1335435)) (node (lf 6778363941) (lf 9150422824656682041388) (lf 6778363941) (lf 6778363941)) (node (lf 117111478853765) (lf 1103466580496564236) (lf 117111478853765) (lf 117111478853765)) (node (lf 61029942616103) (lf 828752501724708890) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 13758734477) (lf 1026915279751708679) (lf 13758734477) (lf 13758734477)) (node (lf 11068532859376786292772) (lf 1026937269984591924) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 13758980291) (lf 1103500667102363686) (lf 13758980291) (lf 13758980291)) (node (lf 111830139851395718072385586) (lf 8781623046772594769956) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14295408773) (lf 918836583665713159) (lf 14295408773) (lf 14295408773)) (node (lf 1499191) (lf 7527172404258653405242) (lf 1499191) (lf 1499191)) (node (lf 48933972254741) (lf 8191093033839028895752) (lf 48933972254741) (lf 48933972254741)) (node (lf 17249018049) (lf 108863999836230) (lf 17249018049) (lf 17249018049))) (node (node (lf 14832328845) (lf 1117004865827602443) (lf 14832328845) (lf 14832328845)) (node (lf 105015911309487) (lf 8412697192288196706376) (lf 105015911309487) (lf 105015911309487)) (node (lf 6241869901) (lf 7453205258689818394636) (lf 6241869901) (lf 6241869901)) (lf 3457325))) (node (node (node (lf 9463472261) (lf 3482023) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 8043699245025388494892) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027736546106405347334) (lf 1103475377126588436) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 66527500755045) (lf 8191210137324945391642) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1433735) (lf 109960223064116) (lf 1433735) (lf 1433735)) (node (lf 4228259887) (lf 7822257256844736544822) (lf 4228259887) (lf 4228259887)) (node (lf 100344827939107644646129676) (lf 1103500668712976446) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 958517) (lf 101166210678822) (lf 958517) (lf 958517))) (node (node (lf 10134659209) (lf 102263642112058) (lf 10134659209) (lf 10134659209)) (node (lf 9076653869361651925158) (lf 8486484160886587736122) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577716441) (lf 7453277314084833198088) (lf 16577716441) (lf 16577716441)) (node (lf 3326217) (lf 972881980096708670) (lf 3326217) (lf 3326217))) (node (node (lf 4228112411) (lf 1026940571136852058) (lf 4228112411) (lf 4228112411)) (node (lf 106115691389089) (lf 981896877409255500) (lf 106115691389089) (lf 106115691389089)) (node (lf 14967070927) (lf 76972793921548) (lf 14967070927) (lf 14967070927)) (lf 3522875))) (node (node (node (lf 1122439) (lf 3375485) (lf 1122439) (lf 1122439)) (node (lf 7046832165) (lf 9150620983040286703660) (lf 7046832165) (lf 7046832165)) (node (lf 57730333745223) (lf 1103475377529241626) (lf 57730333745223) (lf 57730333745223)) (node (lf 15168258218) (lf 909828290536620064) (lf 15168258218) (lf 15168258218))) (node (node (lf 5436219409) (lf 136347495333899) (lf 5436219409) (lf 5436219409)) (node (lf 16040452263) (lf 8412616117599299239990) (lf 16040452263) (lf 16040452263)) (node (lf 6375989323) (lf 7453115184498247565320) (lf 6375989323) (lf 6375989323)) (node (lf 2023607) (lf 999890383721447462) (lf 2023607) (lf 2023607))) (node (node (lf 14563942537) (lf 1035933476740448320) (lf 14563942537) (lf 14563942537)) (node (lf 11585104751532957843482) (lf 7822338327135587500096) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 5973385289) (lf 891787499989942280) (lf 5973385289) (lf 5973385289)) (lf 3277077)) (node (node (lf 1318945) (lf 1117019160485757030) (lf 1318945) (lf 1318945)) (node (lf 97322144410151951708749891) (lf 8486529214475047567450) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1859683) (lf 891794095449096212) (lf 1859683) (lf 1859683)) (lf 3211591)))) (node (node (node (node (lf 548883) (lf 3473749) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 7379517379178834346028) (lf 11476983971) (lf 11476983971)) (node (lf 97926681079912863791333380) (lf 1103486371437723656) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076773038304280612) (lf 891813891356016662) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 42334217674757) (lf 837764092583575563) (lf 42334217674757) (lf 42334217674757)) (node (lf 12550758563) (lf 918844280247222324) (lf 12550758563) (lf 12550758563)) (node (lf 972888033719779464) (lf 1103490771363348516) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 17181819056) (lf 855785095276511268) (lf 17181819056) (lf 17181819056))) (node (node (lf 7748434236364146507923) (lf 1026920779927552054) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959873587) (lf 1026920779055136822) (lf 3959873587) (lf 3959873587)) (node (lf 1745107) (lf 6051252706886319079432) (lf 1745107) (lf 1745107)) (node (lf 2105565) (lf 909823887121399856) (lf 2105565) (lf 2105565))) (node (node (lf 12550627475) (lf 109960491941960) (lf 12550627475) (lf 12550627475)) (node (lf 69823350956087) (lf 1116998269160849472) (lf 69823350956087) (lf 69823350956087)) (node (lf 121510733373595) (lf 7231790286609372577804) (lf 121510733373595) (lf 121510733373595)) (lf 3260711))) (node (node (node (lf 1597603) (lf 3375461) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 7822284272944942678060) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840311429) (lf 134702523580428) (lf 125907840311429) (lf 125907840311429)) (node (lf 108203214782563847118798886) (lf 828753601236353050) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 385041) (lf 1035922479140667403) (lf 385041) (lf 385041)) (node (lf 97318390292645) (lf 1026940568519524404) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698504387) (lf 134701583761450) (lf 14698504387) (lf 14698504387)) (node (lf 2007219) (lf 7453250308979743342630) (lf 2007219) (lf 2007219))) (node (node (lf 1252030384766599174) (lf 954865384912748602) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 11437512784544503578646) (lf 9150485882748046737466) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 102762974726248130400518164) (lf 828753600028393480) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3252619) (lf 972888582535184458) (lf 3252619) (lf 3252619))) (node (node (lf 846764701211852940) (lf 1026937272333533268) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 864796144299327646) (lf 9150611991234194735176) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 14832853205) (lf 7453232280287582666764) (lf 14832853205) (lf 14832853205)) (lf 3473717))) (node (node (node (lf 10000375941) (lf 3506547) (lf 10000375941) (lf 10000375941)) (node (lf 819750800901554310) (lf 918828890439909420) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 127007486189767) (lf 1103500665894404116) (lf 127007486189767) (lf 127007486189767)) (node (lf 7047274569) (lf 909811794104107034) (lf 7047274569) (lf 7047274569))) (node (node (lf 1695919) (lf 116557292929076) (lf 1695919) (lf 1695919)) (node (lf 7449468971) (lf 9150422830154240180278) (lf 7449468971) (lf 7449468971)) (node (lf 121509793800333) (lf 134703328591940) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023543) (lf 8191210143922015158310) (lf 2023543) (lf 2023543))) (node (node (lf 12416458903) (lf 918839882200645643) (lf 12416458903) (lf 12416458903)) (node (lf 9076653868811560468630) (lf 9150611983537613340730) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14161600663) (lf 101164197216264) (lf 14161600663) (lf 14161600663)) (node (lf 3260685) (lf 972886377069412422) (lf 3260685) (lf 3260685))) (node (node (lf 6375858207) (lf 119855223881739) (lf 6375858207) (lf 6375858207)) (node (lf 106115557171377) (lf 9150621000632472748108) (lf 106115557171377) (lf 106115557171377)) (node (lf 6376103969) (lf 7453178241490100633620) (lf 6376103969) (lf 6376103969)) (lf 3350935))) (node (node (node (lf 1122313) (lf 3473789) (lf 1122313) (lf 1122313)) (node (lf 1333122667527847972) (lf 981884780365135924) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 57729796874309) (lf 909811795379175450) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315497005) (lf 891800692518862880) (lf 7315497005) (lf 7315497005))) (node (node (lf 10805715081) (lf 837769595309211702) (lf 10805715081) (lf 10805715081)) (node (lf 4362477613) (lf 8043699250522946633782) (lf 4362477613) (lf 4362477613)) (node (lf 13893198023) (lf 7231790284410349322248) (lf 13893198023) (lf 13893198023)) (node (lf 1693419988264583256) (lf 972878685991010346) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 972865490509791368) (lf 105562176995392) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 105015911211163) (lf 9150503900445091135552) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564368585) (lf 8781559980984648679432) (lf 14564368585) (lf 14564368585)) (lf 3227927)) (node (node (lf 12953329823) (lf 126452293746699) (lf 12953329823) (lf 12953329823)) (node (lf 15235326147) (lf 1035947769519194202) (lf 15235326147) (lf 15235326147)) (node (lf 6913024067) (lf 909808495569223700) (lf 6913024067) (lf 6913024067)) (lf 3342663)))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 1204357) (lf 1204357)) (node (lf 15235113123) (lf 9150404810258172526636) (lf 15235113123) (lf 15235113123)) (node (lf 125907571876035) (lf 909801899774525448) (lf 125907571876035) (lf 125907571876035)) (node (lf 125909316706469) (lf 8191210135125922136086) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 9887797121270329483274) (lf 918828887084204043) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 26941055131661) (lf 1117002666804314164) (lf 26941055131661) (lf 26941055131661)) (node (lf 50033081294923) (lf 1103503965503078436) (lf 50033081294923) (lf 50033081294923)) (node (lf 974931) (lf 7453340379872779288612) (lf 974931) (lf 974931))) (node (node (lf 1243022085866012676) (lf 1116992771199516683) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 12282388643) (lf 7379562422871689527354) (lf 12282388643) (lf 12282388643)) (node (lf 1794259) (lf 720650712538939400) (lf 1794259) (lf 1794259)) (node (lf 1810621) (lf 972874283515314224) (lf 1810621) (lf 1810621))) (node (node (lf 120409073901723) (lf 981896874993221643) (lf 120409073901723) (lf 120409073901723)) (node (lf 69823216672799) (lf 8486421118188385828936) (lf 69823216672799) (lf 69823216672799)) (node (lf 999920078253867210) (lf 7969660049559096819724) (lf 999920078253867210) (lf 999920078253867210)) (lf 3162411))) (node (node (node (lf 1409359877) (lf 3506533) (lf 1409359877) (lf 1409359877)) (node (lf 1026915284114751620) (lf 864785694911365164) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412634141899923931268) (lf 1103500665357533196) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 127008828350631) (lf 8191102050933888303130) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1187975) (lf 94566456066055) (lf 1187975) (lf 1187975)) (node (lf 97318390243469) (lf 1035953265466703924) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928820162635) (lf 134703463465030) (lf 59928820162635) (lf 59928820162635)) (node (lf 1859795) (lf 792724800862027814) (lf 1859795) (lf 1859795))) (node (node (lf 12282159251) (lf 1026922978950807610) (lf 12282159251) (lf 12282159251)) (node (lf 105015777091751) (lf 8412634134196832010298) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002018649834406036) (lf 747672310303211528) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3449251) (lf 12348883024) (lf 3449251) (lf 3449251))) (node (node (lf 990895282450497676) (lf 1035944469373550603) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1581121) (lf 8043735291414593568844) (lf 1581121) (lf 1581121)) (node (lf 1810645) (lf 855785093665898508) (lf 1810645) (lf 1810645)) (lf 3408183))) (node (node (node (lf 13221666949) (lf 3408249) (lf 13221666949) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 9150539918246993887276) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486430125394151096454) (lf 1103472078725873686) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8121032777) (lf 738678306798600224) (lf 8121032777) (lf 8121032777))) (node (node (lf 2214731789) (lf 119856096297012) (lf 2214731789) (lf 2214731789)) (node (lf 11879702699) (lf 8043645207327418089526) (lf 11879702699) (lf 11879702699)) (node (lf 990904631520952460) (lf 134704670638160) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8523800679) (lf 891803992664358950) (lf 8523800679) (lf 8523800679))) (node (node (lf 14564139159) (lf 954868683447631936) (lf 14564139159) (lf 14564139159)) (node (lf 16711688377) (lf 1116994970625966138) (lf 16711688377) (lf 16711688377)) (node (lf 16577519767) (lf 7969849198544423469064) (lf 16577519767) (lf 16577519767)) (node (lf 3211535) (lf 999910174259544138) (lf 3211535) (lf 3211535))) (node (node (lf 14966595743) (lf 1035953267949748324) (lf 14966595743) (lf 14966595743)) (node (lf 9445602264933595545760) (lf 9150566961834990714964) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6241853521) (lf 7305658332095684329492) (lf 6241853521) (lf 6241853521)) (lf 3506497))) (node (node (node (lf 900799099506311300) (lf 3383707) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 32438747504683) (lf 918836583665713204) (lf 32438747504683) (lf 32438747504683)) (node (lf 57729259970569) (lf 134702523744288) (lf 57729259970569) (lf 57729259970569)) (node (lf 1648378493358686254) (lf 87967910199328) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1204243) (lf 900819990092513334) (lf 1204243) (lf 1204243)) (node (lf 11879702701) (lf 918834387998048310) (lf 11879702701) (lf 11879702701)) (node (lf 16040714439) (lf 7969660047360073564168) (lf 16040714439) (lf 16040714439)) (node (lf 9445854497302812229816) (lf 891806191687614506) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 972878685320413320) (lf 954873081225707592) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 855787295844155546) (lf 8486457142587358347328) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1777865) (lf 972852293282758664) (lf 1777865) (lf 1777865)) (lf 3162395)) (node (node (lf 12953329809) (lf 136348771008632) (lf 12953329809) (lf 12953329809)) (node (lf 15235375299) (lf 1117018060370149476) (lf 15235375299) (lf 15235375299)) (node (lf 15369789603) (lf 7010456384819777716246) (lf 15369789603) (lf 15369789603)) (lf 3244363))))) (node (node (node (node (node (lf 286725) (lf 3178833) (lf 286725) (lf 286725)) (node (lf 2886000675) (lf 954857684640104492) (lf 2886000675) (lf 2886000675)) (node (lf 55531042021443) (lf 1103464381204840456) (lf 55531042021443) (lf 55531042021443)) (node (lf 1859747) (lf 738672809240461334) (lf 1859747) (lf 1859747))) (node (node (lf 614411) (lf 109960223064075) (lf 614411) (lf 614411)) (node (lf 10994520702000933650442) (lf 102263037575220) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 99135754527523827993837576) (lf 134700912672800) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16040911023) (lf 7969741127546529169444) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570256915) (lf 954863185621057590) (lf 5570256915) (lf 5570256915)) (node (lf 12953460881) (lf 954863185017077814) (lf 12953460881) (lf 12953460881)) (node (lf 5436416017) (lf 675614716265152520) (lf 5436416017) (lf 5436416017)) (node (lf 1007675) (lf 972870984980430890) (lf 1007675) (lf 1007675))) (node (node (lf 10404368998033136959498) (lf 1035937874518523976) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1548475) (lf 9150566950839874437184) (lf 1548475) (lf 1548475)) (node (lf 52232909905947) (lf 5903624713299868942348) (lf 52232909905947) (lf 52232909905947)) (lf 3326235))) (node (node (node (lf 1335431) (lf 3277151) (lf 1335431) (lf 1335431)) (node (lf 29140078338083) (lf 7822257251347178405932) (lf 29140078338083) (lf 29140078338083)) (node (lf 125907840344261) (lf 1103512759717183496) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892455) (lf 909809595080851478) (lf 1892455) (lf 1892455))) (node (node (lf 11610988677) (lf 981879282806915079) (lf 11610988677) (lf 11610988677)) (node (lf 26941055082509) (lf 1117004865827602484) (lf 26941055082509) (lf 26941055082509)) (node (lf 120410416455883) (lf 909818392046288934) (lf 120410416455883) (lf 120410416455883)) (node (lf 811091) (lf 90166933454884) (lf 811091) (lf 811091))) (node (node (lf 1220741) (lf 864793392365174842) (lf 1220741) (lf 1220741)) (node (lf 1387172460461703188) (lf 8486367067296275890234) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1744981) (lf 7010501413119470108680) (lf 1744981) (lf 1744981)) (node (lf 14093884496544902398014) (lf 104465953521726) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12684894363) (lf 1035940073541779532) (lf 12684894363) (lf 12684894363)) (node (lf 106115691405471) (lf 8486457146985404858440) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810525) (lf 675616916899020812) (lf 1810525) (lf 1810525)) (lf 3326251))) (node (node (node (lf 4630618117) (lf 3285391) (lf 4630618117) (lf 4630618117)) (node (lf 6912663591) (lf 9150485875051465343020) (lf 6912663591) (lf 6912663591)) (node (lf 56630151012419) (lf 1103469879568367636) (lf 56630151012419) (lf 56630151012419)) (node (lf 1108016365720846502) (lf 972878684917268506) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1433739) (lf 102263909990452) (lf 1433739) (lf 1433739)) (node (lf 1433647) (lf 136347898544180) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 134705074077790) (lf 44535388872717) (lf 44535388872717)) (node (lf 991349) (lf 101166210482214) (lf 991349) (lf 991349))) (node (node (lf 12282159251) (lf 1116994971229945914) (lf 12282159251) (lf 12282159251)) (node (lf 105015642742935) (lf 9150539925943575281722) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564352199) (lf 7453250292487068925960) (lf 14564352199) (lf 14564352199)) (node (lf 3211529) (lf 909831585313407038) (lf 3211529) (lf 3211529))) (node (node (lf 4228128799) (lf 116557293273172) (lf 4228128799) (lf 4228128799)) (node (lf 106115691421873) (lf 8412697194487219961932) (lf 106115691421873) (lf 106115691421873)) (node (lf 8523604047) (lf 891789699013197836) (lf 8523604047) (lf 8523604047)) (lf 3440955))) (node (node (node (lf 188423) (lf 3539321) (lf 188423) (lf 188423)) (node (lf 7046832167) (lf 8486529189186280128556) (lf 7046832167) (lf 7046832167)) (node (lf 48933703852103) (lf 1103469879971020826) (lf 48933703852103) (lf 48933703852103)) (node (lf 15973761226) (lf 7010528447911373914144) (lf 15973761226) (lf 15973761226))) (node (node (lf 5435957257) (lf 126450682724363) (lf 5435957257) (lf 5435957257)) (node (lf 12819226795) (lf 7527172402059630149686) (lf 12819226795) (lf 12819226795)) (node (lf 6376005711) (lf 118755511042136) (lf 6376005711) (lf 6376005711)) (node (lf 16712130743) (lf 8781559997477323096102) (lf 16712130743) (lf 16712130743))) (node (node (lf 14563844233) (lf 1026926277485690944) (lf 14563844233) (lf 14563844233)) (node (lf 32439015923739) (lf 8486403099391829803072) (lf 32439015923739) (lf 32439015923739)) (node (lf 1108007568620961942) (lf 891787498379329544) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3178773) (lf 118754235842640) (lf 3178773) (lf 3178773))) (node (node (lf 14966579351) (lf 125353386295396) (lf 14966579351) (lf 14966579351)) (node (lf 5033730115) (lf 9150621005030519259220) (lf 5033730115) (lf 5033730115)) (node (lf 1585318752055590944) (lf 909828289731313684) (lf 1585318752055590944) (lf 1585318752055590944)) (lf 3227973)))) (node (node (node (node (lf 286731) (lf 3375445) (lf 286731) (lf 286731)) (node (lf 11476967587) (lf 94566456131628) (lf 11476967587) (lf 11476967587)) (node (lf 55531042086981) (lf 1103473177297993736) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731139018789) (lf 765694407004733462) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1663115) (lf 94567328546860) (lf 1663115) (lf 1663115)) (node (lf 12550774955) (lf 1026926274868150324) (lf 12550774955) (lf 12550774955)) (node (lf 119310502109321) (lf 101166076616740) (lf 119310502109321) (lf 119310502109321)) (node (lf 2097390) (lf 828759099465662500) (lf 2097390) (lf 2097390))) (node (node (lf 10403111059) (lf 981884783653765174) (lf 10403111059) (lf 10403111059)) (node (lf 3959857203) (lf 981884782781349942) (lf 3959857203) (lf 3959857203)) (node (lf 5704933443) (lf 7305604282303086018568) (lf 5704933443) (lf 5704933443)) (node (lf 893021) (lf 101166881767472) (lf 893021) (lf 893021))) (node (node (lf 10671579283) (lf 1117002668079775816) (lf 10671579283) (lf 10671579283)) (node (lf 1564735) (lf 1026926276613275712) (lf 1564735) (lf 1564735)) (node (lf 104576584825608357357895706) (lf 6493920523659648335884) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3277089))) (node (node (node (lf 1597579) (lf 3440993) (lf 1597579) (lf 1597579)) (node (lf 6778429477) (lf 837764097147093036) (lf 6778429477) (lf 6778429477)) (node (lf 125907571875973) (lf 1103469879031496716) (lf 125907571875973) (lf 125907571875973)) (node (lf 57731273252903) (lf 7231862351899992031258) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7527046280383705464964) (lf 1026915282100977708) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11068532859376786292748) (lf 1035944469373550644) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14698520779) (lf 1103503965637296166) (lf 14698520779) (lf 14698520779)) (node (lf 2023669) (lf 999889284209819684) (lf 2023669) (lf 2023669))) (node (node (lf 1237015) (lf 918836583665713163) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 7822320309438543102010) (lf 34638307581975) (lf 34638307581975)) (node (lf 102762974726248130400632900) (lf 738665112659066888) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2105537) (lf 108864000032838) (lf 2105537) (lf 2105537))) (node (node (lf 10805747853) (lf 1117004867103031372) (lf 10805747853) (lf 10805747853)) (node (lf 105015911309471) (lf 9150566955237920948296) (lf 105015911309471) (lf 105015911309471)) (node (lf 761941) (lf 828752500785184780) (lf 761941) (lf 761941)) (lf 3375413))) (node (node (node (lf 10000343173) (lf 3359091) (lf 10000343173) (lf 10000343173)) (node (lf 100617059360931) (lf 8412634126500250615852) (lf 100617059360931) (lf 100617059360931)) (node (lf 12027736546106338197510) (lf 134702523645972) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7047274597) (lf 891797395594592282) (lf 7047274597) (lf 7047274597))) (node (node (lf 1695879) (lf 112159246352436) (lf 1695879) (lf 1695879)) (node (lf 7449485359) (lf 8043618185729653817398) (lf 7449485359) (lf 7449485359)) (node (lf 100344827939109294114897932) (lf 134702925938750) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2040053) (lf 1071957877524906022) (lf 2040053) (lf 2040053))) (node (node (lf 12416376981) (lf 102263037575179) (lf 12416376981) (lf 12416376981)) (node (lf 9076653869361651925142) (lf 9150566947541339553850) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967054487) (lf 792708308187611144) (lf 14967054487) (lf 14967054487)) (node (lf 3178765) (lf 909834882237677636) (lf 3178765) (lf 3178765))) (node (node (lf 6375596059) (lf 1035947767908483083) (lf 6375596059) (lf 6375596059)) (node (lf 106115691323553) (lf 8486529206778466173004) (lf 106115691323553) (lf 106115691323553)) (node (lf 14967070879) (lf 972854492306014220) (lf 14967070879) (lf 14967070879)) (lf 3211583))) (node (node (node (lf 1237127) (lf 3391869) (lf 1237127) (lf 1237127)) (node (lf 7046733833) (lf 1116987274044571692) (lf 7046733833) (lf 7046733833)) (node (lf 48933166964745) (lf 765696607303057434) (lf 48933166964745) (lf 48933166964745)) (node (lf 130857051963562) (lf 101165808025632) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 9731940489) (lf 136348770959412) (lf 9731940489) (lf 9731940489)) (node (lf 16040583343) (lf 9150485880549023481910) (lf 16040583343) (lf 16040583343)) (node (lf 6375989319) (lf 630578719991365640) (lf 6375989319) (lf 6375989319)) (node (lf 2039929) (lf 7453277332776530870314) (lf 2039929) (lf 2039929))) (node (node (lf 14564139169) (lf 1116998269764829248) (lf 14564139169) (lf 14564139169)) (node (lf 11585104749883086422042) (lf 8043699256020504772672) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 8120901717) (lf 909801896888844296) (lf 8120901717) (lf 8120901717)) (lf 3326229)) (node (node (lf 4362346513) (lf 1117019159478976523) (lf 4362346513) (lf 4362346513)) (node (lf 13356277955) (lf 9150612001129799385178) (lf 13356277955) (lf 13356277955)) (node (lf 6913040483) (lf 891794097059708948) (lf 6913040483) (lf 6913040483)) (lf 3227975)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490133) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 7527091331768779194412) (lf 12013854883) (lf 12013854883)) (node (lf 97926681115943860034904068) (lf 1103489669972656136) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 107598678058756990325784612) (lf 909828289865531414) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 9887652990688889487364) (lf 837764098019508268) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 6862972516324592599178) (lf 954873077803057204) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 118760746303624) (lf 1103492970386636836) (lf 118760746303624) (lf 118760746303624)) (node (lf 2097328) (lf 882806693040783396) (lf 2097328) (lf 2097328))) (node (node (lf 1220629) (lf 1035927978913873974) (lf 1220629) (lf 1220629)) (node (lf 3959840803) (lf 9150620988537844842550) (lf 3959840803) (lf 3959840803)) (node (lf 14698586323) (lf 6125039683181291503624) (lf 14698586323) (lf 14698586323)) (node (lf 2105533) (lf 7969903263730184568880) (lf 2105533) (lf 2105533))) (node (node (lf 14698111123) (lf 954875280248963148) (lf 14698111123) (lf 14698111123)) (node (lf 34638576148527) (lf 7822338331533634011208) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610245066955) (lf 7305577262904345001996) (lf 122610245066955) (lf 122610245066955)) (lf 3309863))) (node (node (node (lf 7158066364012550996100) (lf 3391845) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125905692565637) (lf 8043645201829859950636) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377182341) (lf 1103489670241091596) (lf 125908377182341) (lf 125908377182341)) (node (lf 108203214755541699262988326) (lf 7010510430214329516058) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 647215) (lf 1035922481624170540) (lf 647215) (lf 647215)) (node (lf 97318390292621) (lf 1035947767908483124) (lf 97318390292621) (lf 97318390292621)) (node (lf 8043708269824413548682) (lf 134701986414640) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023651) (lf 8191120071929467584550) (lf 2023651) (lf 2023651))) (node (node (lf 1252030385236402182) (lf 981886979388424203) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 11437512780695877238806) (lf 900822188511789114) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 121510599237829) (lf 7010510420318724866056) (lf 121510599237829) (lf 121510599237829)) (node (lf 3260675) (lf 999910180299456586) (lf 3260675) (lf 3260675))) (node (node (lf 990879889287708812) (lf 1026937269984591883) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 864796144299262110) (lf 1026930674659786824) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 14832853197) (lf 8191120057635816423436) (lf 14832853197) (lf 14832853197)) (lf 3506485))) (node (node (node (lf 11074117765) (lf 3539315) (lf 11074117765) (lf 11074117765)) (node (lf 1035923583015338118) (lf 8043735273822407524396) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15503794375) (lf 134700107366420) (lf 15503794375) (lf 15503794375)) (node (lf 66527500738633) (lf 972862188887408666) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7600842271574581133446) (lf 116553870114827) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228243495) (lf 7379562420672666271798) (lf 4228243495) (lf 4228243495)) (node (lf 120960038027460) (lf 134703462613062) (lf 120960038027460) (lf 120960038027460)) (node (lf 8523817079) (lf 882796791798988838) (lf 8523817079) (lf 8523817079))) (node (node (lf 14563942551) (lf 918839886428602432) (lf 14563942551) (lf 14563942551)) (node (lf 12953526455) (lf 1026922978078392378) (lf 12953526455) (lf 12953526455)) (node (lf 16577716423) (lf 101164197412872) (lf 16577716423) (lf 16577716423)) (node (lf 3293453) (lf 108858631127110) (lf 3293453) (lf 3293453))) (node (node (lf 10805829787) (lf 119856096591962) (lf 10805829787) (lf 10805829787)) (node (lf 106115288670369) (lf 1035940072937799756) (lf 106115288670369) (lf 106115288670369)) (node (lf 6376071249) (lf 693635713455046676) (lf 6376071249) (lf 6376071249)) (lf 3375425))) (node (node (node (lf 9740205138888510980100) (lf 3506557) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1333122667527847944) (lf 1026920777309929524) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 44535120437257) (lf 1103500666297057306) (lf 44535120437257) (lf 44535120437257)) (node (lf 1957999) (lf 891800694129475616) (lf 1957999) (lf 1957999))) (node (node (lf 11879456905) (lf 837769590141796363) (lf 11879456905) (lf 11879456905)) (node (lf 35737416605713) (lf 8412634131997808754742) (lf 35737416605713) (lf 35737416605713)) (node (lf 14966972619) (lf 7305577260705321746440) (lf 14966972619) (lf 14966972619)) (node (lf 1693419988130267224) (lf 101166479114282) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 972878685320429716) (lf 105561572507659) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 102816351084699) (lf 918839885556187200) (lf 102816351084699) (lf 102816351084699)) (node (lf 16711885013) (lf 972852292208951304) (lf 16711885013) (lf 16711885013)) (lf 3277079)) (node (node (lf 12953329823) (lf 126453166358630) (lf 12953329823) (lf 12953329823)) (node (lf 13624729795) (lf 1117012562812010586) (lf 13624729795) (lf 13624729795)) (node (lf 15504023779) (lf 8781559987581718446100) (lf 15504023779) (lf 15504023779)) (lf 3457353)))) (node (node (node (node (lf 1335429) (lf 3440987) (lf 1335429) (lf 1335429)) (node (lf 8338730055520019054755) (lf 819749698637578284) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747289283) (lf 134699301863432) (lf 117111747289283) (lf 117111747289283)) (node (lf 134155788370116) (lf 891795196571336726) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 112709673787525) (lf 918828891312324652) (lf 112709673787525) (lf 112709673787525)) (node (lf 59926672416811) (lf 109959619084340) (lf 59926672416811) (lf 59926672416811)) (node (lf 50032947060803) (lf 134701181108260) (lf 50032947060803) (lf 50032947060803)) (node (lf 974899) (lf 7969849213937586257956) (lf 974899) (lf 974899))) (node (node (lf 1243039678052057092) (lf 1116992772475125814) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12282388627) (lf 7527136375461634375738) (lf 12282388627) (lf 12282388627)) (node (lf 1728707) (lf 720650714149552136) (lf 1728707) (lf 1728707)) (node (lf 140753864720572) (lf 891817192172601406) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 120409073868947) (lf 981896878281670732) (lf 120409073868947) (lf 120409073868947)) (node (lf 96111964126363120197550110) (lf 9150503904843137646664) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 999920078253867162) (lf 8191020978444014092300) (lf 999920078253867162) (lf 999920078253867162)) (lf 3195179))) (node (node (node (lf 2483101701) (lf 3539301) (lf 2483101701) (lf 2483101701)) (node (lf 125355399856260) (lf 7527172396562072010796) (lf 125355399856260) (lf 125355399856260)) (node (lf 8412670170696942895236) (lf 1103503963892465676) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 135805726941351) (lf 7453250302382673575962) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1302673) (lf 100064618266676) (lf 1302673) (lf 1302673)) (node (lf 846773498580123812) (lf 1117018059967332404) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 44535388921869) (lf 134703731900490) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859763) (lf 855785095410728998) (lf 1859763) (lf 1859763))) (node (node (lf 1237139) (lf 1035930177937129530) (lf 1237139) (lf 1237139)) (node (lf 105015777091735) (lf 9150503897146556252218) (lf 105015777091735) (lf 105015777091735)) (node (lf 9002984002601856041108) (lf 8191102041038283653128) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3514795) (lf 118759604682840) (lf 3514795) (lf 3514795))) (node (node (lf 990895282853150860) (lf 1117009264881107028) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 35738356162593) (lf 8412670172889455689804) (lf 35738356162593) (lf 35738356162593)) (node (lf 1810637) (lf 909828289194442764) (lf 1810637) (lf 1810637)) (lf 3424567))) (node (node (node (lf 13221798021) (lf 3424633) (lf 13221798021) (lf 13221798021)) (node (lf 3288653861) (lf 954857687458938924) (lf 3288653861) (lf 3288653861)) (node (lf 1646665) (lf 1103473178237517846) (lf 1646665) (lf 1646665)) (node (lf 16040878283) (lf 828753601639006240) (lf 16040878283) (lf 16040878283))) (node (node (lf 3288473613) (lf 125353386082356) (lf 3288473613) (lf 3288473613)) (node (lf 11879702695) (lf 8412580088802280210486) (lf 11879702695) (lf 11879702695)) (node (lf 120960037978252) (lf 134705073340496) (lf 120960037978252) (lf 120960037978252)) (node (lf 8523800631) (lf 909818389563260966) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805747849) (lf 981890277923356683) (lf 10805747849) (lf 10805747849)) (node (lf 136352328261814) (lf 7527172407557188288576) (lf 136352328261814) (lf 136352328261814)) (node (lf 1108007568621060294) (lf 7305793433487435923464) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3244303) (lf 111057654382666) (lf 3244303) (lf 3244303))) (node (node (lf 10671579287) (lf 1117018060974129252) (lf 10671579287) (lf 10671579287)) (node (lf 9445602264933595480224) (lf 981901275455766612) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 6241853473) (lf 7453232284685629177876) (lf 6241853473) (lf 6241853473)) (lf 3522881))) (node (node (node (lf 1138699) (lf 3408255) (lf 1138699) (lf 1138699)) (node (lf 32438613270563) (lf 954865381221548084) (lf 32438613270563) (lf 32438613270563)) (node (lf 57730333810761) (lf 1103486373048336416) (lf 57730333810761) (lf 57730333810761)) (node (lf 1958119) (lf 6494001601647080685604) (lf 1958119) (lf 1958119))) (node (node (lf 1543675923) (lf 918834384642424839) (lf 1543675923) (lf 1543675923)) (node (lf 12953460911) (lf 8043735279319965663286) (lf 12953460911) (lf 12953460911)) (node (lf 16040845519) (lf 8191020976244990836744) (lf 16040845519) (lf 16040845519)) (node (lf 1121531563521802424) (lf 909820588586516522) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1269787) (lf 954873081494143048) (lf 1269787) (lf 1269787)) (node (lf 846779546229620890) (lf 9150539929242110165056) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 2040025) (lf 8781623031379431981064) (lf 2040025) (lf 2040025)) (lf 3195163)) (node (node (lf 12953329809) (lf 819749693805723692) (lf 12953329809) (lf 12953329809)) (node (lf 8338874188302428700867) (lf 1117019159881777254) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892579) (lf 7453178242589612261398) (lf 1892579) (lf 1892579)) (lf 3342667))))))
set_option maxRecDepth 524288 in
private def p34847 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43be1328d52a1db3b141978e168fff1f543ff477d90d21df2875c0ff026143a61178f88a1cf076406b50e5806a1102871c20d047d438609e8114a1bf115c2b2476180da014403e40b98ec202e286ec101030942b603490aca17b05c42b2476d908e1db23afc065017201943af88590eea42f409850db877e07c2812c3e9204943660428734900f1fac3a2475b8172201c3ad41898106062286bc7ed0ff721ac3fd50d5811a0b7406b50d3860a035a868c0d7011206ea867c07105be035a866c1cd010604141978734a19712e428450c98076026a862c4e300ca0fa486250c780ca4316235844aa1870284162480790d2201c28450c180ca11ac22650bf857a40d23b2c765017104ce0328132a17b0cb412a50bb850e004c0c250b98eb602e2428c87110a21ab21cfc365073d42de032804108fa01da85ac0ad058542ce03281368fa3211c3e850b1877a42be14c8308a15b04140e5808506ca0cbc0c29091215740e43c05021802e02e48108730a15320a43d250a3839a020c85147e790b21f9a853c1a1047e429610782c08feb1f543fa50a3873e06143e988290f09428602b82b9213f083c11c475d8eba02e2811c3650172408c0c2509d85c61a3a84dd07b0789426607983088f1b1e340f8509786060b02818c20d2061425603280db012e01dc849c7490ea54246082813085030d94140508f8afa05d2809c0712025423617083b6a0d71b1c835508b85ea0f12844c3930781421e43f87c590e21f12842c8470f45420e40687d50eb1420604b907f8f4a20a43ab507d81e60af4184507b90be1f6a83cc057037941de16f8254a0eb1bcc839c71110ba21c4437479b909a1e6a838c04d037d41be0fd83dc8e7f1cfc40b501385be404a836cfc10bc941ae36b86f2a0d30a0c3cbc7970f41419e43f881d90e22072832c6db0de60ccc13383c0a0c740e43d0506185e63fd633b86908f873fd43e1485f90c2217a3b1c763017120464388810a0bf1b341878326a0bb0f047fdcffb0f85416e1878324a0b307841dd50578c9a3e2282ac31507320daa43dc87d10f6400a3b4c76910d61d1a829c4ff0ba141461068238a0931b341879048a09f01a43b08795017219e4126504d850602e4810879e8f3b21a43ce479390b21e4a3a4c8590e91412e03381328e6b019c39a5049864a08641b5504790fa1f0a3a8c0d307751d0e43587508e4f1d0c39350458d8e1d0c801504390d61e7a820c1c3017202643ad88690e9d40fe026804f037940f63af80b88fdf21643f7503b87d2113a81bd037017140e642c8774a06f1dd442c875e8e6b02e43af81398e6a1dd409c503580ae08e2819c8690ee1406e033901aa0630bac038833d04a940be4238782a05b0ef40f8502b839604c2814c2eb06a1409e435877e8fd721a43f5502581721d7c39a87ef0891408e3bf902190d61d7280fc3cf076d405e1de84e103e202e480b8788a03b02fc184501b820a406605c875f0f2f1cd43ba81328eef1ddc42387948e731dc44348744848721ac3b4423b8e721e5a0d0c23b003e090a087c08b021e068280bc8690eb5405603882eb2027083412a501180e20bac1068256a01f1b5c3928f7d0de1403601a8238a0171c943a1c87b0e8621b643687109eff022c0d043b58dae3dfa1d9c3b501a20eca7f1c6ed06ae051418e834e8f831b4c21285bb0a751d063a087c084333f8c3e14217842e08643614fcb871616fc7e5473f8e7e2192804c14506a1401e05184dea00b100426f46518db2194437850038dae3f9a7ebcfd70f85400642e87b190e21ec239ec85f0e7a1f6c1e04fed85e60f022f3c7110bce3fb443746f98d9e1cac37c4fff8d9e0d6c39586fc9ffb3e8c01b4ffb8e861f5a7fcc05704793fde36f87269feb1d0c3eb83c29fe70f0c19a8ff18fae1eee43e87ba9fdf178c4088fed90e220b27f5c1f9025206e27f4c6d30a2a15e42de81290a793f9e38187268f671ecc1e1873d0fb53f9643d8fe390fa1eba7f0c5bd0e3d3f7e1938fa58e223e943d946f58d8e1bd27eec5b70e3d214e42986ac902721844094fdb901e206e43e881a9fb3206c7ebc87d10b53f5607c83089fa71b3c37c4fd18e7a1efc19a4fcf90c21eca7e6c30705fe035a7e5c1fd014606ea7c8c6b11f213f261c5871e9f8f0b9c14b4fc58b6e12bc26b4fc38bc63f0642f8861105d3efe368861e9f7b1b7c1ca83329f770074019843a9f730844107837e8acf0fdc2b3446d88da35dc2348d6888db3ecc6bc846d1acd3ede1c2837e9f6b1b9437f4fb388fe119c6b64fb180e61ba422e40018012001400084e508ce11240998faf8fe23eb642387769f57032406780369f531b2430d8fa78e2220e47d2c86110e53e8e10882130d853e8637286f89f3f1a3c34b82e31f3b13fc06b4f9b8b8a179a380c6cf0e013e6603680f700f9159e04784f5096d15862b386b90ac13e5e38883c110de21c43ec4f95871a1c7a7c9c6b31f230e2c7c7c5bf0e3d3e362c58711103621f44364f8b842a0a5a7c4c6c70de618547c3c85d106f21c441b4f85855a1c443d6884d10e93e0e2d4858c9f03043408981b89eff1bcc3928f7d90b63dee43e887a9ef31af435c86490c8a0bb412a4f778d8e19742b986f69eeb1b1c36d86f49ee7146428d80369ee31b1c37a869f06493dbe383831507220da27b6c21505ca0972378c6c70de1) (ReplayFast.packedGroup 6 0xfd41f986c2a0b7411430fc61f1a75415617783b8a09f40cc82550498f761eba822c16b1d89410643788310bc52016402886ea0771d0c04b47958f2a3eb40984f1984d23c62807c6ed06a90d4e080877e86970d2c35d83529fef00ec04b475f80e21d7a17cc1c305f11e5e0e987969f6b073c80d4e0d85a63832393c7030e4d3ece16c904e9f430374820477f85a61dfa140c08505013e0e16b90cc9d3b13b481d487d8e06411243cc08121290ed638183b490ef1b3c7d048758d9e3ed2439c1c521d504ce0e2813290e31394863486b81024322434c70720912186383905490b3016c11c48578e06403a429c7031fed21362408fb280ef019403b458f8e0a163a2c5c7050b15185e36486168c331b2430c41858106061204dc08101350a0e0428282830f020c0c3418d81060632225c06b0895025e04080968947021c251444980d61122227c06b089d1136035844c849b01a4126413580ce04d209bc067026d04c603381308943021c25040998102026204ec08101390ca63668328864f1b34193432b8d9a0caa29ac6cb0a6914ce36585328a631b2c29843258d9a0c92143c085050d129604384a48de71b1c37947238e061c8a1b4c70706d1164638285908b1b1c142c6484b8e0a3e0a1b7c70706dd0db6383836c86d71c1c1b546f78d8e1bda297c6cb0a5d1c9638187248e531c0c3944285810a0a120c5c0830315186e364861a8c271b2430946158d921852424c6cf1d39211e43088529087218442147bf90c21efa41cc861107120ce4388856900321c440047a990e21ea2399c8590e651dae42c876a8ff321a485c47e190d21fe23efc7e10fbd1f363f087cc8f731f843dc4831906620c2411c8331045205e4198816900b20cc40243ed909a0fb2422c84d1089200e42688028fef21343fb483b909a20ea39dc87d0e75210643e88408fab1f54425482b8faa20aa406c7d510191fa63ea87e8905320a44244827908e209a3c7c8470f1d1cc643587308e2321e4388486f90ee1c4242bc86f0e21215643a8710909f21cc38846ad90ae1ab23f1c8550d591cee42786ac87db1f8c1f640178e76005a39bc737002d1cce39980168e631cc400b502b820a019c8154feb8b7a3faa3e7c1c30f9d3f1e03890769f331b3482d4f8b811a3f1a25bc08f096d02be04480ae8c431b44310425580e2095212ec07104b90966038825884af01c412b425b80e2096a14bc08d052d3db60468f8a8a7b1b4c29e445d80e61172312c6d10c49188e36886228a871b4c2a1453f8da614fa29dc6d30a751506369854080fb01b403e46fb8d9e1bea37fc6cf0dfd1bf636786fc9e231b8c37c4eef80a23e62721c0711ed906de03684e101ae0bbc77384e91dbd04e609c81b71da63c448808de382b23c823d2c29904711dc60428db51bbe0a740808770836f04e40db8e431d763bbc04181cd06ca0b5c10382870f4a20a43c28f0b0f9e053c6f147cf810643720dbc1b70f9e42ee8828eb4a0d3181401b47ad909a1eb23e7c1b702721f3c85d9069214709946885069a14641a40a790f0a1770b3469d8e3b1cc203940e68365077e0be2851c2cd040e04043bf506984ca33e217cc2f903e11f3e0db81390f9e05548774ef987120afa3e7c13902aa3b1230fc2711dc906de09c81b71c863aec77782d7040e1dfc080814d1bc506de09c861f0f9e3be20dac1b70e3a06d277cc1591de53a762bd8fa09c23099c72a4e0d810a0d9414387a510521d5c3bf8005012d1f3e3e78ccb82b239123e7c207059a1dfc080878b82b205346f3477f810a07341b290fb0309187e0ac8ec485f302143c7878b108e21ac3d1877f217504e609c82f91da63c447258ef91c360b2c04182070f0639c4074861f1b8a0a7414187a510521d5c04b80431bd21e360b28f208c3f392c08281cb01061e3402680ef0112332c14c829b015e3a743b08239034217f4213861e8f1b081c165806920d11e0e0b58f2085f30be47218ebb1dde42b47084771850a1e94414878503090be63c182f91c7e38340e690910ee221a43c487751cd203a486d477582d63bca17cc2f91bfe0e7c3ba80e91c551dd619781d1073e38ac1df878d10b23914034877521d61e7e0b28dd4873f05ac72242f9840e021416681cd06ca0a1c3d0879f10b221ac3ba878b0f9e428c07490ed065e0be41cf50ed9c2e05ac70150a3839a424470b816b21b6380a848c1cd00d20cbc84847839d6a38ec70581cd0f0642040748e611c1604141b28085059a0a1417b90a302d643b2840c105206b019c3cb47839d6a382c0828067039a0d9404281850f021dfc42c886b0eea1e2c84890ed02d6436c7304139a20604e48408ebb1d6a38ec705808506ca0734082818506ca02141668783108e1e8c14382850402081414c90351d054206879910721f904e6881813921e63aec75a8d3b1c7636d4166808506ca039401d829d21020a1209cd0ff2206020c0e691071d763ad469d8e0b1b6a0b341b28065020a0a7409c8284a20f0734041806905ae441c7778e1106ca081c0828287027304e43d0510785ae01a40e68083220a0d9410382870f4221643ba826521223412882c2651a8d440e7698f11220309946ad50ff9c7643f668882651c8543ee8428286a1f30e141be50f78ba243d628e85a2a10b42143c150f3865e38441328d048fa720a43e950f19e16)) (q (ReplayFast.packedGroup 6 0xe7c715811d1c62013415e90fb015d0476197836705a2081c0348873009203fc3b982432086047411582828b87332c6ff43679baa06260b28e44820f187c1688207010a01a400585c30f06329c1b38c1b183a356c1b2877f1c1a41141438005020e0a943a787a3208602642d8902f0eba21b4876818886cf0bcc3c58de306cd1e362d4884e86cf0b4478c8ca7040e386c082910906ce1e3470d81051ce2329c6f48043209d1e0e10387831ab60d4c8568cf9029634126b8c2e306111e0e3c1820706a642b40a9815f1ba1170e30f82d1040e0214034800b1b6a329c6e28d5b19da0d948568089050e34143d1904300de40bc3ae818909c2170c6b881e70ab2035c6b282e309e235d26e2c61f040e371430f800b0f16378c3c5878d0f16386c168820700d204140268ca71bbe40d41418299015e43bc1844ddf994e013403e845f010a0b8c7a4908105060a6405784b91e8a13a43ad478b840e1dfc85681010f1637440b28e169b6b187c1038db51ab633b43bf8101221536d630f82071b6a37166e2877f215a04046d2814d1b3136d60b5861f035e34ee79082070efe04046f34cab89ce3cca654c06f21cd329e0e681c31ce1187e71d8eb50c3e34ec6548db51d06398485781c301b600ec6558ca71bbe1d143a3877d0e86025c04c82a504fa16c40c2818910da041c40d8edf0bb6162a857ce3b0c3e34ec6548db51d0639840e180db007601940418edf21d601dc3a287470ff21d0c772c50101313a0e005861f195236d474183cf01f234ec17080db0076377c3a38743215e025a741c61f1a7632a46da80db00763ad471d8ed3208a1d146efc07721d63b7a654c61f1a7632a400580f31bbe0b847728e8300ae44126efce3b1d6a377c7308ed305a6187c69d80e306ca0be41de800b1dca3a0c785d07d05c619aa772c26f1dc9377e0058eb51c7606bc6ef8f0b1dc63b4a785c1011e161dfa88cc1e9076142fe2dd871ea08b0d94169877d0f3a382c00982869dc7076c1e782e103623b8a785c201040a42fc7414e0b86ca07340c2461f9c76002c30f90451cc2382c7624ee3876e0ee4770c31b06fd382e6da80dd01ee3ad47858ed307960b84184829902ca05c40ac8ddf1dc2382c02185d9012e3b8c0f487549e173c2c0b28dde9e1704041698365039a0d4c0c28201040a1e1474190a900a21e94142461f801638ec75a90451cc23b14785861f1da5445e1d380d6a21f013417080f7220b0af483e80af078e0f447c750db83d23aea866c5ff0cd91f062ba85150f811dc60f88771205543261f284489dcf1a0406b461f879603dc17083090532022483e816502e2056474182050c3e03ac76f461f9c16019c77080f700da020c2ec8ee303d23aec77382d50c3e0a0a785c36505a6070c02681651bbe04048848201040a3a0c15e823882730e34161400b8272002c78550a3a0ee10fa7cec5b30e213aee1778f9c9c7f17e43364e118ed61d4a005c00b0272443a6a6c14d1c2d04e670881391d7638fc86d8d4ca0ff1df40c34f198542433271fc16b1a991e7e01d80db20fd04e6708813900163c6488290a3059638fc6d582070f3e03a402190c8a20b09948825115861e0da2888cf9904320da2886c4c70131441688691051a8d4436888910d220a33b46828043029e33e2886d111040e07b4165910d1b4a444e0a781b4a223081c1659105020a070c0748ced053a0a0c88483611be544160b29104a21b03a4864510583da06d2864c29d20fd3c660058f191c5605ac8514f1980164434734816b220939ae8199106801738ec0058eb49c2338447358ebb1a9b3c646a6504fa09e1d9c3c4811d03e242ee19287b10fb20f02855c29921913c568258fad0e6d39ae7088e6b217537ce3d08df320720cb48154e6b9cd6384478a4f6587de10ea78bc03508793c5613282671ae539ae0058e3a9c23384478a816b02e239ac2f08f169c233844780ceff02d605c473485e11e0138467b28e111c753d961648085009a03bc03680890272002c8868069040e03a412f826702ca05c40ac861f05060a6405790fb1d45187e0e187a10f46410c81c902f0c3e1d727b0c52d023d3d7638b86969bef412c85581869be7070c3d1878f03e20ef41d9461f8386187c08081870b8637cc0f48f5d0bc23d826f9c4e101ae0bbc6f984e90bc23d926f9d04b1c41187e2708df109ce13a46f98df703d2187a3b8c32d0ee1443600582671cf64434887c2671e714436133826502d635ca884c185210a0a1a6eccdd92212380a885c1af19f14426080904aa20f072c881c105209544063ef8710a1ff13f406b50fd8086025a87dc7610472068410990f3884e3efa878c239042619b2877c5bf071606e282dcfa70c31187e17780d6801704e482d8e610c3e002c76241b7812e001c141400b836e05940054755820a070c3a9874f0eaa40e43be878f026206140f8832d06c21dc61de83b080170b240748db5053a43340e180851bbe1dc40808043012e1d4c3a7876b0efa1e7408f811d030e0a0c28685ab1f32002c3d787f921db206c2e1858a836f022407781b68d5b1d0435650eb89063b9286ec3ef087d436e0b281b4a19b0114102907f812e41fc14141b781d2070c164808502b2382c0338105036e4062864d035050506de0db81e91dc6139c76f50c78ea642e681c904aa12b1c443ef83c2a0ef) (q (ReplayFast.packedGroup 6 0x3076173837520b1201e04480f101ad1e8e00e82388f3f16fc7e5838b21a11e5e2db85a28f1f016c11f478b8f1e072c3c5478f8f1e37f40e98e4c8f1f07440e681d51c011e2e0e781cd1c391e260338e9d1f5e04c23c1c04300ce037404b88730eeb40cc3a747718da208fa3abc5ff0ccd187e0208465089617d6403807687db173428e859c873f038402384c7013506de3a19043036d0d9e0d8871e86a70e1c1bf42f98c0e41a2083c08505a6408a005c10700160be46a380e71dfd0be6005810705f239a40758efe85f31dd4005c10705f2039c728810705f2036c30f800b04d2372a005c10705f2039c071800b035e39e2005c10705f2038c30f800b06a609841348e7b05c20f3c3b84353820e0be4073861f040e3d141a98df085f3041c17c8d11073e38ac0758e5085f3041c06c861f00160be41f687570bea33b406e8d1b1aa6053c1b38d048beb05940af85f48eff145429d475787da1dfc0d787568eff059465f8f39221e098c74c45f59b7e037473643ed87da33e406c80b5016617d43abcd1b01d635ba2facd53079e0404170820702aa3414855830887db03641f685f51cda03ac79945f58796056410380b505c20364184829905061e8481c80b30bea03ac8818e208beb40e46ec42f985f2187c08380b50eae354c0a785f48eaf059479090ad1a990be630f8207020e1d5c3bf8d3b02b20be473880eb1e891dfe30f8d3b0c3e081c0b587579ab60d4c67c42f9840e42b417c45f5840e356c68283652122418c14343c785c203e41e7830883e314342c54107820e187c0f882691e0507c60838d471e023bca0c4c72f07b9041e30f800b020e06243ab82e105a2081c0f881c3039609841e385f51cda36fc07c83cf06120a643cf45f583e2070417083cb0efe17d419f83b88eff0f2c0f881c3039609841e382e101f20c2414c8155040e0b443cf8da4878f0f1c7718e6c878f0f2c170907d1c0a055472d41f185a2081c03483c704d23ce41c782f30efe02fc3c58dcb0f0600ec3c4879f00ee0a943a287470e961e743a1878f050e02640f887070a0216c466d8f968f170f2c17080850ec640f48549039050e0d843c583b1065a40ac71347898a063d7a3c1c0f91cf51dfe1e582e106120a643cf8dca87a301bc0f280d6878f03cc17082610efe0f1c1e883cb197e3a6415e80571f1e02ba3bfc2690ee341f47514189820e06243ab861e87ab0f5438f475784d239522e1c03b08ee131c03b8447a12602620c4c1070c3e09a40c481cd1e8d0626083861f04d23d1c005861f020e0984134818905a2081c042806906ca0a1c3d087a3208642a43a49039205e1d743ab9091088e170c705800500ee053c6df80990a0a3cca2e1cda5007601dc2818e20888f382c002810100ee366404c85051be10be61a98dd083133d1c168820706ca0a1c3d087a3207240bc8488e270312382c0808df505f20ef47858ea285f30d9417c814f1cd906267058101035e37d208ec68d0e3d041e30f800b020e047468885c30ee203dc03682e105a2081c0428069088e0c2414c828320861d74270839f0f06394c0f481890efd1e0e2738e508eff035c04481b48ee307141cf8e2a888f0f2c722411d85a2081c08e80bf01ee03e468d81c3088e34146a9814f0f1633e41b081012211111e0e182e105a2081c082910906c20edc1e58d52823b0b441038447023a34146a9814f0f1633e41b082870f4640bc3e781551a3504766a983cb020a072c17082d1040e0d9c68d910906c237cc08e8308888f111c048877f0ee205340da47718efe0b4410380690bea1e5c78c877103d2385c74c8eef1cda1e0c79a85d91e6d1e0e1688085091a3cdc79584ef1f691dc63bf8069040e0b442fa87971e3201b43c18e17003600b417082d1040e041488483611d3239b411c829905061e843d190390f1e1dc23c1c5f505c20b44103808500d2035c27087f90eba1e24821828705060d8414c8783061240b47014c1b8bf23efa3cbc2e1010a0f2c0b2830905320a0c82190a90eba1d5c04b809d008614046f8477f82d60f3c17082d1040e057c1848299050642a43ab90fd1bcd111e168820707da111c3bf8dad038605346cc810122120d846df878b83ca0b841e5833f07611dfe0f2806d05c20b44103808500d202240ac80d709c239b40e18763017242a43c781f121620a0a223c2d1040e01a42fa84471b4a36fc08282e107960c2414c82830f4240e4815832d22121dfc1b091191b91111e2fa84471c2e022403682e105a2081c042810522120d843c181e91e6e32ac7da478385a2021403480d709c240f481c902b065a39b406b90170761111e04485f505c20b44103808500d20f2c18481710532111c141477f820a1e5a2fac1c30396380a223d04300da1d7427080d703d242047018e230bb238921f6c15307d910161db83b9070e3b821f6c36702d6385a1b3c1db079e0b84168820703960414884836107620cb481587730612410c08ec2990505041e30f82d1040e0214034800b020e03dc07980f91a22356c6768ca71ade0d948848287208a0014821874f1dca1d72083c61f0016041c7258d110b8604746d5839f1c56071c63a8c7105a2081c0428069065e06246ea804310e603fc3b987791f5a1cdc3a18243208608ec05c81b70132047c12682a50b66101428785f5088e0fb442a411d8b86) (ReplayFast.packedGroup 6 0x331438b838d07160ec4380491f8112022c0aa91128e03023c044801b011a1c0448f897311760e447788dbd054243c474a4cc5818a42bc7f482a50e0e031c0478089011633140f681fb029605541d881bd0e2a169c2df8701135e247c4e189730d960e446de8f210786130c8804cc5a15e3fa4044808b036a06ec08b814f0e2a169c2df85b90e0226bc4e989c311de1434047808d20be1edc40b88c78a66103c71f89e2854b022404590af054a053c0a588c712961c0438a87170375231e152814b022e3fa449a88f90112022c36d88c70376169c2dc89390a1a15bc6ff48c7854a231c47c86db061a045c097838b064e249c3d787bb066a24c61ca8950854b42bc7f489350d9623e4044808d011606d40aa85af12621c5c1c688970e02252c2b78f751b823bd4662885d054a20ca498c089011606f438a85bf0b7224c449c870521621c044a550b18b5e1b2c04780890ade3dd46e08f3510ba130c41950af8112022c0a881570369211e42388809beb15bc2868df5109d42b6444852ea1571b1c378885d215320dc41986a10c291cb637286fd8afe1cb437e509190ce1bca840c2e5042a095a834d0b70e7204c2831c2df206d416602c80aea09f086c10e86c2a06f083412b503581f20f5c184502d8c621132811c2711d99406636e8724a02f03e47e5c1db01ad3d8607c8f4983ba035a7a3c2dd056a083c14b4f4587861f643ed87b110be3dc243dc87b10b53cde7c386f29e67114401b433980de0ce2795cf2b12f210344d04f2b881e10244c24f19897e12ec6ca4f0b8d8e3c0e8398f748beb17d4224433980e61582198c3310d3e0ce2780c03b097e026277fc58909413bce320825c9dcb0b841844ee38e860262770c0e709c63a0a76fc04b1ec13a8e04682e701ad3a763b5811e86cf06cc1b3476988f614b403b8769023d3a0e03390189cf7072c85c8781030939e602f80369ce30c041c480a5058126f627a89bc9cdb071481b81369cd307841ba82e7076120be1ba8f8a905b16bc2f1882d105e204442f85350a62118c34e86f09c033f3c3ed4de987460c6c1bc4dd587323dd47be8fe699b716fc05681be93eb0b841dd49ef8bde18524a0c72d0e3d0dbe4fa836f13de1cac4a044cd8ce213324fac36f0afe27ba4edc2e70771273e28b853a93531b3c4d449bd87ee1172221c0ad058910e621c8021088526a6395871e93130164269896b87e210ea4a0c36f10ee27ba45ac30d0f720c92444c81710dd132e2e285a90bc910962da85170a790dbe1b7885d13ea41ac265865913b50dbe40e84cb13b627d4041808706de1c3c33889a9084a16dc70044258f8a0dbc26589db0ce622d466d867113521c3c40e8889010e020421289cf1baa250438f80ad187125063e28cdb13ea020c042872f12d6239c6f4442593ea020c0438df286df1f1441b84cb13b6222404180851cd239b42d485b10b5e273c4d489bd095e14543cb854103321004212894113120dbc32b86a90c2539b64fa86c70e0620ca734c9f50d8e1c0c2d388329cc3204441b86131cb71a9c2974e558b66133620784cc9bd325046a9c39306d9132e26584011835239e2db80ad033206f2265c8891aa62174400881d099626f42d7856f102214bc35587b10bf21884110832511cd132e4fa8083010e020472a8de91be6273c2da8541080210ac2188989135214142654e558b4e16a42d889cf1352145c21885409aa7354c4c489f50dae15cc37a4e53828a394637685689c9b1bb41a74d5393ea1b5c6a9888913ea1b5c37a856f137a392e2158e458a2a14fa718c30d072a0cd21f9c6bd0c423efc02f83f3087538ae28a853c9113222409485af1379389621886229c471f1c7e7905e9c431bb40a2834e9c370a3c7db4e178b82167a6ffcdff0a6137563388dd49bfb17e43334dd5895e26a26dac38f06f5222609489bd0ade045c6ea8117111204a44de856f1c2e37f44e785e30b82386c42e87c5102214c43558db49c3b16dc257859c9b6b020c0428db49c1716e47054e1b93ea04a44de856f1bcd385e6fe851d139d383637681450af2158a705c1990b3d38162158fbe9113222409489bc9c071c5c3474e01939e37ce2e2858e9bd3020c043850b0a2e16444e74889822e15bc6fe89cf111220b44088535080237cc7e289a89113045c2b78dfd139e22246f44dff902e219437a4dfd8106021c638850d103e37d640985309113045c44489410ade27d436b8ddf010602143e288110a621aac1b748898b72176c0f6856f13ea1b5c1c381990376015444486f49be710042078c1b13b5222608b89f50dae222403f885d10b620447bd85311fce142c1c785a306f6042c19084b5006d37a62b7811713ea020c04285e50b8217144e7851d1bd221743e288110a621aac6dac5b906de36d42cf4de98ade27d46f3c6d70de9378e17383b69bbf217437a4dd98e5e1c7a6eac82d105e204442f85310d3a1bd26e8c12d0a8137262fe85fb006d37162b790050a5d36d60cc89409b5b06646d5c51d0b3d336e0418085070a336a6d2c2fd21a535d61c2871e98e316ac6384d5ba0f60f0a6a9c56b0de935361c783c29a8f0a3c3344d3b82d206e268dc7110d321bd2688c5f90c413416436830f208e0dba67cd0730de133b6147837899b725044738ccb861e0dba65fd0730de932ae40f8ca790be1bd2638c50d0b21)))) (q (q (ReplayFast.packedGroup 6 0x334065807100de0d2c37383510dfa0c6c1db5163872a214c8b0c3c122bf1f7c4424d4f84be353a66dc38d19b545762dc81990371456e2388e289db701cc038847104d23b6a691c2671a4545662388e7ca2af16e438f5155a1ce417a695ce8504d234aa8a9cee904c23a9a8a8c26504c23a3a8a7c2611af145360398071229717dc32451498b2a12da84bc71b212d451e3a587f108d611240048076a28b198c3328644a287044408581b8a2830c6c1c2837aa27f16e40df47e78fce1ff27d5cfab08b944f627e845ca2771a242ff8644a273134c89bc3f1096d44d60808186a267085c12a4f8f870e3e3a0c6c589031944c6168824ca25f0744098512d8b6e129c1f64df7839604146fb47d581de01f23d3c2830f4e1f5433e512b886e016c31151299ab61bda893c17f06d537a61c18de8a24b01c412b802d01ad448e42e88370c2544861c1871ea23f19d4264511d8a2a444e37686c29d3319c474c50ed8d520ca2751c1450dda36fc75150cd8d3a1a7c8764ea38a3a16744de85689d33102c32b86129d2f076c7514e8d8dae1bc2716c4af09b937d62fb8fbe92d718847df805f12d536be2fc82890cd1133e42a8803099d2546376855e926b1c5425484da925716a42e2858a918f0e3405682c0911f10742178036911719cc11682f505651e7e1ca83c2893f023c04690cc893b1b346fa427f848e3b3213ec5f70307115c32441819e42024a04ac84f1f9e0c92049c0932226252c36388f9112e127c152892b012a2174419870312a102562d785a9126a3f4449c40938f3e444c4638e97111e26bc7e889d31176222c047808900fe006c046802d011638fc4f188ef048208c47168daf1d323a340c08183012a024c13e827f0939223e2dd888e9d2f3a5c047808911a5446e39786909d2f231c3cf9113011e023471f89af138622ec017801b005a278c220823d081e08b474b5113918e1cb2858c08f01163bd62dc85a0921700b412a47e38fc6224e40b852e8f3f224c3cf88dd8b7a223e1c5911a8f3f1e7c44748d38b7e136a3cfc3150d8e1c1c06480c7018a008c044808b071607ec0dd81b50f3e169c2dc811711a60c9c3dc871111b319d446e488f8d8e1c1c044808b111e0e2c46c8ef5121616bc437881703f606ec0da85b9022e42c2887c6770e4922ae33f86909127231c44988d9115536fe2be85629157229436d838b1b7e143488e85b9115536fe2b785af011e022404586f510ba21944088831221e14c429781ed022e17ac0de85bf113e131c25d8dbe91b3022404585bd11b143c642e87b120bd23661c590f0918f0d7446388d91e42444a88ec08f0116142c28685a31155446e3698dd8a217023c046910aa2330c9c3dc88670de9444e44986db071643ec45285af0ade1bd442e881103f6443e044808b037606d42dc811721a222aa885c6711c7e22ca884c08900360234016823f05854416044808d0581440e30a910190761ed2790c3891e4143be186832691b30d7446382a511b223e41c5892b21f621748778934a1f7022404585bd21e304a40de50ef90220e2c24f86c70b5e15bc419808901161c1435189390a6216e408b81bc92571b6c7ba8f770de615ac2b7892b0ca624d44a1851521a71ba486f449f811e02343398e3f1279127624e849f204123661ae88d9118d3a463638399076936ee329865913b90a86150829b1b7537d67d28f989b6321743d88f98998b36c414e8e9091c708ac11688e2934b023c04484da91bb023c0468673134923661c580c9018e03140118089011607ec0da81bb0f3e045c09485a70b72234c82f87b70f72205c46c8cc5133643444cf48d98e0e1b1c86948d38e0e1b1c46988d911ba19d46fa50d38cea1c42868c50d0a6142c6298850d121d3f46047808b0b6a434a463c94b118e43448588fd1117542c6047801b011a00b414c8e3f0479231e044808b216222ec86885a70b7a16fc2dc89c3135e274c36590ef118e045c0fd81b4918f1434047808d118d43be33a8707111143b629890eb864e439e3dc8818a1a7145c2d150d18716022404581fb037542c61c590af8112023416150978ee20b0a849c5f70d8542461618ff3803600b411f4335866a24143794fd18e3a3c86044808d212d269671f89a49de31c1c41949158db62452723c7c50f7937fe7e888809b7b241419a491f8f72424248ac3350dea24163a08866911f023c046867312291c062e2858c898700ec03b909310d50a96152812f0112022c857891f0e02241426187150e2e223a482c7010d8e03147f482a50e0e04bc06480c70046023c044808d01160e3c1d8838b03f61e7c0da81bb022e169c2dc8dbd12162414487850d0ade14c440b886f0ce2245671f89149b7b1b1c383808f011a0c5436d8dbd11b22374286856f0a62203c39d85ed0cd936f636d8315064e412419a4cc58ade266a261c4c3071641ba447c1bb029606f2261c08f0d8e3fa43838089011a37fc447838d05820b0c17982211c8e33146de8f2119721c7c1e085a70b7e1f647cb87b109863e64469488f9bfe3fa47f9888f198b15bc4ae488f8db60c54044808d01160e446628ef11b7a0cd40f687bd0f7e06d43d887db022e0f04193829d111d3fce7f48ef58ade242a723c56f12ba0e444854dff811a022c7238ef506ca3c92662c6db062a0e447f94701818a247c85782a5018e) (ReplayFast.packedGroup 6 0x3b5e1dd83b907060dfa708c4f722e1373630284ad0ccd35be37486449ad30a3c15f4d6185be095a68cc6710c25342636c85ef22461bca683c6711f1133fe2df81be812f025c67f806f00da34246834cff9a32025c037846b22b533be2de85408a0716ac286852e87b321742d5850d1dad0f563918f7d0de9025e68c83d919fe3d5404b83d50a0633ba68ec73d0ded33be0b780ff00e201b46b78d3d1a3a13ac1f481c520961dec3fa844f0c5e35e21eac3d51eaa117c014801919de15e421d4cf18cfe3562677cf5507aa025c67f816f07b203fc03684b909a633bc6788d1d038a3582678c0971eaa33fc281c16f0a0645e2677c0971a3201b4677846919e135868638edc93771acc35785688f4b07148d045378472188a26ac5bf09b90f5604b89ba84931d3c3f084a2812f3464238846b07b23d5467f816f00e2092426a80971dd214dc132845f08ca11ac6b084711e360af41ea409788d611c429b8dcd01c600f400c80271ad21dcc3a187a5012d14de238846b00e2454a26ac46b22b1092668c8cff1eaa11c4235816f1cfa3464238846b1eaa0f6407f845f049214dc26a81330052006421d84b9007a1dcc3a18e111b9909262df82489daf204429742499a32119423580711dae071407183d9007a03fc0678063005216e425b8f4f010e13ac1f481331d061dcc3bd87310fea09242274d619ac233427aacf551a31469603780730ac2033c06584250ba1468e08b81b4a34303a4741519f8d721b041aa519b897210ea26ac029003213548cd519d838a39d607f904a9bdb074c8254d199a3201cc6f68f2f09063cb26f6ce751bda346273ac16f1ce93b6e0e981309ceb3b6c68c80731cea01cc2418e769db7140c68c80731db63d5a8cdc537087546662db84daa32f02440da519580de01b40b950b98e3206fa6b4c0ff0265359e07f90b887ab033405e83d50611346603680731aa235a468c8d670a07176c2814edd8086384606e80989ad301cc0368e1102de35a2708c07300da21346b34d6d8b7a38aa6b1c043023d1dae08f876b0f01357e02180dd1c21340635e854099f716ec28a8540937701cc03689bb1abe359c23a8d6c937726ec6b184611af133d603980710dd219224ddc4691375265e22f899688c716fc2a042a78dd215a204dc2a701350f6667f846302d2340467a8edd19f50f561ec83d4a3271fb43fdc7fb094533ee0368cfaa32305bc0df4d0199ea01b423584691a0133d6039806d19ea33fc0b484628e7f1cfc37b517b80e601bc35e86b70ad135ae3dc832a99ff01b467f917b1ad635528bdccff08d645ea67fc0731e5a01b40398cff1aa1463e36086bb0ad1118e23185c106714636379914da0020c9a7aac07300da33f42368f5508ce35e267ec46f19f93d56039806d08da35f26f6c073090935de43d906a9ac300a400c86d30da210fa6a2c19906360dea4cbcf2b132e102c4da4d038b56434267fc07308d6351267ec46b08e23d9a67bc85d0f6243ba242c4850902120c7ac44859eaa12147ab4cf599ee37b42418dee99e721744088534905b1cfc37844638a06340c6b08d7700da33f40388cf319fe01cc67b916b08be00a400c85790a9a3404231862f19ea10fc8a6882ca3171fc43f78fad207a00348254d61a2d6033c065807300de15ac2b9856d137e15842e88d77084926ee2318d60905b27b441689ba9aef340c6bb51898bee18827d0c6bd0d6e15926a7cd4f1a8135de281916b00da3e848c48d769f4301b428181691aa93c4e0418fa09bbb0e246ec4d138bde184a681cddd1a26140c7898d0302d212140398f549a0745ac68191898ae615b409489bea2431cbc8904f1388de344c6ee816908e2140c7b34ddd8a06377476ec4711bf139b63d8832a9bbb01cc0388ddd04d237ba689c5031a2635ae2388f3c9a2701cc796450380e601b468985031aa235162418f2e90d71b4438f45038a06344c28285071a8a120c240807300e201bc00c80271dba387c7ac8def02de03fc73b81330ee61d0c13082651d423c4c11c8299057a21ac6e34d658dae1c8a6acc6e90bfe192a6a5c4af0ccd351628184830902344c6814d0f865e0b5c7364d0380e605a47ac45039a2614148b5807300da140c2b585730ada17844d589bf1a3216ec0b08e2a8a07344c03680731ad6359428185071ad205a40b78cf71a3201b4039806f1a06071407f80711a72033c06680cb1d060b4416b82cb1a8a35646a583cb0ba20edc2c283751bee343a6b2c06d00e6033c06580870106359468791718b3217426b9c0ad09bd344e23584690a06141406780cb00da45c46ab85d108d211ac03684671afa05a46808d0922e2344c0b791789a2707142c280ff1bee412c68987730b321fec2508d72a30f0e4c8015185870e0eda250c3e90941406e0e5901aa30721748c0c7b1064945fe1178f98a1e343c437b517d8e5e3f22708c0991c22047a8bdc07300da35442348d569a1301cc037806d1a1211a4681517980e601b468f84691a3145761c3915c8e5b0d743965177897211028bac5a90e4d45ce3a287eb08910d6637383590df945c6039806d22e23d6c2418d6aa2e311ac2348d80a1770c3485d461f87ca187a8b7c07300de15928b6d1010649459e06780cb00e601bc8b385d0a2d715fc37cc6e50df145a6039806f0a2a15928b3c51d0ac91e563ca824ca2cb)) (q (ReplayFast.packedGroup 6 0x1b6458c4feb8b7a04a47f59059037941ce3639072a5f30dec1be808d25e94bde045808d06f94bd61908323006d4bce045808903793b860438ee0a5e307e40df80ef02e93f7e3668fde9a37219c68d511f86f219843614805900a447a977c5bd236d4a6e094929aa5db458439252eb84560c92974c6d11f1d4b9e0bf8590a41348243d552e583da06e2971c22b24d1494e36d9252a5c317dc31152dfa0d64b767c4885d0d5246028b6c69f22d94b6e90286f6a5b3219c7ba52d7871e1cf2880d10113dd4b562d885a9178d4b4e5868b87072a2fda968c231255d4b3e37586030d854b362d48beea59716a455b52c98b7602a421984de9e071b1c7818b14a58f1b1c65f52c58a0a178a961c6ab125533e63638cf8a5831afc1bc506da0da1bd295ec31b22390ca67e7883906524af430c52bf8b6a145c29d842507e2017421e52bd8802045c2a052bb8b0214f295cc395256e177c2e983c322be214a95bc3951eea48f442d85d51ef6214a95ac5b117a54ace2e2881f110237cc958d0031b6b05fc6da52af8d9a22d2956c2f51f2d4aae367872b1f1d4aa6397868e95ff16a457f52a78b52295a952c6cd10651cf639e86f2a5470c6c1c052a1872a42ea93ac2f324e9224e3398832907b224c41e50078b7e401a94fc5ab0b662f1a94ec5ab0b662a8a3f9c8290fe54a6e0fd81bea533095432552978f724a3294ac56d081a14ba949c5ab0b662f32948c5bf2241377e18688511bbd4a3e2078e60a51b1a7c19250eb8d761afc32240958d9a025229ad0eb0a694a2e00f8fc69083210442d528983da353282bc5ef0db2415a943c30d0dc21cea942c38f1fd94a0e38186d724a5427684e8696a50317b4110862090ef15fc43b527f937a157a849c6ed212542b636590aca4fb08c48c1d1831ee949961c3819924c949ee37681450ac549e637681451b7d49de1798f96a4eb07b41e252738ae23dd2938c6e908ae157a92bc6d924ad49be1798692a4db15bc929526b846249a61868324a37716e41c391ba9ad735ac38852678e561a3a29bc035004214da932c59f0d661c7a45ac8b50e21498e1c1831b07460dea29bc3fd07e214da92fd25f0651498617982bea39715bc866d0cd2395497e3558532a4bb13e434a525b8a4a067c2cf5259845e27ba92bc64d0de51ede3db87b9102e1c443518532a4ab19c468451c9a39214ca929c6cd197d12462488053092d494618d83af06f1493e36b86dd17f13e9e7d38614a3070c348c1524d8dd21b0a925c08f1ee614ec29e83f1024a00da924c0d30771491e34e8fe69f8317947e086f09ba316ec2198dd0a48b1b1c3648abea4870e448f25241812e264291fc0971319254e04b8952a47b0e548f2523b8d8e1b34475523983c20eda91bc17f199537162b78dc50ded48d60bf81baa4670c341945231884e35ca917c51f006d48b684d86f4a45707b40dd5229828a469a913c6ab0649489636f83950e49488e0f980d6a443045c90fc17f037937162df885d1022371290ec82311061c8a90dc6e90c95086610c9114a4330e4c8358fd72229400682f900120d5485e1fe921587e23efa909c21d041e1882655c6d70ade32ac90151e3a3c62202908c521006d483e7f28724a3971bd442e87b11022472a906d1830ded476e38191da91132224299520b875e0d3a904cfcf0655481e3d78324a40b39b442e52038a1a24aa900ca8d15162a445498fd98a1a24ac36b8fd8a3ff00dc191884d8a421b0a236c46d10993f6e2868fdb18e147f62b585609fb73f6c29751fb8d7a43828fcc1470a4204528fbc5c51aed43a632c90e8a3eb008411f4fd99fb21bca8f9c56f0a6925063678940a3e33f0437b51ef999608647cc51ed9b4a0b128f5c87b0de947a61c98b54905b20b429751e780be137a214c42909bd329e65387da99ef33dc7ba51e59ab63dd28f1c85f20d5478636386cb1561477e0eb80d6a3bb10d426f51db9066217483551d986ae0d2a8ebc39310d14756381883310ba3a32466c0971199474e2b6856f1769474642e86f0a39f05dc2478172a39b14d4873832aa38b025c4be4c85a38a175c2f08c84a39714c48e4c6ab064d34163838d04a38f1c0c36b8cbea0e741cc37b51c59906176c67151c386be330a8d1c56d0ade2a728a3c1ed2345375636f8dd4820f07340834d098c9a3422662c0e7228d0a861508cc49d471474751427f8ca609fa3c4c1d30f113aee0448eba9ac704046b1409b808a026a0c6c1cf031938b62db8e2ca23b1b4c88e502d89e240b2886c0e12219405e17090169cf7041473d4df38b5237ca473c38711cd170e07085c285030b4c1404879807621e21dac6c707693e6e2d48f9aa37b16e48de4e1183c638426b9c5bf1ae53bce1768ef2a3830e5442951bf83d241526d6c5b91b5921ce0338872a21719d488547d5809a1f527b6c2e51ed946f60cc85a0a37706648dcc59f0d820dfa8dbc5750efd46d60418085199546ce27f91b185d2035a8d7c70310a946b611882b0a357045c19551a9841a09528d3c57d0ac14686327822d0ce627ba8bcc2df04b545c6018801d047d456e1c38378a2b3083412c51538d820d42898c05120a1431e27f8d7983d2174267ec2072261121637585f70c8911b6242846c909b12146bc884d1af9121667e84849d7701b40778eba847b083c11e4f558a2e167a7a7c603006d) (q (ReplayFast.packedGroup 6 0x4efc91c8f7f017e07cc0f18e510ec20d7c8dc83be99e71bd46799314877f0d7c9da8f0f1e4e39bc1df8650a7a34f449ee93c98b82478a988d3c90ade4c429eec14524f6158428f845ca01f431c2e881e7201d4f6e0a08174a7ab4f545a353d9a44a0e4c2e28acea7af1ca480c85c517e54f5659f840916694eae0f981eaa0131bb480453a996ba47bc56343d98dee4ea41ec93aaa78f02b446953b5a78e4ed29e9c145069534163668d04a61f4c3c58253d1a4320ed41ca856f15994c169828b690ada2dfa982c56f26094f265dd856d17d54f1e98593c710fe1f149e48b051ede2d1a9e3d225278e4f3e36e8b16a7931f144088503169e3dbc58653c7a44a4f24392530b9d1a4c2c42b53b5a76a4f14748d3c71d1a2174408850315ba3a445914651972a2e4c5b58b8117120f6432853cd87260da26a4ceb922a235229e5c39527930e4c56a53c795b63a445904e51829239429e2c5c5170d4ed684991e327694f0e3df8880a6174c2c42e839310222b342818ace8217042c08686c2a7833ce49dc83e91e5d488e0fc9222a37346e475c82691a914efe0dd816303794ee679c8f2f1e1e370c79e84eb01be12fc9b9c4a326e60272920c8cd2482025c4a9821912510d361aa834d028205540a78f7f036923266be88791b9d230e2dc859c84333e641c9821884ff19dc88b838d0bf21b44336808f09f23efc31083f100be088411a867f0d06095c46493b9096e16e438f868d058209fc050803701ae065c29285cf0b3d09fe2dc806d00e6032c1db88bf04fe4ec446193bb12d24efc32993c2a77f025c039806d130e4f0449f496992de194c4b453bb93f2194c4f948c3812e01cc03685b911864eec9df93c3a47e251c9e0c497072634ec0bf8868a77f478c9dec5c11d454eee4b78923261336c483548c380e601b44fc8991129a125c187856b241909fe1af88c3261209fc9dd9359a6b248929ddc9170ca6246a13fc96f11f609fc4b453b9871a16fc08e88c6a61327e4490827f13e5232699789a90b7212da461c06f1e4e3b3470c832f11ea23ec1c98920917f230c47888c911ca0e4c80c888110be1efc9dc88bf27620d6c475865326114ee618a93b7848e3ef29dacb75170e2dfc99f8b68a7674ecc7cc87b910ce1bcc83586d917254ece5918b211fb22caa9d8c06f01960edc1a553af8a4a167a984c6f320d64c2290ac391217546e613382711a69445e1c685f9051e19a488b9215033216e48dc837d05de07a42025215a75e17e414786690cda13e490a84b6a75f17e4147866925d21a3446351e3a3c635929d6c379032241529d5d20d15654ea69068abaa7170284160530b872a215a88bc6d127164c2c14785f90cda19a427c93a5071a023c25b8029074a0df40c8868301ad0e961d29116a74f06441be53a5871a028418082c0a68314342d59340a7471ba432352df84624b7a9d0c09711354e7e0cc85a2a73b030405f83b8a73729b41188ac2a7330b841dc5397872a0f029c8c40f2721489e3dc9226a6834d044365395a2be1c929c9d3930b5616b45e1539397ba16cc5e55391881a2e7a9c7c5bd0a794e3639783dea70b0c349c29252a71716e489053898c22140a9c3c72f1f9a0f829c2c56b0a7a045c7ef516da2da18527a7c6e90d8618047a7537f8ce64dfa9bac6c90ce64dd29c1c6c926e94e0628692b190ba216c40e8f7b256216328f5c6d723d54df61c3819926fa36b29bfc6c90462213c41c8fcf06560c9408b86a926ba15029bec5cf13b54dee2ba8e2aa56f16a457f92b716f14de63d487d8a6ef16bc2e2870120ce214a9bac231197d4dce3f0874e9bbf1b6c6ef50e784f60ab2299d0e70a654d863959360a6e302a467f5337870e4cda9b7c5af0b522f7a9b6c17f03714dae2bb8e2aa6d308bc50753678bde21427ffc57f1ffd4d9611882f505594d8e1ad86faa6c31b942bb8fd2a2c30bd48b0535f8d3a212a2bdc57b0dfd4d76200861895ff16bc57f52a78b5e4a9a9add1c126b33f949345209846248241585357824e02a40de53558b5e16a45ed53538b5e16a455553518ada1034281534f83f203ea9a6c2470c6943fe03990fea6974cf498e53498ac6159427d85d0a68f3efc9a2c05f0471114637a8f7d0e490ffe28f845107fd471e36391c690931cac42453438a3e1b0a9a0c81b0b194cfe20485050ada3fbe7f78502a67b207c4098502a6774c6c99cc05903794cde2dc89a8a66b223c7df500d80be403421d5333867a0de24edc37f13b60dea69dc16f1a754cc617a9162a65f16fc4d4532d8b6216bc550532b906621fc3915329906621fc39453278bee4c82972c17f25c9060e3748182a64b0bb412a53238d0a3f32990c4571add424e2d79092902b15b420485050a5e13244018814a63f10242814fc39f861bd298ec50d10954c6e0dc81bd01e202ba98cc145201d4c5e00f80350875424e2d885a91779346e3689092997f346c3dc83250d4a1a7c65f47018a1a1c0298ac653262920b6355869f10594c5632e8ba6a62717f411c51dd8b7e02a48ee53118ae62eaa987c56d15dd4c3618686db06654c2e2df86d122414c2636c8ac4a60f0bd41e051a3953a19545614a97952e2a742b68ab0952f468c2b98a96a60b15cc5b053038faa05ca980c08b00464be28f9c5af23e53f6e2d58fdaa5ff4bd41bc52fd8b522f7297dc6d70db6) (ReplayFast.packedGroup 6 0xc3ca28434d871e10041108de70dae216c7bd882d069a11b2416cde710ba204490094470a064c52328c45126de194440c86f707b24fd4416545196a2140c5a454438b5e17aa9f9c5af0b622db29d7c0bb018e0c22416c82d14bd426e84d8de6a5d34f7c88952db832e4eba889c51d22254ade87b85a09d230354a214a93a87217e4a2891dd15261a34310909f0cd12a4ea1c9451269e509c2fc8dcf09be100426d84af1faa40749748b2b1526188411087a31032205c7bf9151036a045c96d4a93a87251449a794270bf2373c26d92e916564fcc368871f095e3f545498de70dae216c7bd8e030cee3a442364dcf85ba0b8c3344a93a87251442fc8a930d1a188433491dd213d2a4ea1c945125d22cac5498cf3895e512a595c5f9231219fc7a38668952750e4a2892e9284e33cc5498dcf147a1bdc115885d0f622caa679d42728a633cc2d792b6a8a7509ca1c945125d24fcc2fc934f1d2318849a387a320c60d36376834c99e7509c36b943928a24ba42fc901d269e18847df87a31e8e10047bf8669036a19dc08b8cf31d2151462fc86d128a21c7c346896b1bf951461c3943ca89f37d48069188a89b45849eb544b8bf21884a1a93e4a03b034480e543da87a34429f9d3f31dc95126a149445a88a427aa23c65d16c551162fc9434a887030c184510d808e4432a13c72f07161b44a13871ea68f1afc1089346a84f1cbca139438a8830c0ca1fc72f0d2d50f62fc896b28151e8e01887a2a8771b5c6f3885b1ef63fd439254398bf216fc2dc8d11285250de84f943580be3efaa19c3f1006d475636391d4a863035414b542fa0d615bc2b9885f25662e8aa16cbeb1fb62fdaa15c00d0ff150a62fc86690cda1a04a06c537096d4f8618182c4a69f4f84397838b0da23f849f0940d284a16fc3128059269d50369f0872f284a16e42df940d284f0c0c34b540d80ae08e42fe940ca84b1cbc1c5886a87f70fec25b540da142015c11c8035281a19b2a11c5f904fd50862b994028f671ecc19253cf9fce214c9e745878f8a21442c3836aa3c31b348f0541f85d6095aa0ec4fb08b9506e1aa835ea767063c0dc81d9022948069d992009c631b7c718541996ba0e4458d541783d2174406a83b6a82b0e4c1e1482190421eb415554139fca3e62a07d40f076a4f5c43f88850f6220743ef9413064a3e64355892b169d504e9838a0ca81f4c44a0786f714de2b1c5ae9411a60e38047cc540f90ba219c3d887df0782503c7cc82f5145d503e17a8a0ea81b02bc06184b6a81717e46fe866d041e4fa2a04c4b51bf94f862fc93e11f7d412693490491c61501e0c9859ea80b3cd40928157870e065408a81570371500e574856f15dd36f636b8dbd1bcd500637593df0d852b8e9e58ae2a39b2b1c8e68beaa7ff0e4c56453fd82521092985c03d00ed2cae5498f9916554546559850315753a469858e90927f24fc69291511d0109d611582749ecf4c141c98f6727ed4fee2b78573165d4fe61158f98a7ef2dfc1c98b46a7eb219c3ef9306a7e7030405f83b6a7e311a42418d50a7df15142a68fa2a7db1bb442653e191924f829f5ca470caa29b29f4c66d0d060a5a9f0d3e100b24f929f3c56f14814f962fc866d213e18829efc31d27bd4ec603880cd27614f8e523856d14b9352628e88c2927f24fc6a453e19a220ae430e827f84fe19a29efc31f006d4f66176825688a31b5c22853d18e461ca436e8b5907262e421eac6d707a94efe2d893be95c72ca41cc8ae2a77f14142f553bb832e168a9b9c1571d2e0d2a9a7c43b0bf618824b4c5af0b622f1249fc26b04be34d2464cfe9131122fe0c981f303710efe1c686810cfe09fc331828d0512023413d91170bf20a641df86211e8e0ae442488c904ae18841108fbf0cee4dcc9a788bf12d208644a38653127d4dce9dd934e91933efc4649373269f223c9da80d700f64d3a9b9c56b0196174419c48c99f7e2324244937306be3cfa9dccd571e1e099476653b5831e04840f981b4938f271c2b789f891934f04464806d00f605940b5888f01ae063c0da53738da201cc7ddc88f1ee31bb4290831f0d85232622f93c11ee205bc4644f7188be232434b93c10e2a05a40df43bf84fe445c1df8d110e563c767a386969b9f2e4c32a8b6a88db1c949ec8722877f1b441c686810cfe09fc331828d0512023413d91170bf20a641df85bd0e3e1a347df862100be108c11082b9227a11b42b592411e6911b6211808d1e3a373c79a806d08da261c329898c9e6b16f47b98037024a14f26e7cf591ec60fa46e74f1d8b7a14e40df81bd03ae3dfc01281f901ad0efe1c686810cfe09fc331828d051219dc88b85f905323efc31083f30572017c21d83ef07c63d1c1108fbb04f60efc78e930526222a5c79a8f3b04322d1c7b3c56d16693cee2b793149e6b4c4413d86970e2a3cec79a93b89e772a5c9e893049e3b017c21d83ef07c63d1c1108fbb080209ec6e788190d2e1c5478e8dc11e6b39440b08165037611b40bf8b3523de2a7278ed0930dae3c726e0cdc11e1a3cd479d80df097e138c9b94f1d99e6045c728481990322eec32a8bfe90334c5440b85030ca62fd240bc819102e1ee44328f711eee2a7a728c1bf037a07cc7bf4dcf9b9e3c747ac8f6301be13ac9b984bf1ecd0efe12b805f08760fbc7a38fbb080209ec2b586970e2a))))) (q (q (q (ReplayFast.packedGroup 6 0x16bc2b7906ca477033c065923b067250b42e8523b8dca48ec9b3c57d247d48ee91d857d119948ee3768097247615f447e523b8daa15ac37a885d012e1b9491d86e9061a50a4a16942f0e0a15f44be81570a1a4d9c4c2542f812e15f44c0542d87161abc2dc8dd8a853025c2be8986a84f1afc35b8350a8430c541c88332a833088413d82bea82f01cc03791a699db0e14676540d9a8e0a3c96054098e2e1a34162539f8c824f62662c4e51989135605684d49d7716e49cf4d6983d23aea06fc3851ad1026e06f809aa1fb037487e52db8b724b6aa02c7032859273e2da89cea48b1b3492250658d8e41929fec32122b5343e0348d0e9f6b020c7da518b80ce462a2fac477008201da099ccc508d63eb40998015000a17d29f2c08320354f760288ffc91271b2444953d588ae15f424b50a98d9242a217dc30105f6035a9e8c5ad109d4f2e02e843a9ab7356c3794e8d85c63d8243dc87b1d194f062e28852a75319a47b6864a89bb022404784dca69f022c04785a2a687051c1a8530fa7be4fb2980c14524f61b04726529d8d0e1a4a907c6b90d7604528d1c0a309b546461c3808b011a031406384052601451e97a8037024206542909146a28703bc05744238bf6108c7df42a185422dbc2d98b78918716e446150e1a04e1d1a7f5c63f0d853cee0f483b69187230c2d183ed03c6035a756c6eb0c910efe97a83be9d3f508498746519d3e194475641579fd2055a1dfc5bd1ee6501401b427f8bfa08d4310415782ae09fc33f869284ff43845958157a84e055c1df90e11a2217e413f8f472321370618f8f7e877f509c9a78157071a0efc870929d058a08dc11082c1041e023413d8dc1247e0a642fc82891fd6147490786810cc63efc8a185a307de3cec0bf93c123464ea27f5c1570bf2509c4b58feaa67b099c79343bf82ae4a74a1387150b720efc34a529d82ae509c68882b528454906a0c8b94a3234f1c755c6630d2537066e090e11a22055c11a8237044216fc1c69427269e1b442fc827f05121c7c7df827b011a108492080370242336c49a92229b834d3ca1381571d5643846e04f3b86be1bb40a2856502d246426e0c38d1a2208dc14c85f904fe0a247df896b011a3d1c21d8feb21ea0fb401483e307de064c91180d7037e03ec0b381651b823cec9e0520f9bfa502425991438a3a00dc9118197024204fc8a18114a3fb00dc0ca92f8a28f04fc08a50e1a22e055a806c31b20113aae7558c1a9ecf1bb49a14eeb82424382755d4270b72055c75583f11fd53aae7b381569afb3aac6be82611dd53fae1df8dfc9ecf10ec77dc2371a21399e2e292b095274cf4901415782ae37d48c485f700be50a242cc393241e3e62402c56f23891dfe3418dcf0d290d3694e8aab0b5a2a82150c5ab0b5a2db20abc34d0ad650e440281570efe4c420abc805069a15aca1c877f100a17e4a2584af1f7e20142108435284e055c9a79439069a21649828a971ece4f8c549923f0ad61b442fc944b011e12a47f593df27ba4fb4a0b85d114224c6480e81f31eda08341508e670bc23bea7f5c3b306be26f478f84671e452a4ea088b3490b315ac7f5877f88621dfa402c34d100a3fa4988480582ae509c1a6856b28724d3c42c8a93139e4c1454b8feb0a3a4f8c38185f90c460884a0593d109364f544024feba60a2a5c79d906b10ba219c3e287df228e4fea549c859069a15ac9fe900c90b34f2c0abc34d0bf2055c7df843508624f94257931102ae17e4a1c8387069a15aca13934f086a10c421093e5011e26f42548859247e4bd441691fd27ba04fc0a18a11052a19a482a837890b34c141c38f3b20d6219c3ef8859037607b41e18a93071e4be242ccf3b011e126c1c3856b1c220ce497a942e82af50e49a788590332055a42cc5f9070e06f47f586231f7221627f5c38700ba4f9429b8feb0875055ea1c85f91f7e403421b815727ca033ca065061a0c20f02a23c30f0f45451e800830f282a451c3d151a3a88e51349e891a2a89b2da432a8b90a88f2d6432a8b34a79717e49e58620a8670e4ca08500d8bf24034310541184565042a18c29b078150b6382870716a150a684f940f8cfe19a29f5c69f1fcd4f5e14d9114a7a30e4c10c91d71f3209ec0bf87af0cd2167c7bd86770b821ca2402cb35150a2cfc28286cd0cea16c440253cba81650a4a06820f28610d367f4834c82af10dc211838727ca023c0ab92f5285206641bf53a184f644520abc08f052a4bd47b98f35142214e40ab484d8dd2213298acf6d27454736a058d10a2c3022c046837ea2a30e4c9834fdb8b5e16c45e14ea9824e01821a6c34d247e509c9a785f9289618847df849b011e25ac25784a904424d1c200805f213e08e4334820d0cfe1a0c754936f239a50b408b817f244606d2754c6771d523f6c8a89161279648061c79318a2c351348a8ca91278a2ca4a0993d09fb728b451d93eb0726503a754c38706f20dfc1c7817f27ae3aa48b08fdaa28f05fc8a34fdb96fe3f6c5c34ea994ba3f6c5314a9392a6422c9d04a11811e50ca416c5d11c2220660f4837a902f0e541c98a108f470e4c1b546518e423aa2236c5af14690f660dd816103790d365499427269e17e4a2586211f7e126c4b582210f464d1c2008435095e08e484f86970d26083438b86770cfe19441c78379069a206440b83d922a2) (ReplayFast.packedGroup 6 0x2c4c18687130d8a2fe48e582470dc2329460083370c521ab2657c6cf0da215ac35787130d66115c5fc92f10ac649ec8e58b13048e328c65781550bb2175c73152f18d9e1b4438c89e313be1c6c389855925e251ac0ee8f9ea8d71c6438d92f10e263c7c0f18f9e97c315ac2b789b4937f01bc08b87190e364bcc06b49b58da21ac435787130d9e1b4c35989bf13722f8c4da86530cba2f845d2946b28d926fe35886af0e261b3c36986b30c9e196432d8be7137e270c5d4845728db1594322855f03ce13fc34380d70d2e03dc24b546b8da21b4c5d2845717c151a622d8560a8cf17fc3345465845e4c229a6c6e12699472e8e591790d21518e7668e19065e3c9a930c3911ede0f0413d9260a8c31c1c7cb545f89361d5aa2ec6d3071a3f82888c30f2221516e118914ca8b339848e84f17803e3c5aa2bc22f22994c3e98780369d1b13fc74651bd895e46f2a2ac3990db6194c488890520d53af627f84f70ead20660f188189d2714741fd4911848e24426a7ce931a9e34ba749cebd04ca09847494ebd9d1609ac75e4d4184da097c6a0478f841a1e3a96fc6d70ce64b7aa29c5150dda05142b250498da616d438f4d658b8a35923f3c5bd209110561f384a30fce10528a1c04d22852806515822f1401383628a8e0ca8a30e6418a8368a81f17fca07544f8cfe1d5a78fc71b0e3206e2720cf1f0c5e3afa593c08501063902570cb93164e0e64570544d838e03ac3b2505d8dc2091ca104f0f9ede0e4482e4e8f9d1e3a6c787825f1d993a3e747826d04c63ae2747ce8f04ce3a029afc5c51ef6206c9af87228f3f457c3cf5439845608b455f49ff93fe29dc1158a1a93ff08bc11689fe9217242c06b542f807e01daa16c68b052219a2a0bc38b03754e368278296a70b13dc89b43f587ea10f29b3c3e909d6112a9b0c03b00ed4b7600e92dc86d70c541b552dd806610f23acc7e90eb14b460288fbf047d085610a82e504a94aee5f0856f17f11fce3f9867c8bc713cc27485e2a4bb019c0348336a477193431b51d9895e1e5a8e5c2ed04b546961c1859f0b4613dc1f883a525f145b60a2817aa29b453434d916ca29b4b743794ddf8d9a377a828c4e30a1129468a68a530ca6196432e8a51149e28fc22b86e90bee37d48289188a29b4d84424914ca0a310bc8288648a29b28fc32a865b14a2513c527457b8dca15ea893c60108b21922855c6c921561a6c34c8fa6908f211c7f3511989ee12da870c5ff0c8d41267b9853aa03f497434086669fcb12d42ce4fc98a4215927aac38906064e326ffc05f142127e636f904893e71b7c6ff8852939f076c80f49c7842e09624d5c03d0202038c0c390e100ed26860e98e7492eb13ac1f4844892b304040e18186843b0a5c10e86668ed300f43b4494787a60f2438f49218bf219a248dc9ab0fb1241e2da8f5491e31d2c03b48eb8bfe351a472c19911ab1b041bd48cf8b5e472a457c9cf06a91b5637286d511d615bc45788cf1fd22562467c6d511d615bc2b586ed0dd20ce42e088f1120e246c46688e511aa233c97749079fd2241a48dc39522c64d6c1368d7691e33fa44e348eb8daa15ac45786bb019e032c037806d11e223ac4ba81ed0bb205d44fc8921022e1744376937d1236251c8e08fe520bd25d645788f10d76033c06589f9124217042e886ed26fa246c4a391c122be50524b7c5b903320e1c69d494d89d207bc3ad46d5915e1b54478916b019a032c490854d0dda246c4fc83b9072a0d7c7924921a6ce0ce2478c6e512dd1b5645786d511e21704039806f234e254a36ac8f1012e1b542e0807300de25348d389a08dab16e436a89210dea21743e2809711e2170435c807300de167c0bf89f31f92469c4ba4fc98722245a4f9c5c1012e1bb4039806f234e23f24bace0b12512536039806f234e2642490c8f112422332491c315224d24862e0941691f716c441945e990ce1f7c432883103de17a447ac0ed078923c645786bb019e032c039806f0dda23c447d895312ea469c8f585d107324df449148f18dda032c45786e90daa1bd442d8f7b012e1aec067807300de23c44a688fd1242469c1c985d126fa23d24a6c0cf019601cc03791c1072226444a691a726fa1742478c6f510b61eec8f5892113e623c4123930c99f706644f3c38706f5276624d8666939f0e3c8f549ab8f8a245a4d3c07100de47624bcc5bd02524aea48bc30f06d5244618a8332920305fc43048df8b7a3f22457c6e5247622bc47586e50dda246c18689f90e06033c065923f0aea1f0419c91a51356174408b85b1139e10ac4ef86711fbd22be91d86e90dda1ae406780cb11be025c45789f3122e261c38185750f820ce44d385d10b62273c2da842b13b219c49c248af8d721bb4374923b11be025c36a88af11fa0c34480891119f616ec08b853b0ad64462488d23b0dda1ba446f8901012e22bc47e899112f216c44889441113526862e2898092231c0c04b86b70cea4b447df8984920322bc37286af120200a400c8157087924062008097086216ec4c28d090ce6377444d48af8dda033c06585750f820ce48d285d1022e273c200842b12020c3445789a1229a495a457c5b50d5e1ae42d8925513ce1c0c9c286751bba22ba480c90124aa244246fc0cf019623942bc83390ba2273c467c401119a1f0421588cf24aa237aa14c1ed20db)) (q (ReplayFast.packedGroup 6 0x120c23f8c1719a605c465d4d158e321b44369843900be136c1f8843e9a1b19fc8704d0b9d06462c00a844899d733ac74d8ecd04c2355a675cceb04d2098c6924ceb9d0209bc69a49f7a2f20854a0749dda3724ee24cfd3470341260e72c82691a29259e13782631a2d1bf62e888e301ad03766a789670dfa03724b6c39527fd259e6a7826d04de098c69949438cea0ac249ec7030e0e2cda49cc671147d24c63739362924f014c03e491992d610e2268c4d10b264e12005d41b0015243e28a924c92170e3c93b400b811a503c00548f99eea3f5c7b7435d86ba1afc4da479f8b6216a44cf41398112023409c400b9b76002a0dbc79f2381002e00581b691d310ac8db48e381920314047808b256d002e005802f0056006c01688e310923eaa471c6e30afe3f4c37f87150e2e1e2c97948b785a61cd23c5c089011605840dd435d87064582011c02f00364642005c00b036e008c0c0c6e71ffd008e01180c5019202ec063890b0302006c01683b906ba43e418482390df90d761ae947b011e022c3c585b90b451e2e28e947a86bb023c0458ef50302008c06280c90176031c485826906ba0ee4047808d01161e2c7198eb51d66162449c89610722243a3c5c1810046031406480bb018e242c134835d054a022c1dc878b00ca023c044807f116e38ec71c8da91c6e13b423880db05a6409245bc181018e03141dc82690046032405d890b011e23e47698ed10b1211c4424898286bb031c06283b9011a022c75b8ed511f238f20c0c359030203140638359011a022c9028ed70d760d7237ec26904e209bc73f41b7811a506c0db89e287030c6c8b0435d86ba1bf2005d41b00160e0405d801b109201f21c0c9e3011a06de327940f13e1002e005849f018e03140db838113e227dc4a18359076e25b41c980c7003600b412b823f1a6e098c6934381836e002c24f8d290c5e193c06380c5005a278c4f5893d06b20edc4b3839304ae34da0dbc00b093e34a4063801b011a00b4045831b1f6e09040db862f0c9e22cc47182571a4106de00d802d011a022c18d8fb7048237a406380bb13ba23a445b823104ae0c2406ecd231a41002e24f8d29124e18bca4089f712321b7c063802d04ba01ac062808f011201fc046808b0cee26d400586bf09d63b5c9ae838112da250c1ca9225272a33ac6868d43110a070c06e82d10fbe1d7498381b6924f031c016825d018a02340458d311a1626d435f8ed71a6e4d741c088f986ca249c49888f8a903023c046866aa8ff038425f8508a8fb14e421f547b819203142e8535d83024816046808b1a7143e6046808b21f134e61c1837c9a53127c063801b005a095c69c8263047e34a2712c659045e48148354d018a161a9c9ae8cee886316ec2188d011c4951e61c282b705c20dfc0f080d6a8ef1c3ca2bc65928ad51be01b819f25f1516e2fc8033051e0c8c6a38e3f1f6e13e40cf84b6a83702340478e3ea72b0e4c9ca94149ddf1b44a3743cd984a0f346704cdf85de19a219bc3371561192623e848308e2334466f8cd687af12a433343cd88d6336219bc40f154d024e35a871b005a023400d808922c2425c04941d9879a0cdc0ec8cc8879b15ac32441d99dde51d4a2d856b022e1abc35983cd03b2159422983d6a64720dc8c0d1810d52185a8f6c4530ac932de338914c879b516c0b591ed28ea0cdc3678c2518ca32dc01e80ff01ca0f32777d47528b60cdc2b586af0d9e1b4c3598649152e07642b2856309f63bbc0b5932318490f5e38c871b01f24bcc1eb5323807a0cdca2d94750ad6192436786d3152e076435786b30ac6159427d8eef23da319407f8ce101ce0f3603b87452066329409a8ccf065a0f341af43d78d5e1ad4367901707ae433ca0d51eda8ea516c19b856b0d5e1b3c36986b308be025c54b81d90aca158c27d8eef02d630942408ce0841303fc09a4203840608241924eef8ad6045c38d817901ea1f54777807d191a006c0298cbb0a5a47b499144938ab2124aa3ad45b02aa0cdc664547389ca113248fc6db123e49a28b7c6b122dd51c60a28174a8df0af40d0546d8c2e51ae3548324a64708ac36886d32645516e19b8c870bc23382777c6d100a208fc10781a10e361f5477782c0a7ab1abc3598564a64708bc52c52f18332498a8b7c4f709fe199a731c7f3089933d6339945a99bf017c3564c858ad6321464085d90bc2337a657c4d3088132960e88e74980303e41624be181ce17d24f6c6db1ab5277e8e98be2937f474c5d249b5811a023c33646c58e261a3c84e86490d5e1acc7cf80d709fa157a356c6d10da643720ecc6af0d6607740ec85628c931abc359916e8a531c4c34784fd092d0cde2b583370c9e196432d86ad022e1abc38986cf0d66427434786970a5227c44f686490d0a114c27f855e8d0b1c6438d922301ae03cc0df45298e261a3c3588cf527aa1a1403d85288c931abc359814303e651ac2b145298d621abc35984570aca19143248145028614a2356c1170d9e26344c78bb90d5a1c4c84e868f0d0a488a356c7190e361c4c36781bf0faa05f40ba814502860d7c34793230d2d14a6343890a866f15ac4da856d0ad626d429481170e321b4435886af0e361b3c3598be113be2ed44f18caf0aca157c09781e7028a0cdc322864909fe0bb44df8629244606fa314c0ef092d0cde36786d1157e) (q (ReplayFast.packedGroup 6 0x6a41028c1718110cfe0b2833f18aa1784629433f82ca1b3c181813706be0cf41a0829903b2318c19f8ccd10e60adc15e87731966326c821820505a60a0a0aac6d121c504de0838137181e05546568ca302ca348a0aac171194504de09b8155073d0f360ae8c12873f0c0c08381451a29055609b814d02b2313c09b815b02b207646614137853204dc1cf8155079a05c4630878302ce05c462743cd82e230d20aac15527a90e7e09b81070d5e1ad418182991a2a301c60183510f0630140b48c210bc2307a0aac137020e1c6435786b50e361b3c1828303053201cc0aa835f06aa0e7c6038c030f0630143c581690e261acc1cb868e873f1ad435783030d9e04dc0aa835f06aa05940b88299067e076438980730d660c143478c5700160e5e86d927a867f30f4631878318a9055608386af0d6a0c0c14c83511a2a30d46308783189e059c661814f8bc2330209bc1ed0d5e1ad418182bd026e053c35a86af0e261b3c181835f06aa1a3c08382bd02aa01cc27e8d3303c20cfc1318c24867f059478f4155981a1f542468165193607646244137857a0adc08386af0d660c0c0aa813704c642f46064137984a32d46328ce119b2059404282d1038a03ac272813718ad055635786b5029f0d446728263191904de07f8734820f053c071839f06061b3c1af8137067e0cf41968397020e0f34a1787452066098462f88732056312c0d48c6a829f0e7c18186cf06be04dc19e8155020e098463d413782aa041c09b826f190d04de1cf814f02ba04dc083826f18c904de071810706061b3c1cf835f065a071409b414f872e0adc083814f04de32d20a7c39700ea1b3c181839f02aa041c1af86ad029e05d40d4832d0532081461580e3116d30ae63f8c5b182e319a45bc6cf06060e7c083835f0d5a053c45b826f199d305e60b902a916f041c102839700ea05540ba81a9007e0a646158c5905021e843a488b69857071c08383030d9e0e7c1af832d026f00fc09b8fad0e9622de1e68076829f053c1a08c2a8d5b055418186cf073e0d7c03a811728e10d9604288b682ab0e7c367830302aa05841af8397056e041c3568c4d188606946228e7b06ca314419e8c2b84c2312a60bc77320860a02356c39f0d9e0c0c0aa816f06be0cb41cb82b7020e07646598c63040a03fc69481310ee6410c15b8cb30d6a0bf414c81a51f6e31dc14089cf19990e7e1cf8106872f041c01f8303079a0e5c07380770e8a40cc6f48c350d9e0d7c356832d1852305c0b7815d185e21cc6154c178d5a30a40ec8c3c8d5b1b3c1af832d029e05846158c2f0987071409b439f84de33221cbc3cd053221e461d4107879a041c1cb82b5073e3104a07906304d230ca1f1c0db09850e7e14c8878872f041c14c8cd71861041e15e8c17020e0e5c22f84770d5a324a1cbc107182e0f8c15e82b7191602141cf830505fa06940d78c69189200f4080807301120194389868f09fa3a3403b88071952405c64e87450382317464884e720661df43fc8185072e04c2083c2bd192a0bf41cf83e3182e139415b8c8b00ca1ad40d281af18d23edc6248101020e273c6484c378e261a3a404c4bb1c661fec4044c17857a32621f1c2bd01ce32621cfc2fd06060e7c07180db18f241f4617439f879a0e7c36886d305fa0c0c14c83e31932334483e82b500be30ec60b917709850f8e1cf829907c636ec61c8879186d30e6368805f047e083414c8879186609a462043e3873e1b4436982bd192601641f183f1195d0f8e1cf82bd1926016415b8c8b010a31e403287190da21b4c35982fd192e138c61c8077000a00f462481a9015a31a42d181071a6e11040e18c9107de0f8c3c38765030e0b542c48ca1218e32721f1cc950fea0f8a61cc4e30e8a1d343f5880d0bb617842848c9d193612e42a58d37192a0f8e8628c9f0c4e18bc12b8c88873f0bf41818299080201041cf8c39057a326423b80770e921d3440583e31c66325a1f1c2bd19320adc17e87f50bb6327427b8c3f1ae60f8c64f4c3f8b0a166461f8c6887c712dc2b3803507c63254a07825709ca112c3178c88987f070c03b89ab0e8a31243be85e1030e326c082815118b930e614c830305fa0e7c02084010e321c6c26f8de9187630c423b82b5182e01dc3a6880d0bb630fc6a784ff1c6630e425b8599037538ce25d90509bd30a6466bc3cd10f10e7e0208c79190241f423b8c2f19ae0e7a6ddc879186136a63908ba09a9f1ac43344d43993e09a46444d378da21b4c00f90e49a671b4438d83051b4a4354044909099af335c3a94d31a73e1a3a694c1d104c2333419e8cac9a4f1b3c8e14d2583b2313a691c1d9189534862be807c9a2f05bc0b08c2103b2301268ac6cf06be304a66bc74900ed11d68418508879b0c1422f83cd1a2a11d46708cd119ae11c44938c1e8c93420483182c288eb345c23a8d15079a117c38c86d10e361c4c369868f183e334432484390d5a348268bc3cd19c134561e68d1508fa338268ac3cd08ea307a672c6cf06be332260bc0350042425a23cc775026d11d61e6845f060a01f40298cd1079a338423c8cdd02e233021e6c3cd08ea11cc23b8ce5184a05c466443cd88be34543ea83cd0d5a33542418c168d5b016435643cd879a11a42418c189a2b1c4c347845f0e321b4438d86d31a2e10e468a8d2189b6198c1614d1799aa) (ReplayFast.packedGroup 6 0xb2e31d8fea831b362c1688d8d05ae364c1808375006600ac012801d25ea0b646d18031185219840c68d9f0a4247fc2ad8114831b362c16b8d930596363c015818d004a405c6c385db1b350c066c582cb1b1e070401582c7031a0b5c6c9802501ae0b446c682d91b4600c46148f8b0cc20c047b883b0831b362c6cd82cb1b1e0b5c6c982d91b460b1c27f8d9f031a273c252c5db1b0d063616c8da309f2366427e8d9707d213fc6cf82d11b1a0b5c6c980b701fa0d841ba8d850b1206343c387ff094931ae6298ce88e730744635873918ef16940ebc1d700ed31ae0e880670b4a000c0048005007e04c46c4877b2072418c3fa862710e2365c3208da318d313a416d903c98c7038c03b4c5b8c4e1132628d18b0891310661787951b0d0fe66178d870a9609c20e0cc6319d2070422f8d9b017e36440b88d9d124e11cc6ca41d7890636820e0cd9b0382139c6cf81d71b2e31446cd81c109ce367c0ee85e11b0d07066cd8c5b1b0e07046c981e9188107066cd85a507f2316c6c381c11b06079c62041c18382362c6cd85a505ae003a62dc1c11b1630bc61fcc5b19d1169607380eb187d0fe631381d71b2e366c6318ce9185e361c1fc848d0f290fe66178d8703ae365c6cd81c11b16034c22e89bd07de0fe46cc84d9010e3c640a18d831a1e364c0f081e91b0a16946cf85891731318e0e08c619b16316e1348da0987b02140438c3c988b118486441d783ae050c6c141d79b36075c6c384e501d604cc6748c5b1889075e6cd84e50382075c6c54c5b9b3613940e08d8b18b6361c0ebcc2f03ae076c6748d851b26039c7c14c578bfe198c32340e581d2039461fcc3f1b0d22de61a8d92838331640e0427198b636720e0cda119d2034413782711b1236446c791a9206e0d0419e8d830382361c81a82b5281d1d7e62b8d8889df1dec3fa844c83d700446c6844f0c4e42020e0cce901c603440e08da303d609bc6c491a920c61d7c19686271b2e11c42778d9f03c63614815877b1f5a1fd43a58077001221c46cd41eb83d633a20e0cce9038207ae1388d8e838333a407181eb1b0a078c6cf84f318c2070406880cb018a0194614826f1b12364410691a909de418c19683430676365c31e86c30226311c6ca90b720d250ac3a2475f81a2190481b44ef81c613bc0998d9a83d7318467481eb1b2e13c4631875e83d707b4097817f03d630a445b8c6119d21d7c632c4e91b351d7e0828083038203443af4c6199d20b5416d82cf1b1a364c6c78c6518c1319e196825498cb404c1d78f4698c70834630c26f1b11317e0e88c4c98b717846cd4c59985e361c6c88d9b02e21e562f08d9c8f27138c1f384a288970fa4225400f83a2019c197800d207a1cd43c9801304990036006800f0f29315e1378da0982f366c27284e7182e365a39cc7392165315603d80fa98a709c46d04c518a963672627c06d01ee035a626c08505a640f2625cd910682362a623d0771cf131166118d9c988718bc6d04c418bb6367a61fcc2f19d130f66cc86631b1930ee235846719d205b46ce4c39a51601f23d3c2d50f4d30d619e8d909867122c4934c2f82d63642615c2671b41309e6088da0984705c46c84c1989ca366a60bc5591b3d30561358d8898230b3c315846909ca398a607c7ef089930261328d8e980b0e3405081be96b74c1c70092ea963319cc3388a54908315bc5bd4649a4ae21043244ae3a3d22e32570cb7b07262d12569cae116b60e4458c4a21962a2e3c1c88b56943f287c56f83991649287e1ca839315a1284e570839507262b4a40bc817142628841cc8a3c902f205c50f8391145d22de2a98557042d1e2e57192408f073dd458a46498bde48ea284ca6f0ade297a260c5cf03b10f3651a856f14750e7e9ef8e4c872f139c28442818dda158a0ecc5b9280d053e2df84d6826f04dc6f884c11b3504de26384bb1b31041e0838137029e302c68b81071826053e0a78137050205ac0b88c4703b2320a140c13718fa0a040b68cc2850334940a7c13702ca057c63e4137820e1b3c1818137065a0d7c68a828102ce053a140c3030d9e04dc196835f189e0a641408c35020e34541cb8c6102b651d46934397a1fa0cfe3a9903923390a0618186cf026e0cb41af8c4f020e3454182804d03b23484693413783da041c1818299026e01c41cb839f1a2a307c60380eb038a0cfc0b98c05067a1e0c07f8873182a300c3b982b7057a410c6088c0d040a0d9414084e109ce302469981e318450cfe1818107073e0e5c6038c1f1a2a0cfc09b80710d5e1ad438d8713060a0bf40b4834f0f1622dc3248257079a00d4270857d08b922de1288d308f171abc35a83970606041c1cf8d15067e05a41a78c07183e04dc0388305183213941e6878b026d0f360e280eb01120adc0d48c1118120214082873505aa309c86d85db18450e7e19f8167067e07b438c871b060a41c46904397867e041c0ad83cc867f0cfc1cf8397029a3494661439783da0cfc1cf81370d5e1ad418282fd060605dc027815502720e5c1a7814f829e349a1cbc7130d6622dc12d868f00e20e5a45bc7130d5e1acc34786410ac91e2e38d87130c921ab633f868e873f07b41cf817a867f04dc0f681070da21abc38d87130d9e1acc181835f06820cf419f8c0702ea30543c78c0d0d5a19241288d310ac91ab614c82b71822)))) (q (q (ReplayFast.packedGroup 6 0xec62bc8e2a869319dc49043439f4a4b8a197d45110c20a0c8428186860321841cc817f1c2e47aa172c395260d0b5e147866c854f00dc303829504e312bc336425d883e33ba126c5af25f908ee1c381c18da63f8209bc7050d964d02072c4e703aa1fe205ec2ef1f9502c68be8308807f03cc02b80af0b7e45f483e402587160f7a006c20d20c606849a28df4800f0164508400589521d5a001c003000a030c06080bb0f12366c60c8d9718b233a42748da30c8202c2001c00301ca362c61a8c5919d240543af400398b233a4630800d1b1e001c6c98c5919d2404c6c4803f000a000c6c18d9b03a2036403282151b1a31343a48c76801b001c62c8ce904d609940068d89041a362a007c0c104a9003600280c118b233a413282551b15001e0728d8b18b233a46cd8c6518b200346744003828a003c62c8ce90006362c01286e9000d000e002800f01f2361c0018d971b3615443ca400380061fac6cd8c5919d211ac2728c430899001e00187eb000a003c6cd80c118b233a461480250c4e44cc2aa8d97182e4302001c00f18b233a461480e51b16009437480031b3a152410b8fc701ca312a001c00518b233a400780e51b16009437487451b36036405e80bb000630a424080070bea36246ca9013041a0d1462340e598b230fa007cd8f001e05146c780050182316467491a918290016002800f01ca0bb4937800481cb366c038800505e607046d0800b01ae03946d0800505e604dc6cb86410d2504de0028c110d12368a002cd8f1b42316467480050c4e0934002800b038218b43178da31b2e0b8c87f400598b233a4002807104d2362a002c00b18b233a400181c118520014134826f0476362c6c48d91219e404c10683432062138419d8787188e365423e81370c3e365a09bcd951b26368c27d84f508aa367c26c81371b5109360128d8a800b002c0e082e301ae001411dcc5919d209a41378d8b20c63622002c00b1b36316467484f91b3213f46cb90c50fea1d3427f8d9f0906169411d8d8b0c7e01dc62c8ce9000630a40028041007e36546c49013041a311c196834505ad08ee62c826919d107ae028909e83af380c3478715037d04d627281c508ce04d40088d0a826b119c09a418d89f20b8c6274135838a3142072cd8f04ae08341368d8881633194012d1791b3600366c8832d06820cf46c187391b25001e01f8c631b0e09ac07c8d8e8007000c6cb8c19000e368c0588d8b001a367c012802b01ca361c6178e8d181233a2072c0071b4630f43c3813f1b06063407e81c51d05001e0068d9f000e1e1c0018d97027e360c0c680fd005607040728d8f1b3604d46c381c5026633a462784f71b32021c74141359b3602c46c5818d0006365c3188c3b0fe640b2072c0b1001f30ac6c540078162362c0018d97027e360c0c6878701ca368c318800f1b260b8400340e58162362c09f8d83031a03f417782e91b2636340e8832f21b102c605882e51b1a02140c682df1b1e039409f8d8305d6364c0e881d68163366c0018d97027e360c07e803118b233a4235855b0c4e11343f88fad04aa0cb489788b6801b00c40068d8b01620bac633800d1b1602c4175813f1b06074c0018d97026a36140898111031a03f40188c291db61dec3fa87870e6a021404380111b1a3664227862704ba19941a486c28163364c0018d9701fa04fc6c180b11db61dec3fa9039001a362c0e98067031a1e1c39a8c4d03d502c60068d8b065a04fc00185c1026a36140898031054e0962006cc2b1b1e000c6cb824d1b4618c4138813f1b06074c09a8d85031a070411d8085016200346c6800f065a364c6c883cb06ea0ec2138c13f1b0603f416e82e11b1a364c19787771db5093661e823b8f0e04fc6c181d3031a075e07e8e82826b04fc6c180830006365c0c687871b36139480d4007984e363a001c0071b16000c61f4007800633a4003832d00623f1c63240038006115c09f8033003a0fe403e80c31f62148461185628007366c09a813f1b06009401581d7000607140e88d871b26405c6358d8e800704fc0eb8ce90b4a360c0c680fd00063b846cc830118c1075e0eb8d9f0a9631020ebc5a5027e360c0e984e7000633a461784a4800700cc09a845d08be04fc6c1818d01fa412c7418fad000623c209ac13f1b06063407e84e109f613d46cf8d991b36074c04385a51d05001e09f8d83031a03f400384e109f613d46cf8d991b36074c04385a50e69001e6cd803304e21174313818d0b4a31ec6cf854b1b3a0fe46748c53026a12046c787791f5a075c11d874b1b1601dc003824c98f71694019827108ba189c290813f1b06063407e8c2903a6139c39a8083001a36146c581110cc109c61388ce918f6362c0eb8c6598a6363a180cc2909d20c046d141d78062075c16f8c6498f730fc138cc2f091a09c46c34135827e360c07e813483af04fc6c180fd03ae0b8c16f82e105ba368c6c58d931b1a3684316912f0eef1ddc67e41d7827e360c0c680fd004a00ac0e080d7189e036407c8d9b19d2361c0e281310e6a3eb4001874b03ad31966328da30c82095a613cc271b351e266c58da10382099c1348d8f189e33a23c3c5a51b35198631e86430d85156e0188256860300c4779865f1ee106360c68301116e0c7c61482db05a6368c6c6866127d90c060c682c70062095216bc7891b05) (ReplayFast.packedGroup 6 0x834028806d21f20e1497f8379047e00cc2fd831b1bee003a7c5c2d709f2351a7c4c057047d0b46381870716b9081e10382d105053e0e303828d0cd13df61c2828f0581346e038803704ae09542928d1a859713e49ec91370a4a0b2a7a4c21521021bac8a24f338a4a045278fc08d23652f3e5ce8bc1081a2f3a768c5ef045e3b426d8cdb10de13c6636990be9dff3dd47be92249df31c0c957400f801e01f277ac22d26d1251e029844091e314742b1466f82fe23c403680f50b723bcc337808f1dea1afc35886b702d616e44a381db00da03d406b82eb02a60d449be83b29deb05fc03680f511e219bc2dc8ef3011e02f4334466f8b723bcc2d186bd0cde238c05e4ef3819212cc2d085a321b61af433748f18b7203d4036808d11e212cc2d085a321b63bb635e86668943128486b89749c2f385c13f888e9dd30a3c49046478d761afc3234ee79dce2f4433a8a689dcf19cc3388a529dc308bc8bf864f22013b5e1108f989dab13e489b4ed3895e1d5a768c64f0c2d246e0bf891a9a7f171469f4eb78dba17147f34c6198c20f0a75ac7050e0e2a02759c27b06d9391e6d48e4720b93abe24d944e8f870e443e18da88a77109c60d43b18a2a0ec42bc8d8b02460fbc29d4e9992da2cda744c56f1a0539fe9ef80370c0e447267cc6570ce233e273cc6d90ca61bca732c3931c951cfe32b873f1a81398e2e28a209237246c1e14e5d89f212da726c09711fa06dc4c84e4b878641ec8354e179c2e3efa71ec27b28cd38ee3388c3e9c730a243354e378d7e47ea70bcdc9046e18926fbc27f266937c6377835e9bd301cc24b8952873f031c9ef86ed20520e7a6e0d1551a0536ee1c993eb0f45192636c86489b530e441b54da38ade2ce26d0c6bf063e4cd26cfcae117c9321e6438de693e70e4418a89f3238136762e091ea9b371b548b44d998442475a42cc6dd10b128861c991ea943f287c5104d978daa459a6cac39910a5048e091812b006d32563388c948f0f1ba43c349ab838626aa09ac0eb0269364e0e290b29a8316bc94a490f8da6243a657c65928c909ae1358d4084cb099481144a189d612823c9c4bb0f2516062c08cae8f2b1cbc3ca45a586b61692478c06d11e131162728c4488b31ba422c4c3981ee30e20c6c08f03193646301942c9b1f036c9b04d8d86063be26c5c57928a5273e17089ce9b131ba48934d878aea392a087c1df021d161e38385869b0b01b49ee4d8382de4dca3f1c6cb0fc520b627b882c9b030e1c8fe4d7fa0064f3a6bdc4ff201d32fe3668cbe8f6f1b2c3db4d5d8ce646b26a7c673241134fe2d7933e902b16bc40a4d3d8b7a492a69bc38927c122fe2dc88be9a6716fc9ab47018b561c02698c31d259d34b62dc92649a57199c33684fd236134a636386cd1571349602d8ffc9a47096412b832d058e1cd201fc2bd007d348614e8ff69a3f4e8c22e46b98d72454a68bc2eb04b534562d8840f0ade516267cc6c7109e33e441c869b1d31343e41b86c70b623a6433886a1106533a62c5849b029d33863df833299af1b844884cd18e5e0c1c34b42778ca6091c13b4ccf80f6028407d4ccd99f21bc4350912299870e2c3979048996b0e344d44cb38a2e25e24c1c38b130532be095842d0a7d3286840837888870e342214c9d8a1a43442c68c97822e4db264ac5b3251d324636391da991715c498f4c898bde4d32643d07b282931fe37485649187230c25984c101ad31ee36486cb174931de36786e51d261b0a635c5f921e6055a633c0852099319602e947c98c70a5410f4c619fe20cca62cc3a30636388262bc6c720e9314e1cc8a2c987f08bc61f4c4b8a3a3872623d3d31fc64f6243ec6cd0e0620cc43e92830fb217641e14c439aee174c2ea91288eb3011c2098759013130fe36688550e2220ec3dc8c3e988319cc11888370f6230fea358614987b17b434d910f0cd130ee13886bd23b130d61c991c71bce47ac43385d50fbe50524f9c9f310fe1f146fb87a2985f36c46f34c2b8b5e49b2613c13d06a930667e6872f0049305e17c866c90ef21dc1af4c1589fe0bbc60a81e9182e30641c58c2701164e1c829819906ae0eea614c5b12589309e17781e9182a305c60c905303320eec8be80710d6a0d5c8044c23812e48fc1da899098330bbc0f48c15182e0edc0cc90c6826713940994c178376505c8c24c158b72431a608c6bf063e0c7499a4951884e1892140c28112a2051c7994c0980b2428a4c1c35720dd259ea1b862083d70ad40f548f181ea3a5a45bc39107322daa3b4c1010ed11fe62768efe80ab06ec02a81b88fe7016c83c410d821a48ba3cac38920911e2632c8bb68f0f15f486f47798cea19c453047778cda0b0c3afc4f922711ce601a829705d2373237fcc57281d1b9e14783850585187e41b87b121da1852134c6cd1f2d098e30f8263130609a42ed8d2a84d33a241348d2c84c7259c13782631a7e176c69e461f8c3e397475785db1d4d187e30f86e704c239942ed8eec8dcf347c2ed8d808c3f453c7744601956a28248d08ab68beb513ca078567228916962c186e70dfd05060a0831b2415156e33f88ea8aab1a0c7734549881e3462231c43308c513863508f8889b30e340dc44598c02116432244a5811e13dc7a4445587060f72227c31b1b810fe69ec866887eb35ec6bf87211ab90f7e6fe83f50ccd)) (q (ReplayFast.packedGroup 6 0x1c42ff8eac8b07025c2c186fb22d626323bdc70527a11d5605980768e6b19c468a4583819a01cc036835f0b06125a37dcdf1019b0334371c57d1b2e0ce20bdc6310c5e478a066c6e3232a045c066923f00de01b446686fb238a05ec2b587348df71b8c037806d0af205ea371c75503da033491f80970c8623f4371856b0df51b8e4668f7510ce1f7c8c183c504420bcc37147358b5e433237dc3390b823932066d16501991b8e038806d127d15ee795899712f903362bd80cd01960ee4321807300e2025c47e8991072a1cac39a86fb0dc639044c3475580e240349d8473580e201bca3146559a961af470e464392a615f40368de88bfb1b0408984ef852a0dfa261c05d267112161478e1b06fa1afc18d81e920aa351a1bbc6c306ee4e320ffc1ff07c1113e2278bf90cb62ee2227c6550c9e2ed2174c6670cda0ba49c6444b8f6e0c9c35286ab11110d9633b9358869f17f4106862085d70e4448889051cf1075e18787b11f324a0442841418ade281a007c00f028105ae027807c8283116c320806d0d2603dc16f8c3900fa051400d804f0282152c7b081768283190c3208693187201b407b845b05be01f400d80d70282013c3ea816b02da075a0b5c1452602273c0bb4155871a0afa05bc08b23bd003e3208e03001e1f540b581650c86147467f85f4813b17145f7400f801e027410a833b0cc1027631e86410cd1003e3ea816b02ca1c6c85c400d80da01441068155001a01f400780bb018240dc04e863d016e0fbc987409d80a2003403e80c1206e19fc028800d00fa030481b820d013a003a008cd0b00223142084c1090b320baa176c59709ee0fea175c44f22b63dfa169c38506f10b2e37685651f421b0403341eb8d921b2c5f141599ee61502033cf67261d0036006820d016e08340334135824614fa089c525022504c63c3851f2421044e2918036816f014411f85f725a102d62b0851d0ba10036106800d00cf35849ec8692801b0144106806d001a002c033848b013a3eac447863b02aa3dc204ec20d090a08fa033c48b013a123c106806d00cd0276006800b09160834028806d013a09548ac82ed0226438a04ec23f027a223a033cf7918fd003600680671c52056479e406780a2083411f813105da46a410693d90c7601440aa806d00ce02347dd4067841a04c49ec8627016a02dc22f848b013a003403384e5026a02240f58dd31c4e384c7078da7089603b4021829d20761fb20f5c2ed028a46a209ac13105da46a4106805102aa01b444793d90c763dc2098c05102aa083403681311f4a095c063823f0c3a3eea098c20d22b2122c028823f022718746b740b7841a014405b8113042a04d2089c20d00a23e948408134816f0fc4028806d041a2844047815505da46a49ef82cb084e3eaa05ad06303d6503a033ce1f02b23cba006c09d0916117c106800d016a08548098255202a456417680671cee05ac79740678c4e019c05b84e5026211343f782d31bc237940898dea85a73294739816b1e4d02de6fc8f4b1ed2329427884ee816b0274245845f00a20554106806d065a02d46fc8f57041208fc3bd84270fea25d47af808f1422368405b40b5841a014405a908127b204d6490823e822703b462f40b588be189c05a811302631dec3fa947282273e9431d832d013a01440aa820d00da40ac11f82090226375a05acfa50c76094c313832d001a0274247848b08be01440aa820d00da39dc7ac8def01ea05ac11f841d084e02d40898e4f026a072c815877b101a1fd47a984e3026104d604784f9096e368468d413181fe3d640368f530bae3d6c27f813103ba201c1b280e11b8d04c66b4947f1b8d044e20e808b111e044ca0040b58dd604bc0468da1069e436c2eb8f5a801b0274247848b08be0b4c261832d001a420431380b510e61dec3fa81310c4e51ca05acdef09ca02d2006c48f03da04bc04e820d00a20bac81b8135001a08fc0bb90311f2e2caa09ac45f0916123c16984c305d640dc313832d01d607140f6812f013a01440368177206237ec07f88730ef61fd409a8365a8e63bf47a18f5309c60d92175c45f0916123c16984c3065a03ac0e2809d00a201b417582df1bf604d42f080ff1ec63d647838f4d09d60d92261c0eb038a019c106821504aa40548ac82ed0c4e17847ac8f071e9a3dac2728085181e31a2169c1c5013a122c1068df91eae03fc1698215202609547828f1b058e0bb404280e91d0613c47b442d388be122c7ab809d1bf246743bd87f512ea3d7c028806d026b0834508831f02aa08fc21380b79e920b2c490409d813a059479e409d813a3f4c7f08fd7091e122c22f80b7026317847ac40b781fa071419681310ef61fd40758109041a139462d9081164e348a04ec06d041a37fc7f08fd7065a3f4c245845f00a23f2c06390370c4e02747ab8f5f09d602d204ec09d00fe022c0b28fe11fae0cb47e9848f091603ac09a8f2e813b031c81b8627018a0224046808b1fc23f5c1968fd30916117c05b80b51eae027414c9130816b11343f88fad0985027605a8efd1b8e3d4c72782d3097e3d0c3aa809c826b071427281350e6a041472b4fe1829a059470c4fd7891608340369159029a3de43c34fd382be05947374fcb911e08fa7d2cfa51f5537ee6f58dfb1bf237bc6f282cd02693eae02890e29f4b12142458df49f2f) (q (ReplayFast.packedGroup 6 0x17044f9457b916e2b5c5b58b33165e2c742bd8f750b5e21743528a7b247a4a0c46781ed0ce2045c6a246a5854e1a925b5c6db054e2cdc5db8bab16d64c447ba92430b5e21740f692c70f8a224c338836b14922e840bf8d9b871a2b9e05685bf03752b5e5788aed15923fa456b94031442398c61a85c115d619c46a484af15cd365e2e291749b0738f488a4d8181d23ed26a2ccdb165934f610a93a292db16cc64844258b7e1092345c6890d16035a45bc96d15ae25b445b8b1c9a5f1a2489d84f50ead25b674c839112da2bc2695c2c11f463e22692c22d20ad237e36988de9a47194c5d94463822a118c01b42fb83220bea68dc22b045a2a6a68cc2c91d61345608b8c9c9a172b24511927d14f5327666d9275088517f62fe8a9c992b0e3485a41e583ca15a22fec231148d006600c85fc82b300640ac4c6980323c7a05bc019016d0b2e00c82ca8227006408940678032019a09ac019026904c600c8130876300641d84c5f803239fa62dc0191a49048e00c812298a3006470b4c3980323bca1cfc019073d308e00c8d2a983300646fb48c38032230a60bc019182d304600c8c10894b0064252410d80320432607c0191e9d0a0600c8280964f006460c455580321552003c019000d284600c8dfe817b006405e49cf803251e24d3c0192801265e00c8dc88dfb006437e4995803247fa342c0190d091f9e00c87e69323006497f42fb80320bea4c6c0192349261e00c8e8c930b00646c049818032451a4bec01924450efe00c83be92a70064508493d80324ba21d2c019074924e600c8f34925300646c1491180324f7a482c019270d23f600c92f491cb006497c48cd803234f2447c019111d226e00c8e969113006486a488780323d82439c019202d20f600c8da4900f006440348058032436a3f6c0191f991ede00c8f9e81af006406b4037803200da3d5c0191ee51cc60bf858c8e430be46a3470b8ce624e237dc38b0b722502371c3c104f60bcc46346d5a15a1a7496346a59126288a321c5b3081e1cd434d869d107a3462318cc9523a1184611785ef061a4a1c903460b8bde4a1c3d7917e8af74fec59a44858ade32fa219c6110c164832212c38d015a13540de849b25cd0dc62ff93a886a70e2c2df8940854f1c0c382893d1762066400c8703127a0a9c3828bb1132a0dc421285b50bf2145c2bd85a3096a4bd41a980190e061c145d8893d132a0a9c1b884250b6a145c2d184b50bf215ec14a86311b010dc600c85f9095e19b414a837123ba044a1b8c019095e17e4336829523b2027c7e28371086a1084a3744258e061c145d885b90e061c145d8851d0e0624f43828bb103321c0c15385f90e0a2ec44b585a286530e1424242a78e061c145d88995127a109428b83291f8a107c21982a686531c0c49e870517620664381893d0e0a2ec421285b50a2e2edc2d192bf0ad6190c54f832906fa4a8c1c28af1149249f48b58bba86531c0c49e8705176210942da86d322422dac28b8bb70d4a1c24350827b051e292411883290f564d92321c56b0e061c145d884250b6a241c49e86d322422edc38587090c62190c70d8a49153e4e0c2bb8bba8c871afc18d91bf0cd118c648381e90b6a145c2d186d322420a4c1b9866522260ee204fc01923b2067c70e84af06ea305c33590db013e4662311c28f25820b5a212c7030e0a2ec428e870317561c145d8893d266e382c5dd93110b82109454f457b886e44ac2a04531870e239475d451189fe43da212c7030e0a2ec449e8699084a045ca14915c884b1c2c866435b97524e445da43498032044c7f28036854f006421e91d9033e0a9a19cc6c305f3006417c428b8af21092097c12f11e103ae2078b60819f02847be40cb84f60d2204bc0192376382c145811280e71c147c64071803202b422182fd060a16fc66d81bd016e12a49e34019a2d60062037c6710ef5018e1108c2e80531cbc78c40198dc6006491f40278e5e517200cc6430dc6009c039807100de025c402801911fa0d5c4d386b91ca60e3c6ce8990803347142d78805012e009c039806f005200647ba885d0f62204403188cd0daa4b8c44d838b03f6032c19c917b0c6215a40b4850b0a3a336c2978981087615ec31182211f3224a473389908197025c2e0802703f6033c06589911b2e17446ea816922ba24a2031cf7510b61eec431884510ba204436d91c50b5e025c443807300de018c37d85310a161a9c35585110a1e26441ad85c11f8641b48f583d509d203ac1cd839d18d23a0c3f784491c290d6e36d809700e601c403785690dd2261c1238653269a0d6c76546fb804e045c0fd91948c8715e46cd4635897a3f0a318c07300de463a2c1c5c520d90f962d785c519390d6e390833286ab193c689426b82fe36a20bdc3871a8903362c284b680db0e44a188f6e8083088468840278dc603342c1835b247e23340138097045e2614110864300e201bc036826b0c42462435f86b7130e0d5432986d925ad009e0668583119a0d6c91f8097065a006401386fb130e194c73c86d910ba218c41b87b1108a0c947cc86a906160c44189892913220104688823907ca18cc0bd863487cb19dc774417b812e261c03886312402308a020c0970ca62334443807300e201bc03680630032009c4c2823f1da23a846978e8b1c0e01041f2817b0e621dcc76d46fb80e6) (ReplayFast.packedGroup 6 0x37ae13e9325264d37a638b82be9bcb15bc5394de1885618920c7c1e120a904ee0c7813b2755375e3ef92609ba715bc5564ad39f3249a4568419d833a2b4c2d086c110312b4e0ce85a29427284c5694dc9a53e2efc2d68bda9b8f2d142d98b3c9b4f16bc5bd495192a2477498990f29b4b19643298b528c8319643204da18ade2fa26cec56f155d191632c86ef0c89362e5e985b317c936262d885af15e536062d78b809adf471c7814d598ade2c1a6aac0c1017e030c0fe83bb164d35162b791c684fb1ba413e4d238cea494a685c51526fd11c69f88d5508e23cb2667c5b11679328636b872494e33c2c53846d599421b52653c7af0f763ef2650c6a30a5d066e089819b0f2d1e3e3c78a1a87b71ec497141f78e5e0f6c1ee81f70fd931fe0b1816907b915068408540892b12548a54c47814a136a02dc05700b606fa613c97d037d23a62de88e8981f223c6fa4ae9827a04845744c09822616725b1c61d00cd269e35b8c268a83095c16f82be886f007421b89a708461b440058fbf0d7a1adc2a048af8da217e47b843f9a1020fe229dc88f132e3efa007cb63001e22bc29d800b18221bb4368800b0bf2306c7b88c190d8610bca25909f1d2613e43344b639a22003a598c57d23d92a7e397838f079650ea4d3c00b0c4a188421b8996927310847df48fb8dde055a457c6ef02ae003a3c7cde710ce1f7c42e87c5072630bc9eb90888f13045c3484495801a1252348cb3102f5198620d89388ca319c447d4647863619420ffc28f071e0b4a007c1ff070e003c32c86530c720c6c2a186ef0dda05142be8fe90c8e4aec8f5838f0ca3328498c41ff801e18e4328867703fe003c37786590ca62e2c5a9839308a23fa495d46518d260bcc0ff800f0c7219647f486d70dde194c5c58b532576329c84446478b821714478865317d9191632992ba8c83194c5c5463da10240dc15f46398cb218e231dc38b253507fe1ab92a90c7618f41d483ab03fe13f427f92288c7b4aa40078357188d18ee00785428c73194c5fd456983ea0e2c2dc819300aa02bca0b44c18a3a13022a3c1f507b9150e32c865d1a45087610e866a83ff1cbc00587ed01ae3d740ff453f8e5e08ea24cc38b227d116e28a85750a7d116636985170d850ec632c8bf0809f10b424c804f0a850d164be80d7107a333a145c3ad075e035a0b9c7130d2d003e00781358cfe115c2a3412b857e3e24160412389ae302426d400f801e04ac33b8123026a0f542e08e0c8257003c70685790761003e09585c10246003c33b83d50269003e0a2828b04a61164005834521d6244419d845b001e05ca1a2c12b0dd60fd40a2828b068a152c2a3c5ff1add0fd635e85530c890d1663f863d186e1b0a145c12b02461bac6ac8647115e04d632e8788825719fc375800b08b204ac0a28c0f04a604d4322854708b6003c61b89a70cc20cec0b9c97d024e05ca137c107203904ae607800b028a51a42b0800f02560cf48b6814990e61a4a095c00b181e05142b0800f28d2094c091812b12fa05d2095c1170f1e04ac54f88cf16c504d635e863d0ad104ae1fa826f0ca1048e2b5800b1a8a1b4c28a8d81076205246c48d8b0c7204ac8298d7b03ba0c7448881350246014c9ed412b8da60a2c095893c8293190431d8c7f02920d1488990528763002c22c81451b16116c685825304a2003c1d8812302ea221c3484d0b828a1454375800b1a164e8c0f48603076216d49a44d819c1a3516377865d0cb226fa685c6472631303e3758d0c96d71b5c2d485c51f851a4638a8690915f17042ac88ae8a83316c2a04a9f953e195c5604b639756195c5f24b31a5124572165c147059511561d18454963b3e64700908895d709447564ae9832e3cca56bc125006d05660928158959316c42d78bbe942b19dc22849f58e06402a491c3ab01ad1a961c2940c8c17147c60745fda5c629122bdc7bb261907062bd872f06022bbc59a838b03822ed454e82a7175216bc3058a470bfa19cc24e460b86062eec1cc860b118e110c13d82212221182e5da82a7173e19c4117849c8a6716ac286853320bd15ee1808bbb16d22cd45778bb5153a15ec7f48ba88af71b241cc82a70b5e15ec3388673173e291c2df838d015a248c5d784af289e2ee4305850b0d4a3872491d3770b8a05fc91581b68af70e6436f82a71b2e21b43938baf208e17042dc826b1b550c062bd88dd1246285418093fb137e32bc54b4301924628546f3885b1ef627d41cc8ac927822b5c2dc8de710b63dec1cc93c115ae21743e2851d06012b5e6578a98959337542e083991bce216c7bd885d0f8a4f045d685b91b5605fc48b8a9a93eb15ec4918a151bce216c7bd8b33165e07ec564838f23d64f042e08b310b7236ac0c98c1d13ea19643218b2d118e342a564cf551a1528565db9311153e08bc8c149238af60a9c5788aed15922ba4a018de70b5e2174491838f112628540fd8f5492472bc4a018de710ba1f148f585c10b8a2bac2dc8dab02fe245c53848b78dd217d23e1c4b50ccd15ee7f48ad70db622dc5b5857b1a8a1f0c9828dd50dea17042e2885d16c61f142dc89231b551f0e6c08b1d0f8619646bb47c38b8217642e287c3174605fc2dc8daa9b0315bc58e4d45974a2d948e98b1d862a3dd46ea8eff190e245442e886709e61f143ef94510f4642241648d808d4b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x344438186d720d621743d8881d0b8e0dc422c84550ad2315c9fc8bce8ad3003c835885d0f6220741b8845908aa003c54f4459801e41ac42e87b1113d1156375870f0cea17fca278aa509364bac9fc86ab06163e9422c926325ce2f1a1b8c8b30dd61cbc1ab81fb1fca11542b483708b8f09dc68885c711ba27ba5e7c53f199d2a7e7e18aa493df003c835885d0f62344444fc89f192237249788dc727f22a942d98aac913f003c835885d0f6219d43978aa527f23e941d1c3a31305171e533800f20d6216c7bd872f13063f941c785c71d6e298213bc2770de317fc69e46a1881e186a318d4571922281c2d98a0484ef237413b461f8ae630a2300ca1b28aa28aa13bcd1104ee18e43228de710ba1ec432c865314ce2af49718b1084ef4bec68882770d463cdc6b781418282186c4f78d9d1b4241ac42e92df0c3e14b452d4141845a08bc0a044158dde2a5c96f8e0e804b07ec01242779a2209dc31886010b8e1052300d2fb0de2217441b849920e61c14350860121d22fc220ac72f071607ec1f080251a2e07ec06e8171082918c6688849904ee32422e3c5b911c615a224ccac928ee4cb220acf3f1afa3d7c8a184988813345c74742779a223cb413b81fb153d09de97d86f110ba1ec42e3889f1e5a2364431879b05e615a43188bc7082a117c2048b6b179e37ec23b82768b8f19cc7d386711cc1105646c86f110ca20c442e8811178e340c025870f0b8e2dac65584c5082915a6183872f0ad23fc43f685550d623f2a54fc72f0716009454f83e09cc3384c5024cb18b9e469a64fcc9f196209846124dd38116023c2d04d6f9c9a1bcc42e87b11ba64b8c7c646a38ade2362318d09325f61bc442e88370f62204431886a31a2639845818aaf24d6296a351c6a31add18c6378885d102223642818bc70ce618c27f8c38b22ad3e061c68e4e9813254c6044ea9814e3aa271ec38f05e6347209ec0a7024e38f208ac38706360654090813d1f0204524ecc67713b13fae2fc866d1daa24827f2c38b06ae07ec1f04fe186ae04a40fd863b228605f27ebc5bd003a04b4728463b8b7a18ea62cc35718b13f4e0a281769fa307ec1ab916c9f9b1b4449e4fcb8966199a7e1c5b119213eee2dc94249dfb0a541df4de19bc2055a351c6a30a5e3bf24cac6e913293ed684093329f5715c42814fa78ce219cc50b4fa5967a19d45154f9f8e2e1ab27cbc9211bfa0a5c06a913686e30dc42b3944e8eef0a343bb4f8d8ade29627c4c15f092d3de64de913d0cd505d662781749ee712a406b4f6b855a4de49834f698fe64c6a7b1c5b10b5e292a19ac6db062a0cd21aac83706a92d361238b4c9ec308b475648f984f623e21a7c34f04b13d7e0b28d7c8c6329343188a569eb71c143838a28977f0bbc79d435b977e0d6a7acc6c920b52b8e5718bfc9eaf1c143838b229ea719a43358605096d3d3e2aa86689e5b2c64796473985f21ce401b4f3ba4723cec2cf4f4d806e12d460b47c39ce6023417c87c3006d3d2e17782e70cd13d2634d8eac840f36a47988f6e820b070c0828187210a081a7a1c5af1641171e2f185c707a93cd633887109e6716fc25791a311853cc613d817f18753cb65e9867514d53cae381870517ed2f1e3bc8bc69e3f1704670c6770ca90ee61bc83b906f207841bf4ccd937a3a8401a8ce08d331a646664f1b9e360e641ca8b1e9e372b2c1c98ad89e1706642dc8523096a168a783c0d524913c1630287398e723a4a670c6051d31277e36f872519c222024dfc9bf0ae6277a781c70326553bf6381870517bd3bce1ca930491b32364338867314951c2e3858b9b0cea29125dfcef31dfa2f8a46cca590cea2efa44fc8d92216227a77ec409081a2f42779c40b081a2f0a774c9b51db715547394ead8d923e9a750c45d227a26f406a821c9d334fa433341e58d761b040f481e49d2f26d40334e93895a19b21f6c4b307d93a363838b569d174bec3794e7f893e182a426d40f1379182e2ff884d0c1600da73bc5bd0b7e10e269ec67f1a7a503a1b8c67f06e118be73b8d348c5718ac316862f1e6118ae761862b1d9d39de761846b1d8d37ee6fd8af69ce719a4335808f05f1395e02e843e800700f401d800288e311c46ab8f3d08d63cba3a8c0d50ea1184e36588551076103430986a72159393e2dc886a943316bc50c44cf8802133a726c56f160110966818503022e1092075c40b01d5390609c883d2186035a71ec07900c11e7e7e8879e9c5316bc5034e278b622ce270fc5af14fd192612386489c2f02b46e24e1584f65142709c22f24d134869188156824b04b40928996927335cc4a993c68dab08bc1168a028c8719d42d984090da90fd637483f486031bbc1804097a162025a2a1c56f0c8501c61c68070889f150c22742eb8db20baa270c0db1a4104ce34c84e081c7038c0994623870a188a2fdc5fb127107ae36381ea84bb146412e4ce98b5233a26e2c5af1b891dde3bb86689013138c404498da69e2632423c703108d273e04489ce9187147446144e18e12138224ec7070939383e70693e293234bdc4c84e0d8ae64f9a703cf271c03287c33988169bff0e547934dfb881a2bca6fcc40d08162ce26fbc5af17c937c62d78b00886f16bc52c44238b522d0a0acc00b085616f4211843702b200da212c401084937be68184cb0f9e1c022b4c0bf0ad1) (ReplayFast.packedGroup 6 0x20f40568429276a24e217dc0ad071a110c0a0ca01214d03ee378844e80d3196430486ef00520d7c07d8023021e0e1c17d8865106216fc25c83d70282332479e8f8f07ba3c9c20f8985003e00e405492c9024e067412c89351b861cfc1e881ed1d9a02040708099058e10542f2806901ca1d3a20fc1a1006a373412c868d1d1d0f7679e8f07273a35e47728f410d26176c05e8e6e828300a407d802307ae10a40a043d78bfe503c33f944f03c20a4c254897c828318240d0802900460e1c1dd8981130a23f468b889e81f718240a0830100521bbc1af80fb0ae60f5a07dcf05095e4664a2787d501f50f5e014860903421bbc1af814106020ecc17d885d10223fa41e883d7185238047ad822f1d2905063e0802907661bbc304835f083e0f740a086731c0214241e68e391e45107e17d885d0bfe19fc6a58c1c87bb1bbc014835f07660bec42e8837083e0f742be8f24883f0ecc3048fc508023c9c5098e011a2507861c385bf03c10ffe20f84ad029d0f76a0280290c12380440b83ff20e633d41ee4c1d805218241d98e0707ad2c9e21f8e5726e12bc63d887c5192d28062df80a923cd1d462ff868b264110a62df80a90851192614488c68a2306541bf4419895a00da1ffd07320ae4534965415d8b522de2087c38702ba1af408743dd90ce1f7c42e87c50b5229d4540806d151907860ce83a703c10f5e75a83d1a54e33d49a943498b724b6c1a443bb895a106430283fe8053196401443a7832a04840dc40fb9d4211c2014c38b1f8600a407d42ff8b7e376207dc1fb01f50bee83586f70de61b6c57842619e92316a07dcfc304c203ea157c2fb1ef9098605685bf282e0c0c7aa8c1d118d079e3978f9082834bec79b814083c337343348295006d0676093937082bb12bc75d413b8cce0a4c7b9410f8b7e12bc6a591bd0332067428840fb9f86043c012c1fb0e5e3e444da838b004a0e9c09d80c301460c1c07d890502ca33fa09dc3a7136a0e942aa83d6804b16fc1c58dd90d6a1cbc01289e7060e0644593410f9f861cbc7c889b51aaa043c7a5802505fe04ec25289870ccd04ee7e186ef0e5e3e440878f4b004a27dc4da8d550c1206842df838b1bb21abc35a8f9307ba2c9c0f181e7037201540dd8d3b022e0594090809104c2159439c8445043e1ab413d813b1a9e1424835900110ba2804736413b9bca19246ce410f9f861cbc7c889b51aaa16fc1c58dd9021e309c1dd81f50276331c63e85db198104ee0878fc30e5e3e444da8d55184e0eec0f0838b0b7e1d441e88dd90d5e3e4c69d8562821f3f0c3978f91136a35540128c211f861cbc7c8810f004a27dc17980a9012226d46aa8609034216fc1c58dd90d6a3e4c1ee8b2702761ce410f827b190a38742df82af1a7605740bf86f710ba1f14408881d1882332c5148a2f07ca289a157cc8319c6176c66e415d8dee217470e86af02ba36fc40887a90c120c047ad8673055d2c9e3978f91136a15541eb8b26821f3f0c3978f91136a35542df810f184e0eec0fa81e1282d043e7e1872f1f2638747c889b51aaa16fc1c58dd9004a043c610c1f50aaa0f5c3f6410f8d5e3f0c2df838b19fe505c0878c7f0ac5098664d8cad04c230827a5c1e91e960eea1fdc4591ca20ae4336866909f20fea7a4c03523e9325e82f8c97122d3c5e78b92dd000d00660cc85b91c16015400c49859e92261220ac6ef082a4c427e1d4411f853f2e14793a49bf737ec5eb4fc38c1235627d5ccf5144d35660d0827695e335642b987c115e13d863398f6090f702f444d86688f2f1cbc1c4879690af215c78f887a9f4f100430b4f858d9219cc1188f849f4b421c88a4d3d840e352c3e686771a7915a61c2828f01be1b9c4048089015623f44c88f070ad138e683588670fbe35dc2ed83c2814b12bc2db88e30a3a44b487a8e1d03c6136c05286fd0aaa38e27c6d2251e3e47027afc28f07713d6e5038d7d14113d2614a89909ddf170432a4c298ce630a23cbc5b7095e3f7435986b10b3a1e5c6a581e3188e155275ac6c9106642a475a82311eb53a4e6b289d91255027e25782d70c461af404f4e71851e33b47c58e7107493a366a58e1d1cc319dc9e44dfb8a862fa26bec40d1f5523e647c940e9adf216c4338f7b0fbe41843924d3d910a4892681c7031d19333e18d8cce99f304d43224ccf99da4a1406f4cb1871e3226179873c98c716142b34c3984f64f3234cc5730d3130a68ea8ef52155309e06882e71e9d1a663388698979f08c4855469999f2102c34c4ac59566150c5544a9fa38e2b124f7c6730ce228124e7c143196122ce3278c88913f181c631419b803a066a404c6051d25118e2d5938084bb0974231473fa5e6309a39ac3e71011066e062819a8c231b3430843499ba60d22084c1e3021118c62b7873e8b8f030c61c403f9dde00fa2b4c0f3139d09dea208276874716cc1d144858606037a22cc2d71f1612da1d1c67125490bee14786231a721a9427c82fa86e33fd46b242779a220dc41d182771e5a515a13bcd1104ee0dc41d18f2d001e2aa477a85b108ab04cc7a48c568747237413b837108aa003c96f8caf0c6219c439783a31449115622a800f20d6217499687031125115600786d7140a1cd4503437184ee34441b88f2d158229ac5e9822b08aa4ad465f856b1fc111565608be50b6612121b8c277001e)) (q (ReplayFast.packedGroup 6 0x16fc056838d19b606f40f6891a821304240dd443197fe0a8e56182a31f321ee43d88430854708745c88393054644543e687c508631f644ec42a384420a8c179827b0536055453642a3843a2e441c983c10fbe1b3410e8b9107261c1c1e08b1d0fb208843d887c520be445448b811704f605fc2188711054629b464a8bd50ce23222218c27b0442307464a939b17f210c461d8c2117cd276610e8b910d9a1c1c8448fe917ce16bc3888cef043208841548a6d071a27645ea86711a222fe2677c21d17224224179827b053e29b41c689d9057e3b5c5ea821d17220e4c3838ac30d9a1ebc3dc87b1208e1f6488a908904f63074388829f0ce229b4644d42317f131de1c980ad13b21f643d887c520be488448b49d9a82a42240f682f315ce110c0bf8d98920b24145614983851e46ea482c5b9043a2ffc5c88dab1b5a05fc5ac91d7288e0c3c3e387c50f7e1f647519089162e1ae612f8fbc88971b2c225468d84f6088410c44359f960e921d5c42912710876a20821c824b04940ab43078dbe0e646cb421d94da2b0c366830717aa19d460e821d162e0eac97143e18b8a480c4ec8f0287571ee4388870317fd0c1e18385bf071629b410e8b170e5e3c64a12868d17f219cc5ff83ab004a2d621d5c6df0732365c3938bf30b82312a183c5a90b5e31dc5f9421d8e5e31645ac8ac3061e2ffc0fd8357071627c44c183ab07c20ea41818905060e29b497587af1036155446f86b9086a08745f38fdb17e6126c2e281f098ef330c5f34c559d6a503a629c6cd1de11b8637086dd16351a5e2cc911889e3010c080808300d613c416780b90eba40bc3a181870132161425c84b68d1b1b24677465f9ad230520fec1fd01ad18a63149439045e2832314d43914d1166e3778fe9152d15769eb873c8aa71b7c19993c310a5125e110827685770e6466b423987060a3c1818d8d1efa04ac8b88f4900ae084c1908fb9182e3e2c73891488353003c96f417d871e3224095400388d6000a088c08f242e044425b8c1b1a22035406180d309f23fac6658693056a1cbc184411182fa1a4c32f86210cfe35540be86970e561a4c32f8fbf022210ac0ab41118222485c0be86930cc63d7432f86211f7e017c27c86830d2e1c54a1f843b035215ac02f808f0da2508c4be82fb0376254c05786290aa636aa0d4c17d287e1a4c90b86970e56197c7df862100be06a421d835f03b23cfc76482671e19076624789dc8353023c0be86930cbe18847df805f242e3f32088c17d0d26197c3108fbf0da2166c08886bb222605f434b872b02ae05f434984f90da2197c3108fbf0b36044404786930d2e1cac7df8683287e0d7c4be81a903be15f42ae855500f6125a0d4c8c3239e06a462a417d8da205f40d5c72f1fe105f615d8d11047216542cd8e11242e023c36892db033207647a388e51d2217e460d8dcf287a19a402f8fd5189e1a3408e81ab02f9267e5168675167d239611b8235006d05f62fc808f0da215f40be4003800601da0bec17d127a21da15dc2390b3638447058d110472166c36882bb1c06197c7df8e051e0a044215dcd111e8e08e42ca86d1023a248211cc5f90c420aec38b871d047236aa435cc5314390aee15d868d1c9d0aee90b85f9183619a402f88e51e8d08e62c98d110d1e4274435865f0b9e3efc02f82bb09ee023c3688c4f133e08e463b855327de125c0ab4f058dca055a088c6c31f4604445084ee5a2d6055a771c06b010e13ac81e46d58daa2a3c1158a389d773dec75b4eb5a88a0682756d13d0d1d08f63f9823c9d4316bc5824c398d5230e461e4e93884e055a737cc951caf280411f4e398332455c35a8fb69ad71b346b545578c9e17bc31b45538aae154c7d14e2d90ba216c40e8f7b1d25381e5e98af7072a2dc2700c2f51ed53546032806b1aa11e4606d8ee30f21379600783b49907378c84682c0828f10bc20e8147111d0e7e840941f06f1051e0a38c83073e095a641c6ed1905373618f91f89b0f0e3c1c9817b16b1049670281251b0d33a62008ce898bf0ffc62f4d4b8bf2352a611c4f5184535e6381870517e1355610683f89a8f3efc310805f00cd344e5db85c5175910d6259821c8843108421a891099df1b2c3668aac99c7126c60b4ccb8aaa1a3a328c6c90ca1331e2008e2c99671baca078f6d1a1932b66b993c70802126c5494c858e061c1c5174c83863e4d0a63fc5750b020f4263ec5bd025a130c6774c298952053a610c5ab17e5151e2d78bea87570e2c1d58546983b16c45ea4bcf881a2a824bccdd1077d227e2d78ab0902f16bc5bf47ab8ce61eaa309c56d0c251f9e18d8cec8f5708c4756477797b2103c5f5413b9e9e155409d46ff8dde2a5c3c38d9c8d7312a410e4251828a1e1c09882510d7119862d78a5e89bb19cc5e7415d8b5e0572256c5af156511c633b875688bb1a2c334442d851a0d2220fc14522da05ac0bb441b8a3e00da1fdc5bd02520e349778cb312f210b420d86bd0a361eac1fd8776882b029c7eb43dd881a102c5b6402f803600bc21f84dc87af1b0403343d18cc21f9a17dc01d032e048498d4069805216fc034838d015a0bec7be810705fa04747af86bf1a8d0bee01480690c121bbc17d89f7060a4f1c25684a91ae60d7c1e88301124e11c422e8fb10dfd0f46034838d0c120bec08385bf023a3e0c9e384a9011e) (q (ReplayFast.packedGroup 6 0x414087906b19ea216c70f82791ef60e4c8c38f1f194110de0f38da7086e239c1c98c42856704142a38df719ea12b2156c1e710c20e4c40b403ba6de0ab49b782b3049a079c0ae82130972041401d9352855b079c0ae8213055a0412159c1e702ba084c082800f049a0ab6367872b1f1e4d4ca19842284f3079c536403b84561c3c17a846d0de639e434f92eb0f6a1e6c3d6827504f20ab41598cfd00761e42236c2f504561c3c42e88670f521ec456182b284270414109822b2659084e996810503ce4fcc17a90930e1e084c6c4846d162e2c744b4446d870e0c6c0cc817b06fe0e3c13d8e00842704140f393f305ea424c38792e3242a42ec3da8b17071e1eb41c3819921ce0df20f3c1e708da04142d39425159200a40078cf52659079e10985a703cd125e2d78a7288db169c109838b12823f6c0f3c72f1f264d3c0f3872f0efe3cca19ac5af1599084e08282990426068419a8c6b21250cd61a990928427424c10983530499084e30d8d1126a9041652d846d049a04141098335120a186c9aa446d820a084c19a85a711c61e5a21bc5af16890cd652d8be7020a169c7149477284a10da109c1051ec6169c65a8fdb066a003c24c885d0f62084c58b932d092e3e6219ac5a7005250945644213a1264bc401491171591041652d846d0956084c7ed9093020a0cd40bd8969071e35dc2e08982866b084c58b8a5b08da12ac1098499066a217224ccfdb20d625a20dec1bd04f648da19ac7b11fb64cb47cc82211a221262082c213212616149f98a5b1fb611b42558d890db61bcc42e885b0f8a1eec10e8b1707220cd47b78da9284204144f6421d83320a3c10e421394b611b42d784a7049a205c1098b05113e28640878b468427296c253846d102e14c410944a794b611b410980ad13e212ac1c685a700d244242ee85df0442110c253861b8e1e186a2efc70f229a177c9a945dd8e1e186c1c689f1221202b42d385dd0442110c253c4db094e130441e45dd8e1e453482b85dc8bbf1bdc7c385de8c37515c9a945df8e1e331c30d45dd8a3a051437f457b871a41ac732839310ba219c0f687c50fbe2b9c1e082f302fe3acc46342dd861e1bdc878920d1802219a109c9f11b4e4d542d782131be2043c5a28a191559084e2d789f111ce369c9aa84ab0426325422182f305ba15ec37b8d1d10ce0e3c3ef817b193a2d1408b90f1155915ee2d789b926aa177c2ee912d12fa39f2109c9f10b5e4d545dc857b0426083c1384bb993e24d541c685a70fe606645dc457b93e208fa255c57b1fb627c425588e78b5e2f8a255c57b102e12ac7ed8531871a169c44f853110c231dc2a345319fb609341c6819911ce05ec5738117071e07b41e187d90f6208bc19544ab8af609347ed881700160e347508bf90332239c573811703da227c87787b10fb20f0c1e2838f05e633ec29884430d821ad435d83230956316a5fcc57b1d423f6c40b8861113e28661c886e290c316bc5a3466182264eec01b457b8b4e15ec0ae93f3015a12bc26d457b801e19846c486591592344488b932d04422c5c934921507221ebc133857a8cc3003c4f880691be24ae46fb446d94b62f9c9538f63021e2184236866107262fe42e08bff143233846f24bff9c3a1af469e4bf994b62f9c36b92a71ec6043c430846d07263f9c43f87c517e6081c50c4bf3801e35da5f3c5af14b92f560cb852523b12ee64f8838d0b4e369c6fb8b4518ee2ab25c8c5af15b52d662d78b06962f16bc713442d871a0b1415f80a70859296e36785a70e56296c65a8b16884716bc2114b17a2ae4a9a52dc38d16b210dc58b8e290e1e3b847cf85af14b52d661c68f6319e64a9a58bc387071a21862d78a268e4b1b7c1cc872510fe1f14a288f3110c12b0e975832b06261f7c84585af1abd29b62d78a8a93e316fc1c689a91a4124162df86d11bb910c60bf9140843b0ca48dd40cf958630745ff8703043a2e440678a6d086209ec75a8d1117f20bd47c24431819e29b45ff890517e617143668c1d0e06184c5fc8673046210c443687110cee206c3dc866b064a126c961461398d63fac60d44318d9a1c0c33982310e224a5c78140cf97fe24145f985c508622d641c3821d172227c488b828f17f208bc9ad8b1724a2184c3408555107a033a309c43116b22ffc4828bf30b8a08745c8911717f208bc9ad8b170636386c0ca89f1051e0e1c30987e7071e307438187211f0610a40958bd505e619c4134482da18e20b4335490588622d6410e8199177229b41948904977310c45ac810f17aa06642dc86cd183a2ffc3818387053219d438887b917722fe4688822123563da25dcc21d172230743668bff0e0610c45ac810f17aa19d438887b9046249ac6108d87162d184e5618bb914da055c5fc8bff0e0630743098be70b7a342a60ec43116b230742d4810f17e52ee63098be70b7a1b4c0ab8bf917fe1c0c2188b5913e22b0c2278bb917aa307471d4bb9851e0e1c64a88c7140345c408e8a010e41184e5ff8bb90ada16bc0ab8bf90e06113c61d8a6d0ce6184a61dc43116b216bc5ff8703158630fc3388bd5021e32b45f94c218d9a425438881ed0f7246ac8ae4c0184421f7c68a49d98e2a0e340508c011809246e36687070e221f3424e822104d2445448bc2f304f60552371c917022e417c3d787b1208e1f643719114922f) (ReplayFast.packedGroup 6 0x3c61f88ec3007e376c22f84670c5e3b2402988c902da15e421d8db31cbe056c25c8edd067e3822058c45f008e02c40af814c8163117c0238ecb0162249c07840b187e213d40b585670b2a3b1c27380b11c12141c2ed850502ce397c0d1c1a51b6502c622f803f0aa202c47158053087505ae22f84f5008e12e42698ec71b66038427381671c12249c0584167810200fc6ed804701fe074c7418e75058e1dcc05b87431dba397a078cd3502be117c01f8ddb007a38d40b384b909a63b1c0588db301c23824078809882cf26f42ff8567120e24620afc54b1d92120476340e3807e376c08087450e8e1df43a18187008e073c0e68ecb1d7e13dc44d887301c505464d08e08829b249c69a414b986634d2071ceb109c23ae2058cec71a6a1204156862e80bb363c06d8446807f3b1c0718ec90bc2397c0a582971c12038c764803f00ba3b1c2f08f891cbd00fe02e8ec7007e3b040718ec90bc2397c058845f09d21394271850102ba3b3c7618ec51d72122c69a81e7059102c60588ecb03ba00fc7608ec700ba011c24584fb1d9a34d400580e701ae0b1c1f140ef8fd640cc2248015209502c676380e30bae3b2201fc0e31d9200fc76580b10bb2397a058c3731d8e02c470491071f5a1d2c5f0815f1a6902c60a680ef1a6900fe01f8e5f02be02c2078c775220d02c602e80e3080200fc72f80f11c123b1c69a80b117c103c60a68492807f3b1c07180f080133b342228d350fde1d246c780771b6600244ee8ceb10e218ac171803e81df06bc2e18db280bb0174071c16302ce397c69a8ec70386099202ec1291d9221d402e8ec102d634d423d80e312fe15bc4c740e39d9204a443a9311022e038c98280ef1d3e2a5c085c30d194e43ba077c0e3008e107c0a2900d27a6076ca138c27076d038e02e8ec11d9205ac69a847b01c604a443a89bf1fa2328c0e0802925220d6a071c05d183502c60d187451cd638d202ec0b11d8601740b38d3502c6054472f8e0901c63b1a02ec0b11d863b2402e8d3508de03bc76384e50bc2039c72f810b0fea0cd2085c4b901623b0c094897508923b14004898900ee111c6d940ef81623b0c09493cb07e23b141598db3035e03ba02ec05d008e01f2058c297016204a402e90dd0bf2017486e83ef0876328c08586e51d2502c6094805d21ba0fbc21d89970b7e27c41f780471946249c4ee80b101aa0b8c68f416b808e05aa1f1d3e506e7068c71a43358e9a363c164c1af1b650ace23783e909d645cc6c7429d9d8625d42268ec50ebe18aa14bc00b1d9909867f982608437038423a809882bb13a42738ecf130e3b2a07ac4c70eb1011e02383e28137176c76340479d8e011c2728ec30a96057476440479d8e026c0ae8ec90a96153c70480471a6a070c19a40479d86011c14e80d9017e030407b80f51d72397c0e2801105923ac410d8373052e51046f1415d83f203ba04dc0c3018202ec04d8e5f01ea057204dcebf053a03640e382b31a6a03dc75c82cd01363b242a5854f1d86004470442b39d8e03c40e1c54b086e3b0a023c3e30176030c06080471cbe221c75c81c30565011e023842381363b2212ec5e11cbd070e76380f51cbe011c078c5e11d9103be72f809b8bc23b1a023c3e308463b0c0778db301e2026c76080f70d2601ac76384e5098e070c75f8047218d070e07a8e5f01ee3ae4040829d1d8e036416681c70eb5011e76384c709ca01ac14e8585008e38d42cc84a11d89011e0238ec7098e03d472f80f71d723c4c166865f1d7d026e07880f51cbe03dc75c80ef1b66020476384231d86139403583e301b2030c029848f013612e425f8ec507e24e1434b843b0b0a38d429c81c31bb62564278902f1d9e02e43318d18813703c407b8eb901de36cc76384231d86139414e80d904ba3a0423a809a84bb03c41f1829d018602fc05d8ca3091e014c2a6854f0a8a4fbc83b83511b0a1b0c30e90a3087a31942dd825d26d617440cf81c081e302ec06183e30182108c76180f11cbe0576443815c81e334d421b8ec681df3b1c1f184231d8603bc69a80f11cbe10de2a780e31c11108e2a583e39d8e3b2c2ed83359cbe03d407c815c85cb161489b42b3a04634d2156c5511d9105760ae8d34853b3b1c14e8ec9054711fc766429d9d8e093476684831a6a03d42a58e5f04cb176c765424d9d8e3b0c2348ecc842711f4766420789da128a0f3c3e3053a198c758415d84ca3ae2065c51d0afa49c201dc21300760cb42d380cb070e043c0ae935500d226a4126415d8426032c1c38105a65e31aa065c2130076041414c8207019612bc0ae82ad239a37da0aec2a30197081c01d81e7020a05749b7842326aa0e4436f82f51e1e032c976420783ce00ec082820702ba4dbc2118391062a4d4c11882798f6617549ad42078076084c0f38105095e513c15182ad1b0209e410387c710724682156c4af07321c9433b86550cd6170413d8853210e5142151c03b0426079c0828f4305460b948af8f8c807700ec109810515fe043c19a8b59055a0e4ca088496855b00ec0f38b9084f316bc5f4403b807645ac13c42a38b5e2d2213cc213020a0a640878279001e151c43082ad11ce193c65982a284f3084c0828299055a09e415942ad92a2055a13cc213021e10dc1098105021e079c13c8861102e0ab444f823110d23cc410c42798426)))) (q (q (ReplayFast.packedGroup 6 0x1c7628ec307d213ac02687fb0ee501360038ec51d863824000805912ea117c1f484eb009a00fc6ed80ff00d6000c72f8087008e328c1049107194a0cb471a8ebf0ec23a0402484a30ffa1ccc10082051d6239a441783cf07920f4c1b382c480b3001c76283e909d6464a026ce091d86001c762803f1bb634d401e862f12ea1fc43fa8fad0e9a1d5473a40019c123b1c25c803f1bb603fc0038ec51d860fa403580031cbe021c02384bf097636cc7609059034a38d40e5804d01ce03b469a8eb902da0adc15e8ec91d623a0400082051e2901360e5803f1bb603fc76180031cbe001c762804d0ee640e48138ee3030e0b1c2c48ecb03ba201c27f8ecf059e0b5475c82b71d6101360e5803f1cea376a001c09b0005005625d8ec68007108c765854b009a0054001862f0faa36ca00acecb0a963b0c0038ec5007e00546ed404d8a963b0c0038ec5007e376c22f80158a9e25d402e8e08800f3b1c00a8e5f000e3b04026803f1bb601642a5854f1d8638242728461219201767d7919c80b3005472f82651d8d005600a8ec680af03447638d3501ce019402380571d7e074494e815d11123134758405785de052200ac0071d82013400a874517c205b469a4015800e3b0402687eb2066311400a8ec2809b03bc0018db3009a02b401f8ddb1d92000c6d9804d09a63b04296804b1d8e11cc25c805d1c6a040476f876f0fd2105c30481a1007e000c6d9804d09a63b046ed805d1c6a040425c8ec71d923b7c02584730a5a1dbc3f484171d02183c766404d89ee00fc6ed805d1c6a04040018db31d92011c0038ec1009a02bc8a180211a6a3b7c3b484b70ece02cc2c2907e809b00fc6ed80071d8213dc02e8e35000636cc764804705320164010804d00ae12dc69a8e810b0a11ec4d58e5f094a0b1c1448eb1040a0a0c3d0874901632f847634059800e3b0402c803f1bb6017471a8101000636cc7648edf0ece108c72f81b3071a38d4047803f008e328c26c871f094a0a2475890451d7e20141e986691ce638dc1d940078006001c6d9405980ba000c6d98ec9007e376c02380b10b2e164c07180bd0a5a3b04269905900b20382071c0b10b26165c02e80031b6600fc6ed80470072012c76084d320b203864c68328817b00fc6ed805d1c6a04043b580b10b0a0d8401f8ddb00ba38d4080818a81630d8427b805d1c6a000c6d98ec9007e376c02391391d82012c29680bd1cbe02c425240bd82021dac3e740b1807e376c76480031b6613dc89c8ec10a5a012c1b0805d1c6a04040478047058e0a4c758811f0ece1e7482280b1050a3afc10082050532201474089211ff102c6163836105260a1c758405d800636cc7648ec7034a0972029c0471865010e76485d71d8d00562a580091d95000e76380e1007e376c02180531d92000c76084730a5a443407a8753002a3a72001c0531d923b1c01f8ddb0086000c76284bf09c60a8c10d400380a63b2476380bd0006014c01f805d0ab205da02ec00301620fbc023814b011e00fc6ed80431b1e017425c85670d2e16140718e348007014c7648ec701c200fc6ed804301223b0c23384e5043612e425f8ec5011e0fc42f08e5f01de134434b82ed270a38d429e858501e234d4071800281e30fc43378111128d03be76380e59d9202f62eb8eca80a73b1c070803f1bb6010c07280531d8603bc760816d017a397c0ad8ec51c1212fc8ce8775013103be27280ee80a7038401f8ddb008612342a585511d96382400480ff0ee61d0c121910d0132047c76084b90a4e014c7b240ef898e118410d40e59d8e00fc6ed80431a6a170c76080e500ba12fc05e8ec481cb3b1c69a85c31d82038431780b10a963b147658f010ea640e4004c03f1bb615440a84007811e011c26980590012001c24489bd0a96159c1a48d911185002601f8d6d09a60fc402c8441001216e40774009808e016426983f10882023c82c800901ca03be76a892121423442072d2db11ca265c3104009808e134c82c805907e21104047803f0d2e4e1426c88c3051207eca11400789a6001c4c48f170aee055a003cec300b2134c023905907e200fc6ed845f091e15d469a8ec71d9a110401e80e709ca09fc03b8009000e1d1440580fd0fd6053414e8e090a9e4b6a05ec3f1011e011c04080e508be12242478ec31a6a35447638ecd01ce363c27280090e8a202c3f58449089a0054315814d09f238242a78ecb0bb6397c05e8ca881cb0fc401f8ddb01ca02c42a585511d9638240e98e750ee63eb43a1874b1b1e34d4029816d1cbe15e48cd8edc81cb3b1c0728d350af203ba072c0e101e23b0c272803f1bb6010c1f88cc500ee1db481787450e8e1d343f58743101a112400a814d1c12153c76585db1cbe039471a81cf1ac644d404c8879030a149c2c284b905320d8498b84391daa3e5a072c3f11d8603c4070803f1bb6010c03b874d101a13943a287eb089200540a68e0903be153c765806b0102023c023815f09f2035c05ec0bd058e039475f415f9d86139401f8ddb0086038403b87450fd611343158ecc829b33147d684e5220e37b471a8ecb21961a5a077c9891b66038407883f11d861394029843b097203bc764814d02a609720a6cec3011e00fc0238e090ac23e840bb84f7094a0b1c00881d110f63afa077c03f1bb605b40ad8e5f1c123b740e280ef0e9d) (ReplayFast.packedGroup 6 0x230a176c0350c0e0a3416442cb811e1062164c6691cba19b213ec6d108422d8a0c2c7111fbe1ee4187832b045628b2003c6ed0da2115c0c2827d0bee4c9c00381df001a223c19d8341018a444c8298560858317bc3278f60857b114c7e4841b0ac90aee1d2837a856716f42f3904103da15ac0df8e450122133a156c30d26b60e548b1825f0aa50a8e3888f59053b1ee4a354297832a202417c8991031e19a20a3c72f028d0a462f787aa850f472408b8071044251b2142c69f0507003c37942699f9e010493442658bde384c117864f220509762e28462849b1b34134849d0e220bcc11087cd27420afa121c5a90b8a4ca210dc6710b6230fa109c837045e4602108c3930dc5007611081ae800f00740034047871a011a106c38d08290826790879684030e1c1d341ff863e3baa0f8c9b51e9d079e2d581f083bf180c575419b8062066a002c6890009075e3cf803a83a31c1c0eb41cb811a3bf20e1c6c7212906f62b886428367374c60441af871a39020d1c33b1f69061624a92e082f30e4c61c415580824a82036c0411f3101460aa8a4500a22d9454d817906b22bb4971806d1fd231ec1538fcf109e05e40288b6502aa0d4c38541799fd22edc5da86d702f21ee443389bf0de905e654d817915da05542fe417980a206145b240519fd22e940288b33176e05e4576831b035e043c0d18bad03662ed40d6838708c506ce0288b33255606be0bc8aed02aa2edc0368fe918f60a9c385883310ba06b40c08bb4835b003c83541a380a22ccc0878d1280db3fa45d28051166616cc2d5806d173505e60288b3302f22edc0aa9331148905560aa944116c9055654d8051166605545768bb7072a0c342ad8bb3276e1efc0d187db1fd9068e147838501be04ac11083651f0505560c2815516c906160288c59166505560aa805116660c6c5da81ff030905560aa8bb300a22ccc1c289a906360a3c6768e1b071e068c44287df07820bcc0d68f7c83472edc80c8eb70cee2eb42ca866a82ab01442ad8b3280db043c5d640519536068c028818115d901465db839900a22d9403687af1f3208840aa87bd0f8a445413d8d8d0365055603687af1f3208840288b65176e0e6436f830f066609141158a45060634dc3ea80dc80db0cb43dd81ae80a3068c0288bb7065a0d8443f88850f621f143ef8ad31ede4224110806d02a901465db91c10b82344c2bf8050835f2edc57682bb0de22eca0d1cbb7176a0d840e0800f261208840d18b65035e06ce68d8a44835f0c0c221827683472edc5da86d706c2070400786f310ce1f7c42e87c5261208841c99219211215740aac27b05e605545224185976e2fcc0bcc5c11b5a344a0bbc7c51b0505b6181872f1fc905ae14587e682cf204440e804c82bf19fc9334057a81e0a2433f8f83289e17fc2ad8df501b625ac447871500ae22da0aec35f00b1054e474815682a300ec648414d9fd200ea0a5c51518fd052602c80ce828f1b442fc89671fe2184a09fc237023f17e474b40ff8afa3f4a07ec56b0df103d62008d7281e31ec470940ef8ca22172073cc5900510396a1a862081c70c6c98c40e18cea213a06dcb2b115502f65168a6f072628ea059ce9f1de64c42058cef514d608ac56040af8c52323204dc6291d35022e34588ea811307bc47a944280f717e416b8235046e516c25a803680ef0e4c42b405d8a1a38b202cc2470001015e08885251e75014e5ea84af23324f1c79980a905f21ce4148827080a33c4428e86e5109249fc6a4404d8a1a1092025c5bf071a02b40de8c94808f029c16040439c8645e415f403f8726379201ec6cd068500561ca92ec801b0514006941b0dda30441a8400d9a22000c22f820d001a189c22b8deb065a354400a808b011a0224047800b1b86355c77b8f391e5e392406d936709d61fc43f78fad205638641a38f27039a313200ac6d1001a17dc688820d1bd63dc4607400d9a22456481b80c7041a051c7df8d1122b2404435f8e2080073444a0d800300a2265c29d8fbf21e6083c245800d19a23ba44e78fea801b000c02889971f7e14ec107803521e60054368800d01ee3d7401e893d1fd500360018051132e3efc245853b042200d48798c19002a00343688d711eba00f449e8d7b245100f61078211007a4eb47dc403d8766044460b401580060144a0d89970a76083c33440098db21b82003c02b00620b2a001cc1b091e122c2138033005604fc03d91a71f92000c090920e8007078c34b85551bf90006000804d1d950006021800308be012c69a8001000e3b142448ec71d82039c5f0874d101a38ca001c04b1a6a011c7608213009a3b2c0238ec1009634d4000800300123eb43a580b08007011c76080071d8a005401f80471bb63b04764852d0096001c762804d1d960f9c69a803d0006397c20987e50fd21f843a687f91b1e068c71a404d8096000401f85590a9605e2023cec70002011c70485590aa20392023c04b1a6a3b34241803f1bb600f407380770e8a40cc3a4800b00020fbc0018e5f008e39d488381d31c6a3b2c27d941d00ae02da025c00100a601347648ec7000e3b1401f8ddb1d82012c1f38473097614b420987e50fc21e4a026c00302da397a000c24d0006397c763800100b2039c0264059800e3b1476189750fea1d340018e5f000200fc6ed930b009b054c69a40018002)) (q (ReplayFast.packedGroup 6 0x3a3449743d3829623cc74688d0879f021c04086711ca90f260a592f1005103ce07983b6876b217440e83b511ba0e9a1dbc8e1236a24ea1d3c81d0f8a020c0438373076e46d41d343b7903a1f1449991b506e50ed60a580e70e5e020c04389cb18e2237c4db43a9a882052c3778146874f31c449b43738106021c46b8c7111b50d9e0a580e7112a46d4446436586ca01044b2822f11950d960a58083010a0d944b280110166226446591ef124a0c6c10e8ced12ee257c1c785c517e50d96465814b0dde01fc041808523de249488b81251132256c01d856f197e19d4635895486b33fec84443519e0e3d4a1a3c6c91e690c061478e1b19da16541c7910f0cd5073649791171345052e8b588ed029627440e688250f9a0c048da8948860345ac476814b13a216a438286cd068e22e40e6882310de0e34180891d0102021418d89fb0b8a445c14787e713c220b43388db7015a26b20e6c083010e37cc4fd414b829645ac1a388b9039a08744a441cd829645ac4b888ed068e22e40418085236a07348f787c5022e08843ec8c9d06a226b21a3d16b11da45ac1a389d1029625c40418087010202144fd8df305ea08ac4104347a2d6020c04288ed068e252411591ee868f45ac47686cd029625c4180891d021e05ec4d689fb071e19d42d8870325590c068b588ed22d60d1c45c916b06b225240a58971043a274418089fa86b345ac0a589710106021450c91ef135a08841a8c5b11a0a19c468889e0868f052c8b58971068e25241c89410868f45ac1a385b10b5226b408789d0868f45ac03f8083010e02040428347021e274497187b50f5e1eb440d8d5d18e2278409289c0868f45ac3668083010e26b433a834713a21c143bd886f1f9e208c934926b18e208844f08de113810d1e14c838700fe020c04380850b7206641a38c7518de12cc3318293052a25f417d80550f850d1e8b589ad0cea0a6418686cd01c23f7c7e7811724d64cec7b4862513c10c061ca8083010e37cc83393c085770e34997420d9b522302104cf8b0869052e39689fb02961cb447689d10106021c6f985c5103e20944118fcf0f9a220c8da894918b2247436f93c10e460e3c33b86a525c622e20e6ce232369052e37d814b01e706642dc838b00fe020c0438081010a1cbc8908d2d0d6a31b46398c2d09ee0aec33180f32235052e7dd89e111da021c0408085129246d43e487ad1006357445c82090f2a26b44e0803b099900467f4801081d71af428d85170a320bb422c820d006d00460a581cd029603ac01d80cb00d202cc304834717420c0451f855b00210d1e0a5840d0c621a9c32b856f0dee217441b8617044203ac43387df10b61eec3e2850d0d5601a401480b3068e0e341a8926106b20d9435c939686cb2f5c2ad8b4086a32bd41a88afc86b318c432b856f0dee217442d87bb0a1a01a4014905d01e2054653e8a05043a2a8a0a5c0cb00d2052c5cb8af30ae63dd442e8af301e22a820a5c1510cae052a0a8c0eb019602cc3048301148205442ad8ba6829700ec34c40eb8076032c034802901661bbc982814b16da2b6c5b0867101d61b6c2828d090dea2df442e88011d5e13220a5c0690052052c519895715b22d7c1c686db0cae18c41ee86f50d4e143442e8b6f106e1f142dc84c107da08745bb8617107a2c7c1108e15057d052e01486090ce203ac2a18d090cae0c04518855b16cd032e065814b1fd2054409a835882a319c401480b30d8e495c92a905710ba219c42f840f04421f143ef815114be2c1c1c69261169208743bd8bde82a319340a843599fd2052c06580690c120d6431c8dfa86b300ec1ac81cd16050d66338839510fa2abc0e6c6590a85052e7f480cb0052052c5c085430c9a04d45c9414b8052052c36b80cb0ce204d45be85ef005243a4545414b8076032c3388d44819700a403480b3039a2ddc5198ad902962db42b78de710b63dec1a98b1f1e3636549e085c116de032ca2a8b7286a70e3410e8b6f0b8a017435f8462839b3fa422f8069016600ec09a81cd15fa2f5c92b885d0f62384c55441cd805201a41a3801117822bcc3269257072a21746bb87c50b8217145de85b9043a36ac4808b38802301a4014856f1bce217442d8865103a3dec418801115f223fc481864d06a22bd46b2870116d6132c75b867b039a25321a8cde710ce1f7c10e8f1b15960ed48f5941521120cc633b85c103da0bcc7c1835080234bec2b78eff0cee3e0c6f3885b1ef647042e485c110ca20c42f183952782219c3ef87bb10c6211403491e501124e5c0f682f3059e0d445e482470aae00441984351871a16e4216805b06910d1e52a8a51142e292c83583950ade21748f587c50b82171452685b90a3a382c6d5890114490d0e72d8616868323f41bf433f986a174c8c340b39fd202cc007803b0ce633d4648833f156615bc83987050e0e2aec0878a8681670d0c1a086e9068200a401d8673068e195c68682a7048a224c3de80b326ea29c2059c6ef0166166c9868e9e868f1bbc1a3859b25be4c421a3c03b0ce61374034833e868704d41a0c03b0ce60d0432c8454868301a4118803b0ce60cfc3268d9d153d0cfe6488ac4829f16fc0a784df01520b2a19dc3a912450cd6176823e866734ac15f4329a14a0b120a5d2ef08560e3488487c10da616f40a5828d1f061a0c176811d2716) (q (ReplayFast.packedGroup 6 0x5a142c0070ec902e600380b884d3001c3ae422d800e40f2106c0070ec508260038732839b001c7d941ad854e2cb41d18b2e8307292451f896d1481010e8ac80428297147422985cd0abd047e2058bce81e3295c0598bda810303c45fb80810b4a2ec207ec0f117ee02044248bb081e32aec0788a650d8e02045d889d701fa2fc408f800f1a22306c4748b0f0bf2109c20e842f17be09a45e692930592038410789812809047e07e8bf101e2299437786c701022ec44eb812500762f7c2b786f710be15f467380e118d62f3207ec0f101662992078c0f1076227c432988b717e903c60a58bf11a2208dc11a82210da202045d889d7123e2c3c608811e810303f48b58bf70cba1bdc42e87b103062fc40788b0f157608bc7368f991882045c5a88a6501ce1f9c5c4838f196e3d140408bcc81e3060c5f8916b17ee197407e86f701e221720c1d16b08be055a07ec0fd17ee15c40c140f181e22aea0a5c14b03073fa45ef414b9576052c55d822f17ee515c32c86730ce229945e680ad0ade48343558dc482971cac4248bb1081a052c4988b0e8297384c3da883b02be3b445fa40f387ee0ff4325408b851e17fc0458209274d03ae3279258813f0e1c2df89f1118e32540838a00810f045c0254083870e066478585f901ca259c1a0407f8d963e7203dceb7019d005659a915116d1001e0a5800710ba005400786f7035a3fa42b789c8802b001c42e83b4800f01ec0a58087044203cc00381ad1fd22722003c0870442027c03f86e701be03cc03d814b0106029c11686f50ad6001c1de821d05da0bcc1c2828f030619dc17183b90d7e0b5c4668909002a2722041c007077a15a203fc7c5000e020c0e6807f041a231203fc1cd010e0884079809f00f61f143d8814b00fe46d449988f71eea43bc2b581171a220edc03480eb271d0736043822101e601ec3e2814b035a07348da894e839b3fa446b40878f62021c0e68fe911ae49a4484422d82961b6c7f48908839b01ec3d8814b035a0a0c94688f2810f027c00383bd010e08740e688010f8a08b41db83cf07a508b60e68527013e01ec0a58007077a01fc02b82b0839b029404f4087810e020c40e8c710a4e01ec3d8814b06e6275493481ad121903ce0438083103a31c4293809f00f6001c1de814b1a2203cc1b783a713aa06b42b440f3810e020c40e8c71013e20043e28007077a0d941e783e2813f1ea47f481cd013e08b407982ab1a2107361108fe91002052c36381cd1a2203cc1e785b306cd073611088a311ae08c468889b6813f01ec3d8814b111a49a41928285112102160ca82f8810307b466d407b9fd21f1403f807b065602044cc83dd1266027c04289f1136d02160a5808100f62664034800f0656219c3ef89b311ae20743d8814b0106021c1d48221064a4534355870f0b21020603d832b10ce1f7c40e814b0106021c040808518e207341e483e706a2272c1d3828f00d2003c0568db886a3088403f809f06a201fc04f84af0f8a1ec441b814b064a0edc03486a909aa003c7d343e7810e020c40e8c710f8a001c1de83e28793021c041881d18e21f1400383bd07920f8e4ce821d07a724bc8da88d08793021c041881d18e20dbc4e583a98296001c1d38ccf00d10dbe3e2814b00fe021c04084af013e0edc03480ad001e372a1a8c7c5000e020c042836e839b0cac3e289f10c1223448da81cc865703cc688822106a20cac155c2210f52001c040808505550d463d480070102021445182ab85ea0aaa079c7a9000e020407983511116228a1a8c0f30f52001c040888b0657227444680870106207463888a90f8a46d4087889481e720743e280070106021c04289b7134631c44e5810f13d2354c49d407b90ce1f7c0a586c701e60d442d9807b065634441b3c8b10cea20cc38189e88657021c041881d18e21f143d887a9000e088411688a9111a49a48da832b11221e2444a407b810e020c40e835118e21f141b2822100f50d9600383bd1a220d9a03dc4b90f8a1ec41b2807b24d246d4489911711ed01ee40e87c5000e01fc04288e111820dcc7b7807b11890d961b287c5000e020c04288e1222e0dbe4628d5311e50d961a880870106207463887c50f62001c1de832506160d941b3c9cb043a0eda1b2c14b0dde01fc11b8235222e0e9c574853b02ad0d463e287a9136e3444110822d1146235c8da9117126508b60408085128503ce25c885b1ef620043e287a9000e02040428671079e03cc48489c91ede48944998677030608b44514183800e0ef414786a5043a0d42079c801079e272440083cf10ce1f7c3e28007077a020c04080851aa624cc079821d0d22228c08b8d4f11ad03ce0a5867110be1b1c3bd89b2800f001c1b280f30296020c04281830052039c0d68366830703cc0a581830751001e003836502960f2401489e90792052c079906b0de2194c1b743c981e6052c0d68183045e23ca0c1c14b01e606b44f480079a2203cc0a58e7906de17dc1e48f7713264c842be81830d0e001c8d443c9829606b41dac14b075339e4378836e86cf23cc8f7894e856339e41b740f386ca21741d483b50f8a03cc36987950b6a0ac489083b685631f143d48081010a0d9c339822d845a0ac2079c7c501e60f241e9893307bb46d446b43d3829600a43e2800f0e5e20047f886b30d620f3c1e991b5129e) (ReplayFast.packedGroup 6 0x41c36886cf034201f40ba857d0da2041c0d08109012600b435786b30a521fb40a18dbf0b8230dc33b81a9193e1b4436986390c8a0f520d4c6d103421b3c3148d43181905d608481070da21b3c36981a119ca0d7c2278c8d0afa18a43228d268213041c35a802d26320f1c170900906ae426436881a10e261acc3478109182a49ea084c6d10d9e15f403ec44f193d00b6083802d02120b7c12b801f006a15f436887130d9e1b4c00a844f087e33546128ead08ca3362016c2df0d5e1acc6b080f7003e00b403e825b061205147f18b310675042616f810704b642040ba86b106ae042433641758d6a45b41e38e2082130b7c7ea90990e321c6c359814524f645b40ba833d0211062e1c9909482170e4c2e280730486039e24d8470810b1b2c2e2808481430a0c38840858a1a211a028c22f0dba0ec4123830d072a02144fc92a1021601446304085872a0c3436e85ef0d9240649ac887f1102221411982290c1a1ec442887bf10861f7c31990ef020638c41e183eb038a001a028c1030cf619e41714015a2d60052026c0a1014e1f9c18d828b1c3602147c5402f9cca07b410d401582ae00541e7801502ae062c02880e70b7e3fa401781ad0352071c153804d014a0902153c00f260a4c442bd93fa838f0a3c04f404d80760054098885d103a204402681c71755090601d813110ba20443d88837001e2a645d188cf076e14ac14341c7807612e400a813110ca20c442d8f7b10ba2074408800f009a01644bd85c51aca132c5b58d770bd20b6c2f181c7056106a600a813110ba20744088a491482383451881a9148608e628685c519d2140a0d4c015001e043c03b81a8838316fc1c680ad1f2a060c08386b108860ca480f873f024e1dc20d6c0150262003c3978f911f2607045248a411d1a0174521418385fa1922094c1290e7d039e7f4801502ae062c098885b1ef6217c42e800f00a21b1c153803b0306213c3388ba1152a08e40d680e70fce156c10e838f173a3adc5cc4239802a32bc54a421b8726325a0c1c70b0305062e0598050820309149004015802a2ebc2d4818b153a1b34080831b054e0e1c10d8a471776055c2e280510ce608c4437809510461aac34f884b1b6a365a10dca9d0202263c153855b051e445c227809f00a2086c5cf418b953a0904080818b02ae263c1e98ba90da608e489043d382ae00545d7818b15de014408082a70a1a18442ad80ce84832bbc5dd8015175e2da42e282ac8317291c0ab8051153a2bbc33982650de2033a080c18b02ae2a7400a8baf00a216a408083e3173d04060808a4717760e3459a8a9d0b7e31dc0b68b6883830c0c7f2410182022cd20c5c157038104060ab8a9d002a2ebc0288673046216a424e4015953a0f4c5238585131e16e40ab80510ce608c400a8361021e0e1c0cc83dd1e160c8412081010a2e31f41df41018d9a0a9c42788130e221ee4028898b17520d6c21c8f5924be38bc2f985f10202046c0c5902f05550f7600a810f07b900561e98a4702ae0144118867317762cd47cc87b10fb2127401d8cc300290f4e54e80a5173e0f4c0ab83dd00a20f8e3388b35045e12721eec5b1173d0f4e1c2828f07a62da43978e3887a70ef410e43cf802201420bad01d1d2240d49d7817484831fcc1204321864213ba1e4c0d51f060a246d78e6f1ea50ede0078e1685430a847ab8832876b0bcc110842c8763184438482648137068404d43a9a3e217921d3c9670c250dce1d9811128150dbe33b88588593074c16441b3a4b606ca0f1c1e30f6d0c060988e8a843f091c53c41a38346087a15dc5f928b60a3c71f8c1912d50a0e1ca830d0fbe1ee43a083c10d7249a2106c7050f19057e07684e70419025e1c3898480b32e0415d8b7900b22dfc04b82830bf228d40af8b7d1cf2217471687b10d564bac54542bb80b22dfc04b8a3502be2df415d8b211cf221743d893f915150aee02c8b7f012e0a0c4ae8082812f01645bf8b8102be2df418085c10b8a2de41b7822105762dec11b8a8b0ca64c2404b8b2086df2e0418085c516f217044ae8367885a16e426083ed10790c0602c8b7f1702057c5be86531cf2478c6bb885d0cee0e3c3d886a516420dcc1108d1106ce2dea02cc72b00b224c456d40598e560cb40af8b7d239621dc02c42bb857600448b58b7e85771b2401d815f16fa0aec51a8673234220ec8d78b808577057c5be836f16fe193c39586cf0bde2a2c15d8b6d0ce2185441a883f1ef61ee47cc8b2106361f9c6ba8b81071e1b7475b830116f10aee1b782bb16fd0dbe0af8b7d0bde182436c864d050604c4683885d10b62db43d88f7b06de2c841b9cf9915150dbe0af8b7d0fce043c5c0838f1d6e2de21b3c22f15150a0e5bd8a350ce6057c6928b7c82bf2574a07944f0bfe057c5bf82830ab60a5451a80b316f61b4429b80e513290a0e590867f17022a2c5bf8caf16f62cac34941df9a522c3445a8ab8810304c442e800f0d8e20cc6488705010104c67f4800f0dee15ac14186d920d61bbc9888da1028a115c86981df245214741fa9053018a1244098436586a22d120c0ca23030228b400788970c62150c2868a2500a628a20d4c1a914450d467d58a7e83532cd40288b37035229ea003c0071e290d06003944c8657001c81042e3800e1e92164c0071d050ac6003875a8557001c39b4017800e))))) (q (q (q (ReplayFast.packedGroup 6 0x2fb4a07867f0eae17fc374813505260a5400a92990ae6159c91e81ed03c103c60ba80a9053206b40a18175004e004c0548299035a01ac5c18b09020e092c0788fe917b503c61868395257215bc8668dbd247a3bfc8f5811903de13cc16440a980d605d4013801301e202a407b810917062c245a581070ab6091c5f64109815203c4013801313e2506c0a991170bf2508c909835f00ae2b3c1fc8b4d000103de05480f100d62ad488b8a80815305d400980f100d603dc054810916123fa41758bdb17da15bc47c410981ee05d4013801313e2506c0a9805714ea0bac55b40f780d605d4013801312c22e0c56e89f102a6015ca2a8b8481e301ac0d68a6081530e4c0ba86d701524c2490c873d0442245a054c02700260d841d980a901e2194c0ba40f180d605d4013801317da2c2c0aa835f020e099c6ff40a987260c3c03581750026503c13d93cd04321f1411087d91a224224584825f01ed01ae0ba8011002705d409888670fbe216c7bd8863108a21743e2800f065a1b5c013813f015203c451b88a714523994844803f230e072416780e909e601ac1348c67204e004c10581870f4503c60ba8131027e02a40d680b302f902a6016831b070e0e047f4813f02ea04c442e87030d8e00ec0d680f1038a02cc419856f021216fc55a90cd022e07341c783790c8e0a4c14a860b000a02a439f41cd804e05d40598b8327ea04c20e2c1ad14c205d42b7800f0a8629340e6838f03890736016831b070e0e040ba813110ba20441bc89e705260a540ca814f080214bc28586ed06ee0ce433280a911a507162df8027146e0e1c1c08175001e1b5c6f28d5b0cee07b40ce81e1022a0be20bec85d0f6229845a593f9156904fe7f4813e825300b405685bd071a1c7c0c18935025104fe09f8175001e04c401381c502fa25845c18b2300b2071c2a1835282fb071409f838d02fa073488481c7007605d4098885d10221ec441b800f0dae1c0c5408b43050e30ac2b783b70d5610ca0e6c9cd038e2d2a0bec1c5027e05d4098885d0e0607340be8a8116760e8c5a1417d85da0e340ba800f0dae0a3c0be87e6839b0e340ba800f17b62d2c176856f051e1f9c71e812a838b04fc0e781c480d70e4c9e6836d0d520c6418b81870f0a40bc41481cd017219f40358636839f0d841c68175026221743e287b1001e009c3638f9920be088408b8071039e020415085a7005d073e0138175039e2e0c3388b6e839f04c442e87c50f62003c36b8393005e1c546b741c5827e05d4098885b1ef621743e28837001e009c55a8a8d15560e4c2bd8c390a922a8a09fc02d02ae506c688827f182204fa031d06b10ce1f7c42d8f7b10ba1f14a2392191cca461c844803f039e0b5407484f318cd009e0318175004e05b40144063805a05d401386090716018a013c02718d6009c68894412891009e0168175004e2d2ca2092911ab1009e55a802d02ea0e2c013806385fe3562013c02d02ea03f41c58dd9004e16fc5ed82770ade018a0bacab9038a2fbc117817483bf19c43818f59053a0d1a0bac1df01fa05d45e581c517de19c455c81e31df22c320f1cab902ea2f2c0e28bef0ce2077c07e849d169e1c0c0f1838d03be05d45e581c517de19c4364828f05da31643f3812b12162e1a0f1c1df157205d45e581c517de19c453182311e5602546b586a9022e3d64200840b081e005422d8bdc83bf05d47f49392838b06b488b8ab9035a2d3ca208b872846344434680fc835b17e41d341a9805a05de2df917c82eb00b42df917d02ea2d3c07e8b87072605dc53186e3157105de55c8175169e03f4a198b8682eb00b407e870313a64a446358bef0d92071c5318673157208c40ba81770076213c04a88390d5218642008c29200e05ca0bbc02d01fa4a444e98c6b17de071c5318673157208c40ba83ff25920efc0188c5e82eb2ae45c38703161a4b4c0ef830d04f105ce1c3831b05160de44f382930322035a0b2c02d1f1d056e2068014828728240598ab482132f1c3bc86731499041e18683950db631842a9930d0bb21d0496c40f7a61a277c3de867702ed036636b92ed163a3c3c8b184f3040a1e9a057cfc1072e17aa049c21528cd00b60168172808b034c0618cca805b00b40228357005a332400781070da21b3c0d080ae805b1bc40164045808a041c13786cf06be1b440d08c8d0daa27fc9cc80b1072a32e2022c26f0d6a011417082df26310116196802d0da21acc0838e91213206847ea8309275e313c06c81450f0e00540498c03181a302c6038c1f008a071428284790131024e0838fd5275e3a4462786b3005a05143c38093002a1b440d0832d05e61b3c07b8c79190218a436a8481213602c207bc6b3005a1e1c00a86d10342426436980f7193230c462e848108ee364c64d8c930ee605a421c8743189212e476e40f78d6600b43c38015275e3a4436886af0d9e1b4c31485730d0a049c0b48cdd0aca11dc86e8cd281270054368871b0da63304609847708d632ec65e843907de2c9a016c6b1136a00b4358810901ee024c6e78c4e812745bc04989ba81ef00b40ad8109005a03dc3624109805a03dc083901d0286042406986af0e361acc0fb83a503d226ec6df8ccc821300b407b81070286034438c86af0e361c4c3598165206a05c42b181e30371024e27e8c3680fb3cb4419402d805a) (ReplayFast.packedGroup 6 0x6e404e81ed157e0e34376807b07820bcc0c585b90a3a13040f783ed035e08840cd805b23ae08640bf827b03fe3d320d7cde9051206ba0c5c38d00260bb445b812b019e09ec7d28eb680f71f643eb87c515e23dec88a85b904f6004ca07807a813b06e45e88fe9007607ac5f1810d16aa053c381941503161f643ee881d1062085c009809d0a1a162c25e8f9a842f1f141c689e30b7213041f6883d157e0c3c3d99419222906e60868b55029e089a086c14d029e278c125819f029e1c0c534810d17a23b9c2d88fe903d64ab2086c24b029e043c00992cd021a0f0c3ec87d7103a3dec3948fe70cee1a74927945f0b1504362df814d06360e1c376814f077a278c0f68115033a098410281b9064204320cfc31b0482386c026801302fe3df41338fec829b2c4c0a6819f16a9053636f814f248a2afc0a685c51b2e4f048b1935b10fe221411082a90f8a29a41c68dd6829b2afc0a783bd002627cc2dc851d0b82167c0bf8261029a086c43483b51dcd067e5898fe917c6053c1b0824b10a606dc43f888103da1ec440e87bf157e38c48778e7b022e4c748ae8012829f0e5458986ed1fd20e3c1de8ae3072a2c4c18d89e702fe06540bd8013070e0de410b824b13c62f8c3808137104a08b43ef8ee7078a0a540f6814f033a067c04b4217842e08b61de822d15c509865c68abf0b7e05fc0a6825f16aa0e1c0cc81950496004c13383c105e6098453480ad0886137c1948a1109b5099e3ec87d7103a3dec923884a84c30bd45c6425f971a086c3718869055229a20a6cb8d157e4914381817f04b6004c0cc8b55288e1f340a6871084b71c0c2d485c51b2e21b434e881b1095095e366886c849717046d6809c848306642dc828f043a34e49d285c7074908ce1c5813e845b0e3c1ca87e71625089e3718abe84370d64a23421785ea29a2043cf9920be0884043402d805a0cca107c02d1f29082e0168d46841300b41304207805a3fc2102c02d0671048e0168122840700b474b41f7805a39fa0f7c02d22ad07a601682e880cf00b4033411d805a04720f1c02d138d074e0168f70839f00b47b341cd805a444a0e4c02d12790716016911e837b00b469841b3805a085a0d5c02d209d067e0169076833700b47d1418f805a1c7a0c3c02d0d8505f6563830f16b905de2d4884b25ca17920bac02d0d7a0f5a0aac28b0c8d046e47d80e8823316dc00940e98022001a014c6d70db62b92003cfe90052001c00a4049a60e29aa003c04900b2258c56f8a8f171e15c4186810719ee217442d811902361ec43e288110f7603a40aa8a1f164a4c348f584511b7a0b6410185c103a6001a0aac571020e2194418885b1ef621744088b8f02aa28e40de8b71021e0426265801281d315c408388651062216c7bd885d103a2b7c67b8117171e258c0f680e922ba042400940e98ae2041c42d87bb10ba20443e287b115be33dc08d8119061a2e3c4b18a1f164a4c348f584511b7a0b6410185c10392001e33b80e90a06100c00340e980260cbc32a81bd16e101260248a7715822ab41ca857124e647ac42e85c10f8a17140098dad0b7236ac1358a82809305d40bb83870ae6041c42e885b10ca219c408881d0f7620c40248b151602286c0de8af7021e16fc00984cb03da0f92024c81d10220d8436386db061a33dc8c1925d009203a45f28a6b023206f41138bd3021e004c6bc850d0a0616ac201883304120aa43c087fd245a1f3c63882070b1903a667b830d0db649743ef923d1dfe0e548f58dbd272e13cc16781c901d2359c116417782ea15cc50f810710ba216c43387b10f761f7c5698177162a1e3c56841778782097c9864175871a05d450f8573020e217443387b10f8a1f7c56983c104420bcc15f827b222a2b441418b5682eb15cc083885d10b6219c7bd815516020a0c5f24155902208746bc8013051e14342d58c8b02ce2f4c57b8e07187a377a0a1c5bf027f00b46ec4113805a06aa084c5c51baa16a42e293c11aca2dac265861f073a0e6c2f18507068202e43ff902f0f9e37cc2c685130945041e6f38782805300b40bb802881fb2c54058891e8053356407e8029002a041c58a85731eee21743d88109015a18ec0fd803b17ca336c6cd8167022e004c82f819916ad042600a8f7710ca20c442e88110f6219742b986db04ee2f4c11093bf1b6248cc0f68b57022e3fa48ae810917c9041e00a85731bce216c7bd81068213322c00940fd802a00a4560865d20d6217440880fc820f00b41c5872f06060dc48ab801281fb00b41c5872f1bb2237c8ab85bf155a004c6458aa481ef197400a40938c7e024a006c01301ee17e400686670222506c7728c1b1a2217e40068669041e223c20e82e7283617e407281130e2e1c5460d872f1e7606cc0cf88fd103222bc4ed400d81fa3b9438b87150bf2039460d8d110a3a00343978bbf031e46fc7dc81b281fb306c772841d01ee1c542fc80e51a22506c0888e3f041e198207bc7150bf20394688941b0bf612bc6a58271041e044c01b91d91c3a066c0cf8c69188e3a62009d16b002503c614782d307723c1c054c2ef1ea5028638186cd014101ae02686e6804f0e4c126401381fa05d4009806b01520a640d68b09004e2d2c078945517d903c60548299004e503c33f85ff2629009e013806b02ea004c0548299035a2e0c58489cd01e2)) (q (ReplayFast.packedGroup 6 0x27b4005804a804307ec01c80e901963fa40fc81f303da00842df83bb026a4bec4d284290aaa0274045838f012e287a04ec059013a41b4032ceef0025008603281fb007203a4065857d1fd207e40f981ed00421afc35b85ff0c0e181497d80a9143e02dc2dc934f011601645478adf108241b418689150b8204ba05bc03901d2032c7f481fb143e15f40fc81f303da004c9a4809d054a022a054c1fb007203a42be802326fa26040548453092102a64be829301520de2010c02103f61bbc01c80e901963fa40fc81f303da02dc1d98a1f136a07c44be82891d6a0d7c04586d51d2902de01081fb03f207cc011897d052607c2010c1fb007203a40658fe903f207cc0f680c901aa3c1c4618013013a00840458a1f012e12c42aa8666804300e407480790042007c0f68fe903f603240fc80d5118607cc07480cb0026027406a80c90dde0d7c0458255143e11640d08e91127d01960fd86ef007203a40658fe903f207cc0f686c10a3a147c009809d00ca02e41c78a1f0046276c04b8379052602dc03c835f03423a4410a893e81733fa407480cb07861f6c42f81071c9a33e44f6406581d2032c360806503da1474009809d2212022a04ec0590052160c5c7408b81d2032c1e187db10be041c726804b13d901961c78ced143d012e3a88644807307ec7f481f903e607b4098814510ce1f7c08680390ad615cc2b7801500b2012c1e183c5071e367c17980b3016a027428e919f00ca03540458ebd0c7902760a286ed2692158c59885b9013a1bf205ac00f140e297c6578350813b1bb4144802c80cb07cc7f48145007201940fd856f00b207b409888670fbe07e4086804b078a0bcc1e18d9f071e15ac3769349233e42048928149049e04aa025cfe900b215cc00a856b028a00ec04e80b3016a019402540b5863604c443387df10ba20740a286ed1662022c0a5850b0b82004c2c692b102fe02d452f409d86363fa402c8573002a15ac098885d103a0514007803b17ca392c04e838f00ca51a4869817b06f617042858731002502d66a6914080cb15ac2b9801521a6115c05a404b8046055201cc1ed03e607e47f481fb021a03fc09888670fbe2194418885d10221f143d8885f001e0cb401d86c70bd60ea4273803900ca2b044f28b8f219a0f141e1811701da0b340ea8285017220ac3e885cb074208342818f99098a08841548bd3009629aa032c10d03da07e47f4813110ca20c401d800f075217040a286ed0996004c478851d1a9216e46d58ea30afa058c72981a509ea1cfc1298929109900e60988865106207b47f4803b0bd6003c1d484e70b82218c3fb885d102220dc0a286ed0212132c2e4801325b623c428e8d490b7242c46d58ea30afa058c72983f7034a06f400a844509ea1cfc01b8507081a350424382c7007247cc353850f0206019430b8225065504260fd8fe90076003c098885d03da0ea40598865106217ac27388670fbe20443d8832d0212283c45e8a3d078a02241e182cd03aa02e43e888270742172c7cc938918a504260fc81fb1fd200ec00781ed075217040a286ed03e604244788dad0a3a35242dc816f1ca6167c75184f5034a02dc1298c83069504260fc8fe90076003c098885d03da0ea42a185c1102205140f9801326a2059c00a89b1011615541e4897c81ff04c44328831001e00ec02c83a90b8203fc084800f075204c443288310bd6219c3ef885d065a0f0c1e282cd03aa044c55989c502be1f4c1d0870705ba19445e241138262219c3ef83c505e60f0c1c78865106221743818c8709961944009910502f6014c59c410980b22f9472584cb15c236b400940ff8076003c1d485c10262219c3ef88651062044c07f8be51b5a0422089c03b001e0ea42e0813110ca20c405988a514be471c26588d90026155432a410d8262217c00781fb1fd200ec0f686c70e3a0e1c1c681b1034e044c0598c85109e05240868a35140e0d944508a5f185e08a403141498166003c3778509079a39942b78350822704c443387df10be00ec3638d03109e03fc2b7810d82622174408800f075217046d580130b8a140c8028f2c81ff01646cf83c2813b1bbc95d86d91082003c6ad838f0c8e15bc6cf408b88a6469a03dd08706d500f604e808b002601ec5c68357028a03fc00a8abf007a2d545fe838b1fd207ec5f189bf1a7e37045e88117260633fa07fc07b171a278c2be809d06ae03fc12880791fa103fe5fe80cf00f62e3404e8357007a2d5455f808b00260e2c0fd80ff022e417c3d78f7b1d6e0e3c0c4409d807a2d545fe8b1307321b7c55f830f00f62e340898fe900262f8c04293c10a1a17b443f87c5103a4454495827b093619b201ec07b171a0e0c09f807b171a16fc01e407b957e01ec0868bfc80f72d541de8ae317fa01eca088a68811716e40898b8d248a2afc04e814917a22ff40a68b5515c6022c7f485b317c5052655f8113171a2ff40a68b5515c61b8c0a4414d822604345c6414994d2044c5c69433157d027628e8abf02260274773810f17fa47645aa8ae302fe097a04ec113171a01ec5fe408b861e1c1ca30849d04ae1c4484a90470f7207b41b48c9705360e34534403d97a216c455f838313c631645898bfd0e0600f42428241051e0cd417693a5014e011c7e3808b055e0f2c0a4403d94d23b9c01e407b821a2d540a6814f13c6) (q (ReplayFast.packedGroup 6 0x31445088f651ca639841ef405b800e29cc53f9455155d008621483bb012d001e0108089002204d40034021811204c442e87b100420c6c02d940f0cfe3b4c00980670616216c7bd801101520c0c15a8071064e2b045478a830b8a461a038c11700e102a602d8021063e0c74a2782cb00ce02ac33f8ed306361b0437580890d2a1c5438b82c504123942033c021063632ca02dc021063632cc02d80890015016e010838d063a0224033871500b6019c37580a9015d016e02d823e815f0e3433f8021063e0c7416280a70f8622da054c715281e0e3424f82b71a5e17d40dd81931079019e1c6818f0b7222da010c02101520e3400285ff136a0734009890f03a61bac0c3850b0262217440880890022019c05f816b0b7e02b472881171d1238b45f24067804202a4057838d000a17fc4da81cd03a6035ca07828f051a3dfc03385bf0986401a057c5ff136a0304068828908b902a601085ff039a1bac0c3850b0bfe26d4009813110ba1ec404480111c5a02c45608f9916ae002c33f81e0804317fc0e6890f0dd6061c28580a90112004c09885ff004238b479640a98bfe073448786eb030e127c1768067014e02240088dc90026142c098885d103a513c24d859102fe002c09381b48117076479f40898bfe4624a0780e5213e01a68c4940f0cfe0ad43494065a1f60492029c38f0c8d00fe53593f9158100e60088a3927f22a3a014cc4b0025005e2fc86ef023643cc01c40119fd20044007813110ba20dc014822101721ec403280530152022c00b8b7715123e6407f401780ca00a4110800f0262217441b80a901161ec4029801713622aa47cc832516821a7c02687e719623df200bc0b9005202a401d86091fe61b5c007813110ba20dc110808b10ce1f7c4328831103a20443d8806500a60e34065856f011201a401f8f99064a4c8c736892d06160c4c1888411080e045c00b82ab101a40bc0578def03da004c2dc8ae9117e06fc02d8c0505723b6a01fc13110ce1f7c53e8e631442422401f94150662004a065c053071a003c098885d106e022c032829906c20c6c065825d02a1032e18d8053071a04c442e88670fbe1ec41928e6d0d56045c3488e67002502a6007813110ba00a4110813300a60194328813110ba1ec4007899b15422f147cc8b390fce0e3c8fb8241002500a605c813110ba20440328053027202a400a8029002635f402c857301aa2f1473180cb167103560988d0f10b900a6054801500a6019409c813110ba1ec4014811f22fe01ac6fc402980ca02a400a85730c1210e405c800f01aa00a479440d588723d42014c053071a16e43048439027225bc69d817102de05a4260851d0052065c7548c051e9a014c14488c2815300ec007806501523244a2b800f158902a6054805300ca04e405c813110ba1ec433880d501da32bc5508a890ade28842e0836681db014c032813110ba1ec405c8139015203543388585053203b40a840ff86a62c7a076c053071a07bc09c813110ba1ec40078213045e38942008325022e0c2c45f89d915d215547c1813d0f8503563388aa922fe09045a040a988be014c0328139026221743d8885f0d8e004c03780cb01522aa48bf8b4081531b1c098885f017201bc43387df10ca20c442e800f00ca035459c8a7d163e368c7ec8213011202a206ac0b900ca32bc5508a890ade398a065c06b00a502e60b6805280d310341a1406580ca02e4034800f026221741109323080235cc02940b980a602de64a8071051a0484093893880cb014c05c80690262217400780cb00ca0e3c3f380d501da02dc077c0a5002503b602c857b14fd035609480528197014c034813110ba029400980b702522aca05cc0530712050a05bc5a90ade059a032c13110b63dec0078de5200647dc33b806480a7182402980b583523562059c38b0b7e063a04ec207002501de2ce801280a7014c05980b9013a321403b8651144901de059809d190a014c05b80110262216c7bd80b9019602cc3638a0f13de0cfc4194053816602740298a2f00a602e405980ec80a7004405c881d102201dc3e0809d01aa02cc029856f0169014e2df89a500a6004c731823900b103562df89a50166289c2b7823900a6004a03bc0b30022027406a80b30022003c6578a030b36398c03b801281db1ec48bf8a0e81ab06047f48a2681971ec48bf40b990ba04c400840b7813a00440598131190a03bc519409d9fd202741c38609002202cc01d800f02620c6c52f885f19222364087801323ee4acc1c7849b289e191a054c73516d502761c3809d0b7e16e40548012813b008c1c38609013a02a4009819905f63c2c190803700160152054c011063604c4293803b0b0a020412e8b18813b0044098885d103a20440118387021e004c6be801508520eec04b83af013a0c8401b81ff022a1af40fc813a813b05fc0ca837519c631c2045c6710d41020e2c2800d1f01012e9da834480733444a0d8373005b020c0d64029871a1bb418e81b303564c64846802c804302046e494770699002e0fd803901d2032c7f4803b03da00841c3838d143e340c00580290786070c3ed86a310be041a014c03b151e2b7c4208b711a4628e2005cfe903f600e407480cb070e287c0f6800b00522e3c4208a150139002e01c80e901963fa41c381fb143e07e40f981ed07861f6c42f81071c9a) (ReplayFast.packedGroup 6 0x1760008b3e80b70004516404d80022b5201fc001168d00be000894a803300044a2401780022b1a007c0011439002e0008a0c800f145c00940018032005c005802f00023fa4559806700b500067f4803f000e0004180885d0f62002c00b8d1104424c24017801924d2019c5664001802e003c3299441000100fe017800b1a22088400c86ef007e3e643dc8867005e002c00b8d11046a001c1808e7901ee05645f4403f82a62d22017c017001600bc68882350bf2506c37781571822082a017c0172882046c0008653000e005c00585f91a223554377835f28460ad47df856f0115000600b800b0bf2001c6888d550dde0d7c0009423056a00641d98a13267a3c22005c0172882005c00580111f06395c05b4011815a07042df838d281204740a0400b800e004401780130016171401f800f0ca6190458882ad157900fe00b838d005e004c005910900224b541768019000e0c048fb838f143e00fc5928a8f261208842a08fe92632016435f805c807f001c180886510621b5c00c80111a06315c8fb85c5002e0e4c59e861f002a0fec5a2856f195612f45b5400b802e00bc176801300220064681800713d62fec5ab8ac10c722f4c5c786d91cf20bac18785ad10ba219458a918d18ae204440e8831022e00fc2e08fe917ca322c00a800b24f201e40ba403f802616b4008800717f61b6430f8015007e16f45f2856f0c6a079a01fc011002600fc9bd8be4807f005c1c6856f0a1a05da017c0110032005c1c68007221200bc5fd8b57158239e442e87b100923e62017c017071a16e48848019000e00440178b53150639e442e87b1009a170401f82211d462b4a026c019000e00445a98e7910ba1ec46d280170b722a0c1c691091aee478c1c78a1f0cee3e0c026832506160fb42609319107a4204095404d802e0126110803f871a07bc2dc803e805f005c1c685b9221207bc0088007005e2a3c3209309044200fe1f684c1007320f40d7402f8b7200440038393005e2af432994551aee4ef453b402f87260c3c01787bd0fb221740989065011100be1c98017071a0a6400380110f621f147cc802f04da003c32980d91621005e00b8039000e004401f8ac10c7203f201fc03f002e00640038011009201345a98abd061e0e645ad80b517150136024803f002e00640088e7928aa21741ed8a828093005c01c8019000e004453b8ad113fe2c443299308807f005c01c8019000e0044535860114cd005e3778147002e00e63778039283617e40ab81ad1822073201cc0490b7e08cc098885d0f6200440308039009a00fa030c011009216fc119813110ce1f7c431879b10ba1ec40078019150628ac59292eb260e0bd413a830b0201012600c80111a063fa4098885f0d8e356402480611456371c0704061826221747f480190022340c6ac80610f62013401c406180221b1c6c5807c809b04c443387df10ba1ec4007801122a2282c456806280932f4c59e8a4f154a50cc5b8401980321bbc023d117283600b200fc21504b2345c9fe4019803e006400386ef008e01240d0835f009a4204747404d803e011c02486ef00320d7c0d08007009a1b0435d81e31d1d01361c3840906f1011e00f8047009300946ac40478046006400f901d008e0a4c7488c4f1d6a27dc377835f19d5011e00c801f203a4e6474889f7070e0de41be81a10d7e0664334866d03e217440c680f904c5007e00c8387051e007c17e8303060a0ee4011821d038e1afc16b81f10ace06440f2837c803f0a3c1c39105118e037c023824106690066098885d103a0e1c1c0831b18b2007c0038011009a025c8408295052602042dc819919f608f41c783af009217041a485a10032130c81f84b3078e201c0308161127d02060088007003e04c442e881d009a025c04f80a9257a00ec040908101c502a6008801f0262217440e804d013e025c14a831b0405012609888670fbe00445f98048813f1af404f819503fd027e008801f0262217440e804d012e181435e8295070e0e0418d80370b0200ec04f89e701030e3c009800f010210a48fb8f2c813f007c00880070262217440e804d012e0a54840831b105e4c6204bc13110ce1f7c42e881d0022316418d801f070e0dfc1bc817f032a06641c78013015219dc334866b1ce61af424d858118e229649838058809b0e1c1c0831b18b20874147804d1c36004c9288f7d02fe065441e86811f163e0c390866b0d7a0eac2c0849b25aa31c42c785c517c9007e1c3800711f603a462c831b0702007c10e828f00d61f9c7a48f79013e20b422c86bd1ca5007e47d80e90636001c1c3801f0c0e0e7c98c809711f603a418d8007070e007c303839f0d7a06841c0868f0e2a02bc41780ab03fe0be2057c097003e181435e838711f603a418d80070cd63de41bf8e111ca5025e00f86b70d7a23ec074831b18b20e1c33b81c5071e02a200fc38711f603a462c831b000e025c00f839f015e19dc90080a8815f23ec074831b000e0e1c04b801f073e0684334868f0e2a4c64055c01f105e015481f83c701b9025e47d80e90636025c33482950405025e1c388fb01d231641c0831b0cee02a41c781cf012d02a609888670fbe00446f2804980922e3a031cf990446018a044c007002239e4588400b828a002c84740718b8a00a2033cd11183609fc77d941b001e22bc7f4817504fa)))) (q (q (ReplayFast.packedGroup 6 0x1406780010c9e00740d081071d4d001600e802d18aa00140838173017e052c7524053803a020401680010d92022402a85a90e06023c18d886d1ef6206c029944f0dd617fc24d81870a1624aa029c387019e014c75b408f803a0224047808a8143028433b801d01020594064823b0176022402a85c5017200b433f8001019e103c36e872306aa21fa050c01d0102059405080c9803a00b407640a182ca015411d80bb0a1a1b2c00e80b90b62022404580a1093637f400080c5808e002a050c5c500e5023e00780a10015011e00e860901da015438285ab008e02e4207810702a9011e02a85ab011e03141c78046818b034c06280c90181034e118867300aa023c0118705071e0554010815a81930314118840f03be018a063c5ed0d360f82062c2310ce64abc38280548133103c0aa408f846219cc36580550e0a16ac449886d255e21fc40d8099011e018a04cc6730d96015438285ab10aa1eb4436881b04620e1c18d8047212a05546b581ed02b6045c04c837f02fe04dc63885c1093619b435e9278813309ec1ba91971ab9011e18d80550b561b2c382838706f60de40bf827b008e0004339823102aa3e144368855026e103c208840705ee206c3d68c711aba13b412480988177007404b80550e0a008c01680bb0076000416080ce8177018400e809700aa1c14011802d289e00ec00081eb0936171433980a904621c449138072811f1c142e292030486039c6bf4055824a0152011c35d004501560528055011e02ec06280c701921bf40694055814a035c02a813d01a6050c27f8eec81af0e1c149837f06fa1afc66f4055814a042c1c3832101ae0154100803681af029406b80d303ba43da06bc129014a0e1c06b80f9017e0e1c09c8eab080904e6755837c81af035c25281db11aa004a094c1f503f9042e08581390285028e25480d7014625f40dd401d82b20e1c00e812880d70534656401d82fe00742e2806b0ab6188c35287e7019e126c33b8009243a37ca00ec01d02b304941c3812980d60a3c1be401da22e00041c387050b520a3c09480790ce201ac67686a506fa0c2c3408683032200740984149825e04cc37e40d3824a02940a440c381a6030c0648c228127513ca078cf1012645120aac6c90545054e000822f0092041a0a8c70310da206c1f092030dba126ca2780ce802b196c00a414f88fa00520a6c56d0029052e2c285d08027167c00941498b42004a0a1c5a3002505062578012827b12cc009413b8326004a09cc4b5002504ce2e68012825f173c00941258332004a085c5230025037e2928012814b16e400940718a3a004a037c17505010196364806e808b0324022405f936a0782024c05f0cee00cc03586a4806751040588033248a005c057810b002601242d880a48093005c0199245288202c4057810b002601941c980010e06020c06f883310da1c9c43f904700e205e47f4810100923d62085c3930e06020c2d48d970d3a042a02fc05f002616a4a2080b10066491400b87030106090c436838f072a0e4c9af80ab086202ba02fc05f014b029405b405f8b620194a2080b10066491400080170e06020c328805e80cb005c041869d0dba033c09a944f014a3fa400a849b016e2054054405f825e27d2019d11700ca161406f8f812882055c6888c510bf2003460d805f006607241af406580ca27c405b80130b5a02bc00b870301064784054850d288202c41c98d970217042c082c6dd019d020e08280b101be005c04180010ce619c400580b70306071c1c681c1015a02940578935002601c409985bf015a1c3c06f850d027225f491a4083802e02c406f8157024a31ac68880b70cea002c1c69423222e015c628827b214202bc06783930276004c2dc8083032e0f6209dceb710fe1f14a2888af01550416a20838b001619cc33a8001020a02da09cc58d104a208c3e688831b7501c62e0807082673fa4054412f90fe0e3c1c99225015e1f9c05540e38b82312c0714103820e3d62078c30f061a0132053c5ef019d01ae7f480f1070a42bc120828f01e20e1415f82fd058642bc0949441025e01ac0538c1707724e642b381e481fb141400a40f182520a3c1c780f128360aea078d44101fa503c0678385000244242f781030ce202d403c80cb0dba090400980850b8a0c2c0cf80f081fb087407e4103a81e033c00085ef044200ec09981031eb104cea0780cf0002088409985ef007604047ac4133a81e033c01d944104ae3dec75b821d002504c604a8016825f0c8c2884129870a445c88481c6824f19c4000411f832e004a043c7b10f8a021a032c38d00c900f636e8eb703a221fa000c0010079046e000817c822b000410f4113800250e204dc0010135043e0008184817b000405e410d8002267a084c00110d5033e00080ce820f0004314410380021dda080c001066d03fe000835a81fb000479540f780020b42076c0011dcd03a6000878a81cb00049fb40e380024f12070c001135d037e00088ee81bb00044e140d9800225ca06ac00113f903460008b28819700045e140c180022bea05cc00114a502de0008aa6816b00045ba40b180022a42057c001150902ae0008a7881530004558409f80022c1204bc00114b9022e0008a3a811300045374081800222ea03ec001172901e60008bd880cf00045ae406380022c6a030c00117d5) (ReplayFast.packedGroup 6 0x3e0078009003a032c06e80e50ce2000404180571a22033c11094131d6d003e0048083061e003c0008671016a0e4c01180cf289e04d424d815b029a2a4a007c38d001e0e3c1c9811101b200140ab8c511a2237f471f812105721a04341873e801f14343868069007a033a004c00f0032002463580010e1e020c187801100c24c440ad8535071a045c2df81c1015a060c49a873e80230064041830f0e1e004401480cf281e513c13d849b02820da42e287cb0f9a208c44292470b15004600c8009001e51041b0801101c900a636e8083001e510400c80291fce021c43f40298422038a007c01906c2002463580010ce61c3c38480970112383c0ad8031289e033c2f786dd006a046402087e30a1600a40a185c102fe003c37681e90d7e048a007c3610212003c03d8d7e806b1b7438787090a1a171428187e32696203c1b18eba8063126c5498140803331ac00086730032001c02d401980120074033803f002301ac0774009802204d40678009006a510400e80e90032018c00e8067062a01f41238e4718c205fc0f68d9a803300d41c68011288200741d980e9026a033c004804300320464014812f134a00dc099883d0d060a241784019819e31ac000870900620064068804d00a2020a018c0cf006201061878082806331ac00085ef0062021404f4037828200a46238148806b00446358001026a033c00485ef0ce6001c02d80890212003c018c3150e1a091c66b85530f7a17042c38028802306a43768c6b00020eec3398135019e17bc00880070102025c02d80bd01121b74041830f0b7e10a4488808500e205040a1811f04090046635803103a600449e384291ae63e0c4a940318c0e4f1c72b8665192900b610c829f1639009635e80df18320fca010c1190282135a00ac11f1b99001600a80050ce200042fc85bf000e029438a86211f7e01141728f1d1c7d00162df8015016a01e404180210009008e36e85ef0109008600385bf00ba0e4c05285bd019614343868715007a036c0674015814a1c142d385bd23c221b400380250a1a005403e80b101a20c3c24e80310e7608840a986dd0045005605285a70b7a47840108025026e001c00a802d00ce00142fc8150805b1c141c98363026208846888152802b169c38287110fbe1c7400a83c100ce005c17a824d011100962de91e10042001c052803f00b201841c980148047462406740158b4e1c9c08287050b4e21b47bd87270d3a0052010c0a50b8a029400385bf00ce01e400b8021000201947e7917e804316fc03c80d50e2a008433a808902ae314468885f928461dfc02282b900950086052800702361c142d38041026100562d3807301ce1ca2002c5bf014a001400080150ce2020c02e80b500f2054c8bf821907261ebc13d8f7b281e3adc0674015800a02942d380f700021b2442a80151076126ca2780cf01d60124160800a802b001407b80010d92169c436881b0b7a008400a80a92406005a010c067240600fa00ac5a70029007e05b805d002b054c24e4007803a008c0168005800a00741c38001002a001c0108055003e041c339812d0e0a16f468586c90e0a213c41c8d0110de208c00b80b70b8a24ac159849b0976513c0538f58803f007402a8705002a001c00280010ce602ec00f81030e0a19cc36486a90062009200fc0bb002a007c0008101081e011c05a40318e0a21bc41180c6804b19cc00b823102610086012801500aa008c01080310d760c6c47e85ff281e513c33f829307ee4a62018c015004a0154011802103ed00960678015000e00da010c031006a181c0104015802a033c012803b006f015438280010582001200ac025017600ec02a8705003a00140008673026a056c08380151f51009600f80230a2a374402983ff18be00c44bc4007807600742d481d7000d007e62c801f0dd217fc012940f289e19fc02a821501e60334061921a803f3fa401d81fb18b2001400086730d920e1c0678025027e002402a8705003e045401b85c51e0618b4148403784ca018a00fcfe9003a007c08381a11cb200dc73b80fb01fe3b6201bc57d1d0e17847424021806e0a54739866d09f20332002c0050e5e008435680ce80430074040802d0002008404b805f0a1a001462c800f0762002a02fc005009f029411940218a7e0012003c387024a001c63e85bd070e0494085832115ae4c6a002c01d010200b4000808b0042001406280ba800b001400e8021017203f404080c901421c5402f82950aea013c1e8405f80be0c6c00e8081005a0004364805501120e1c1bc837f071e05fc12d4021803a017c18d8081005a00041c3802125920ffc3e083bf03960054303940f013606840d1402180be028402a8715003a02240408387011e00841c783ad075e3adc067940f289e0dd405140218176017c18d801d010200b4000808900aa17141c3837b004205fc707815b2695023e05d801d01120154040838710fe204440e8701047205fc70783211a660eec4c0405f800a007404480550b8a16a4040802d0116003c04791c101da21fc408881d00a602ec11c85e1036d014e1c392c907fe0efc0e582970641001600e8081014200b4000808900aa171438a808b070e014c0768005001e47044408883108620c47cd81ed033a080417c805f0cee19fc45980ce800b0074040802d00a603b402a80890b8a)) (q (ReplayFast.packedGroup 5 0x44c04c40038022000c00380490016005c8f0800900761c0c41987d922a202ba001c003000a00ec004849d001b0884688810680070014008803b001a4784004800701ee00fc02d88330e221f643dc80150896051408b800f029a422c11581ed02aa423c0018000801f03dc85686ab25d50016008803b001a4784004801d001e004c002801581ee019c388828300990016002801d0896045c01780f7002a00040a98154802b0514376838d04fe055c6088d110afa314411b82bd0a4200549d9814b00dd004e00480110076007407b830f071a004c06a8131049a08841c780e902a609fc0ab8621231230442a089a718a1004e1c9891a801f0074008800f007d004600380d100fa1c0c05891e1001200ec38887b9002245fc0004011a3c2001c004807d0e0600ec38887b901a201b4058400d801a004c045805901ea004405a4013801a01f438180b100b210048f08009000e03449fc87b900fe1c4405a85ab00410036003800d007e0184054830f0726003c5ad8096801f01841c980090076246a006c00701ee10048f08009001a02bc00b80330726002c00785b32559003e05b800f18d60002007c0b7000a137c04880070066002c00b80af07264c1c9bc888a801b001c004800d071a00ec07a800f002310042078c1b0001003e07b8079004e0172006d1e1001210042d78007001e016c006849c801f001c07b85af10661f643cc8401021e045c00692af012a1274026830b05ea4ab4845838f03da051498c824504ea09cc03a908f029d00361108625020d0026006800f0cea00240768083011217e4003814712ce188402d808b281e2484110836f019d003e004800d01da17e403c80b90106001c0a38621021a02d4110802c801b002400e800f00260044006805c80270384a0d81268023510400780090026004400680b480270e34046801b0056441473980a5023900460078011014a004c107401180220e34007800900310036052820f2882002433880010bf2055c012800d18320d7c08f81fe803302941079441003219c400085f902ae003460c81d306bd00660388221288201e406086ed0336020c10c8b1d04f60bcca11812a802701c40098133025e00e2009c0a500ee004c09e813b007100461c8838d0012003c0418011000244243388079014a083c03889f30b8201dc009813d02fe04ec434883d044206ba008c32d00125104a0d8057069e0574067400fa8820024387801d001e01740688067007e00bc3388001010617e460d84010b8a0ab402688af183203f40a68fee801f0024007807900c219c40008083183634441c6840104420014a11853304f60ae408b921f23dd) (q (ReplayFast.packedGroup 2 0x3419240058006000400283570155001600380af0006005c8f08009060e013a000c003288200040a381a08003000c39794410076001400b800b0e06344400082c1019e001c0598cb30cfe1d5c0498c6301390016002800328820032002c0030352323c01d80071a22000ca208009093a007c01f805b0002) (ReplayFast.packedGroup 0 0x8b58fe9000a001c000800306ae03c407b803b23c25104004884f1f9e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34847 : (runProg 6 (evenMask 217) (s34847,get4 s34847 0) p34847).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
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
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h48 h64 h76 h78 h84 h90 h104 h107 h116 h117 h118 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u112 := (R u48 Z2454 48)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34847 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3672,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z811,(R Z5194 u90 90),Z811,Z811⟩,⟨Z1712,Z5903,Z1712,Z1712⟩,⟨(R u121 Z2547 121),Z7185,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3883,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1044,(R Z5332 u90 90),Z1044,Z1044⟩,⟨Z1836,(R Z6330 u104 104),Z1836,Z1836⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z7491 u28 28),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u1 Z392 1),Z4326,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1222,Z5467,Z1222,Z1222⟩,⟨(R u48 Z2032 48),(R Z6746 u116 116),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z3123 u116 116),Z7674,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z615,Z4482,Z615,Z615⟩,⟨(R Z1499 u125 125),(R Z5616 u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u76 Z2283 76),(R Z6881 u116 116),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3738,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z864,Z5222,Z864,Z864⟩,⟨Z1744,Z6014,Z1744,Z1744⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z7278 u104 104),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u78 Z287 78),Z4213,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1082,(R Z5363 u90 90),Z1082,Z1082⟩,⟨Z1893,Z6398,Z1893,Z1893⟩,⟨(R u57 Z2942 57),(R Z7550 u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u78 (R u76 Z467 76) 78),(R Z4366 u127 127),(R u78 (R u76 Z467 76) 78),(R u78 (R u76 Z467 76) 78)⟩,⟨(R u121 Z1279 121),Z5511,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6793,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3231,(R Z7735 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z651,Z4530,Z651,Z651⟩,⟨Z1579,(R Z5662 u127 127),Z1579,Z1579⟩,⟨(R Z2345 u125 125),(R Z6899 u116 116),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3784,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z915 u90 90),Z5248,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1763,(R Z6094 u116 116),Z1763,Z1763⟩,⟨Z2658,(R Z7341 u116 116),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z321 71),(R Z4255 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1126 u118 118),(R (R Z5407 u90 90) u127 127),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1931,(R (R Z6550 u28 28) u104 104),Z1931,Z1931⟩,⟨(R u121 Z2963 121),(R Z7589 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z525 76),Z4403,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1375,(R Z5541 u127 127),Z1375,Z1375⟩,⟨Z2187,(R Z6816 u116 116),Z2187,Z2187⟩,⟨Z3339,(R (R Z7766 u28 28) u116 116),Z3339,Z3339⟩⟩,⟨⟨Z705,Z4583,Z705,Z705⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5712,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2401,(R Z6997 u28 28),Z2401,Z2401⟩,Z3579⟩⟩,⟨⟨⟨Z87,Z3861,Z87,Z87⟩,⟨(R u20 Z973 20),Z5286,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1819,(R Z6194 u28 28),Z1819,Z1819⟩,⟨(R u117 Z2758 117),Z7417,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4291 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1163 71),Z5438,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1977,(R (R Z6682 u104 104) u116 116),Z1977,Z1977⟩,⟨(R u57 Z3033 57),Z7619,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z584 76),Z4440,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1447,Z5588,Z1447,Z1447⟩,⟨(R u107 Z2237 107),(R Z6858 u104 104),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3386,Z7837,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z745 71),Z4687,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1658,Z5774,Z1658,Z1658⟩,⟨(R u48 Z2472 48),(R Z7116 u116 116),(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3690,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z825 1),(R Z5200 u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1723,Z5966,Z1723,Z1723⟩,⟨Z2560,(R Z7217 u28 28),Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3955,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u117 Z1053 117),(R Z5341 u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1846,Z6350,Z1846,Z1846⟩,⟨(R u117 Z2863 117),Z7498,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4331,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1229 u84 84),Z5482,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2053 u56 56),(R Z6762 u116 116),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u62 Z3181 62),(R Z7688 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z623 u14 14),Z4495,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u126 Z1541 126),(R Z5631 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2310,Z6887,Z2310,Z2310⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3756,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z873,Z5227,Z873,Z873⟩,⟨Z1751,Z6030,Z1751,Z1751⟩,⟨Z2616,(R (R Z7285 u104 104) u116 116),Z2616,Z2616⟩⟩,⟨⟨(R u78 Z291 78),Z4223,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1089,(R (R Z5372 u90 90) u127 127),Z1089,Z1089⟩,⟨(R u117 Z1900 117),Z6426,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z2946 57),Z7561,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u78 (R u76 Z479 76) 78),Z4374,(R u78 (R u76 Z479 76) 78),(R u78 (R u76 Z479 76) 78)⟩,⟨(R Z1312 u28 28),Z5519,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2140,Z6799,Z2140,Z2140⟩,⟨(R Z3235 u64 64),(R (R Z7746 u28 28) u116 116),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z683 78),Z4535,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1584,Z5670,Z1584,Z1584⟩,⟨(R u62 (R u48 Z2351 48) 62),Z6919,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3824,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z930,(R Z5257 u127 127),Z930,Z930⟩,⟨(R Z1787 u43 43),Z6114,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2663 u116 116),(R (R Z7360 u28 28) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4262 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1132 7),Z5419,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1945,(R (R Z6562 u28 28) u116 116),Z1945,Z1945⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7593 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u107 Z538 107),Z4415,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1385,(R Z5550 u127 127),Z1385,Z1385⟩,⟨(R u107 Z2219 107),(R Z6829 u28 28),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3353,Z7786,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z714 7),(R Z4587 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1635,Z5727,Z1635,Z1635⟩,⟨(R u48 Z2411 48),Z7024,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3594⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3866,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z980 20),Z5301,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1824,Z6238,Z1824,Z1824⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7428,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4296 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1171 71),Z5444,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1987 7),Z6713,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z7625 u104 104) u116 116),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u76 Z588 76),Z4450,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1469 u30 30),Z5596,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u107 Z2241 107),Z6865,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3413,(R (R Z7848 u104 104) u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z751 71),(R Z4691 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1672 1),(R Z5782 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R u48 Z2479 48) u64 64),Z7139,(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3708,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z845 65),Z5208,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1732,Z5982,Z1732,Z1732⟩,⟨Z2579,Z7242,Z2579,Z2579⟩⟩,⟨⟨Z247,Z4195,Z247,Z247⟩,⟨(R u117 Z1062 117),(R Z5350 u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R Z1865 u104 104) u116 116),Z6366,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z7513,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u65 Z430 65),Z4346,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1244 57),Z5494,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2093 57),Z6773,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7699,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4510 u127 127),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1554,Z5645,Z1554,Z1554⟩,⟨Z2320,(R Z6891 u28 28),Z2320,Z2320⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3762,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,Z5235,Z882,Z882⟩,⟨Z1755,Z6046,Z1755,Z1755⟩,⟨Z2632,Z7314,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z302 7),Z4231,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1101 u30 30),(R Z5380 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u117 Z1909 117),(R Z6442 u116 116),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2951 121),(R Z7568 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z514 u12 12),Z4380,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1362 u28 28),Z5524,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2159,Z6806,Z2159,Z2159⟩,⟨Z3319,(R Z7753 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z692 78),(R Z4552 u127 127),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1600,(R Z5686 u127 127),Z1600,Z1600⟩,⟨(R u62 (R u48 Z2362 48) 62),Z6950,(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3835,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z958,Z5263,Z958,Z958⟩,⟨(R u107 Z1793 107),Z6134,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2674,(R Z7383 u104 104),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z330 71),(R Z4271 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),Z5425,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1955,(R Z6610 u104 104),Z1955,Z1955⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7598,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4420 u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1391,(R Z5565 u127 127),Z1391,Z1391⟩,⟨(R u107 Z2224 107),(R Z6841 u28 28),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3373,(R Z7813 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z722 7),Z4643,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1641,Z5741,Z1641,Z1641⟩,⟨(R (R Z2451 u112 112) u127 127),Z7047,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3610⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3875,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z989 20),(R Z5315 u90 90),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1828,Z6269,Z1828,Z1828⟩,⟨(R u62 Z2789 62),Z7455,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4310 u90 90) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1177,(R Z5453 u127 127),Z1177,Z1177⟩,⟨(R u7 Z1996 7),(R Z6729 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3092 u64 64),(R Z7643 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u76 Z592 76),Z4463,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1481,Z5602,Z1481,Z1481⟩,⟨Z2256,Z6871,Z2256,Z2256⟩,Z3422⟩,⟨⟨(R (R Z779 u12 12) u14 14),Z4704,(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨(R u65 Z1692 65),(R Z5827 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2515 57),(R Z7158 u104 104),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3715,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z853 65),Z5212,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1739,Z6002,Z1739,Z1739⟩,⟨Z2585,(R (R Z7255 u28 28) u116 116),Z2585,Z2585⟩⟩,⟨⟨(R Z269 u14 14),Z4203,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1076,(R Z5355 u90 90),Z1076,Z1076⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z6382 u104 104),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u57 Z2938 57),(R Z7525 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z450,Z4352,Z450,Z450⟩,⟨(R u57 Z1254 57),(R Z5502 u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2117 121),Z6786,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3205 126),(R Z7721 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u78 Z635 78),Z4515,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1566,Z5655,Z1566,Z1566⟩,⟨Z2336,Z6895,Z2336,Z2336⟩,Z3509⟩⟩,⟨⟨⟨Z35,Z3778,Z35,Z35⟩,⟨(R (R Z911 u84 84) u90 90),Z5241,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1759,Z6078,Z1759,Z1759⟩,⟨Z2651,Z7325,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z317 7),Z4247,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1108,(R Z5395 u90 90),Z1108,Z1108⟩,⟨Z1924,(R Z6534 u28 28),Z1924,Z1924⟩,⟨(R u121 Z2956 121),(R Z7578 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z519 u43 43),Z4392,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1366 u28 28),Z5532,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2177,Z6811,Z2177,Z2177⟩,⟨Z3326,(R (R Z7757 u28 28) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u78 Z701 78),Z4568,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R Z1604 u127 127),Z5700,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z6980 u116 116),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z967 u84 84),Z5271,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u107 Z1805 107),Z6170,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u20 Z2681 20),Z7398,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨Z334,(R Z4276 u90 90),Z334,Z334⟩,⟨(R u7 Z1148 7),Z5432,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z6646 u116 116),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u57 Z3020 57),(R Z7610 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z580 76),Z4430,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1427,Z5579,Z1427,Z1427⟩,⟨(R u107 Z2233 107),Z6849,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3380,(R Z7828 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z736 71),Z4674,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1650,(R Z5752 u127 127),Z1650,Z1650⟩,⟨(R u48 Z2461 48),Z7076,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3615⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3879,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z5325 u90 90),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1832,Z6294,Z1832,Z1832⟩,⟨Z2842,(R Z7474 u104 104),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z368 71),Z4316,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u20 Z1199 20),Z5459,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u71 Z2019 71),Z6742,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3118 u116 116),Z7654,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u76 Z596 76),Z4470,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1495 u125 125),Z5609,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u107 (R u76 Z2272 76) 107),(R (R Z6876 u104 104) u116 116),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,Z3428⟩,⟨⟨(R u78 (R u76 Z795 76) 78),(R Z4730 u127 127),(R u78 (R u76 Z795 76) 78),(R u78 (R u76 Z795 76) 78)⟩,⟨(R u65 Z1700 65),Z5855,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7165 u104 104) u116 116),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3675,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z814 1),(R Z5195 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1714,Z5954,Z1714,Z1714⟩,⟨(R u121 Z2548 121),Z7196,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3885,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1046 u53 53),(R Z5334 u90 90),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1837,Z6334,Z1837,Z1837⟩,⟨(R u120 (R u117 Z2855 117) 120),Z7495,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u1 Z396 1),Z4327,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u120 Z1223 120),Z5468,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u48 Z2035 48),Z6757,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7676 u116 116),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z618,Z4484,Z618,Z618⟩,⟨(R u126 Z1530 126),Z5626,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u76 Z2288 76),Z6884,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3739,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z866 20),Z5223,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1746,Z6018,Z1746,Z1746⟩,⟨(R Z2611 u118 118),Z7279,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u78 Z288 78),Z4215,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1083,(R Z5365 u90 90),Z1083,Z1083⟩,⟨(R Z1894 u53 53),(R Z6410 u28 28),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u57 Z2943 57),(R Z7555 u116 116),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u76 Z470 76),Z4370,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1280 121),Z5513,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2126 121),Z6795,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3232 u64 64),(R (R Z7736 u28 28) u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z679 78),Z4531,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1580,Z5664,Z1580,Z1580⟩,⟨(R Z2346 u125 125),Z6900,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3787,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z5250,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1764,Z6102,Z1764,Z1764⟩,⟨Z2659,Z7347,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z322 71),(R Z4258 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1127 u118 118),(R Z5410 u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1934,(R Z6554 u28 28),Z1934,Z1934⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7590 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),Z4404,(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨Z1376,Z5543,Z1376,Z1376⟩,⟨Z2188,Z6820,Z2188,Z2188⟩,⟨Z3341,(R Z7780 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z707 7),Z4584,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5715,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u48 Z2403 48),(R (R Z6999 u28 28) u116 116),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3589⟩⟩,⟨⟨⟨Z88,Z3862,Z88,Z88⟩,⟨(R u20 Z974 20),Z5290,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1821,Z6218,Z1821,Z1821⟩,⟨(R u117 Z2761 117),(R Z7418 u104 104),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4292 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1165 71),Z5441,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1981 7),Z6690,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3046 121),Z7620,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z585 76),Z4445,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1459,Z5590,Z1459,Z1459⟩,⟨(R u107 Z2238 107),(R Z6861 u116 116),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3388,(R Z7838 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z746 71),Z4688,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1659,Z5777,Z1659,Z1659⟩,⟨(R (R u48 Z2475 48) u64 64),Z7122,(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,Z3627⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3691,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z828 1),(R Z5202 u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1724,Z5970,Z1724,Z1724⟩,⟨Z2572,Z7221,Z2572,Z2572⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3966,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1054,(R Z5342 u90 90),Z1054,Z1054⟩,⟨Z1848,Z6354,Z1848,Z1848⟩,⟨(R u117 Z2864 117),(R Z7499 u116 116),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4332,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1235,Z5483,Z1235,Z1235⟩,⟨Z2083,Z6766,Z2083,Z2083⟩,⟨(R u62 Z3182 62),(R Z7691 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R Z624 u14 14),Z4505,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5638,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2316,Z6888,Z2316,Z2316⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3757,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z875 20),Z5229,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1752,Z6034,Z1752,Z1752⟩,⟨Z2619,Z7301,Z2619,Z2619⟩⟩,⟨⟨Z292,Z4224,Z292,Z292⟩,⟨(R Z1097 u30 30),(R Z5374 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1902,Z6427,Z1902,Z1902⟩,⟨(R u57 Z2947 57),(R Z7562 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z481 76),Z4376,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5520 u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2145,(R Z6801 u104 104),Z2145,Z2145⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7748 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u78 Z684 78),Z4546,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1585,(R Z5671 u127 127),Z1585,Z1585⟩,⟨(R u62 Z2354 62),Z6926,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3530⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3825,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z935,Z5258,Z935,Z935⟩,⟨Z1788,Z6118,Z1788,Z1788⟩,⟨Z2665,Z7364,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z327 71),(R Z4263 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1135 7),Z5420,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1946,Z6578,Z1946,Z1946⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7594 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 Z573 76),Z4416,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1388,Z5560,Z1388,Z1388⟩,⟨(R u107 Z2220 107),Z6832,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3355,(R (R Z7789 u104 104) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z716 7),Z4627,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1637,Z5730,Z1637,Z1637⟩,⟨(R Z2427 u43 43),(R Z7025 u116 116),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3595⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3868,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z982 20),(R Z5302 u127 127),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1825,Z6242,Z1825,Z1825⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7438,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4306 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1172 71),Z5446,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1990 7),Z6722,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3059 121),(R Z7628 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z589 76),Z4451,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1470 u30 30),(R Z5597 u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2242,Z6866,Z2242,Z2242⟩,⟨Z3415,(R Z7851 u116 116),Z3415,Z3415⟩⟩,⟨⟨Z754,(R Z4692 u127 127),Z754,Z754⟩,⟨(R u1 Z1674 1),(R Z5788 u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R u48 Z2480 48) u64 64),(R Z7143 u116 116),(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3710,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z847 65),Z5209,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1734,(R Z5990 u28 28),Z1734,Z1734⟩,⟨Z2581,(R Z7246 u116 116),Z2581,Z2581⟩⟩,⟨⟨Z263,Z4196,Z263,Z263⟩,⟨(R u117 Z1064 117),(R (R Z5351 u90 90) u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1866 u104 104),Z6370,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R Z7520 u116 116),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u65 Z431 65),Z4347,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1245 57),Z5497,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2100 57),(R Z6777 u116 116),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3200 126),(R Z7716 u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4511 u127 127),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1557,(R Z5646 u127 127),Z1557,Z1557⟩,⟨Z2323,Z6892,Z2323,Z2323⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z884,Z5236,Z884,Z884⟩,⟨Z1756,Z6050,Z1756,Z1756⟩,⟨Z2634,Z7320,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z304 7),Z4232,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1102 u30 30),(R (R Z5381 u90 90) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u117 Z1911 117),Z6478,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2952 121),Z7569,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z4383,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R Z1363 u28 28),Z5526,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2161,Z6807,Z2161,Z2161⟩,⟨Z3321,(R (R Z7754 u28 28) u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z693 78),Z4559,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R Z1601 u127 127),Z5693,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u62 Z2365 62),(R Z6961 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3837,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z961,Z5266,Z961,Z961⟩,⟨(R u107 Z1796 107),(R Z6150 u104 104),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u20 Z2675 20),Z7385,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4272 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1143 7),Z5426,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1957,Z6614,Z1957,Z1957⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7599,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z577 76),Z4422,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1392,Z5572,Z1392,Z1392⟩,⟨(R u107 Z2226 107),(R Z6842 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3375,(R Z7821 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z723 7),Z4644,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1642,(R Z5742 u127 127),Z1642,Z1642⟩,⟨(R u48 Z2455 48),(R Z7051 u116 116),(R u48 Z2455 48),(R u48 Z2455 48)⟩,Z3611⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3876,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u20 Z991 20) u28 28),(R Z5317 u90 90),(R (R u20 Z991 20) u28 28),(R (R u20 Z991 20) u28 28)⟩,⟨Z1829,Z6270,Z1829,Z1829⟩,⟨(R u62 Z2790 62),(R Z7459 u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4311 u90 90) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1182,Z5454,Z1182,Z1182⟩,⟨(R u7 Z1997 7),Z6735,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7646 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z593 76),Z4464,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1484,Z5603,Z1484,Z1484⟩,⟨(R u48 Z2259 48),(R Z6872 u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3424⟩,⟨⟨(R u78 (R u76 Z785 76) 78),(R Z4706 u127 127),(R u78 (R u76 Z785 76) 78),(R u78 (R u76 Z785 76) 78)⟩,⟨(R u65 Z1694 65),Z5830,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2516 57),Z7160,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z854 65),Z5216,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1740,Z6005,Z1740,Z1740⟩,⟨Z2586,Z7259,Z2586,Z2586⟩⟩,⟨⟨Z270,Z4206,Z270,Z270⟩,⟨Z1077,(R Z5357 u90 90),Z1077,Z1077⟩,⟨Z1871,Z6386,Z1871,Z1871⟩,⟨(R u57 Z2939 57),(R (R Z7529 u28 28) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z460,Z4362,Z460,Z460⟩,⟨(R u121 Z1274 121),(R Z5508 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2119 121),Z6787,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3206 126),(R (R Z7725 u104 104) u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z638,Z4516,Z638,Z638⟩,⟨Z1571,Z5657,Z1571,Z1571⟩,⟨Z2339,(R Z6896 u104 104),Z2339,Z2339⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3780,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5245,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1760,(R Z6082 u104 104),Z1760,Z1760⟩,⟨Z2652,Z7326,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z318 71),Z4248,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1113,(R (R Z5396 u90 90) u127 127),Z1113,Z1113⟩,⟨Z1925,(R Z6538 u28 28),Z1925,Z1925⟩,⟨(R u121 Z2957 121),Z7582,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z520 76),Z4399,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1369,Z5534,Z1369,Z1369⟩,⟨Z2183,Z6812,Z2183,Z2183⟩,⟨Z3327,(R (R Z7759 u28 28) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u78 Z702 78),Z4570,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R Z1605 u127 127),(R Z5707 u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u126 Z2391 126),Z6983,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3858,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z968 u84 84),Z5272,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u107 Z1808 107),Z6174,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u20 Z2682 20),Z7405,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4283 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1149 7),Z5433,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z6653 u104 104),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u57 Z3022 57),(R Z7613 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z581 76),Z4431,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u76 Z1430 76),(R Z5580 u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u107 Z2234 107),Z6850,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3382,(R Z7830 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z739 71),Z4675,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1654,Z5762,Z1654,Z1654⟩,⟨(R u48 Z2463 48),(R Z7097 u28 28),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3616⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3880,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1023,(R Z5328 u90 90),Z1023,Z1023⟩,⟨Z1833,Z6298,Z1833,Z1833⟩,⟨Z2843,(R Z7477 u116 116),Z2843,Z2843⟩⟩,⟨⟨(R Z386 u104 104),Z4318,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1210,Z5462,Z1210,Z1210⟩,⟨(R u71 Z2021 71),(R Z6743 u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z3119 u116 116),(R Z7655 u104 104),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u76 Z597 76),Z4473,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R Z1496 u125 125),Z5611,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u107 Z2276 107),Z6878,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3430⟩,⟨⟨(R u78 (R u76 Z796 76) 78),(R Z4731 u127 127),(R u78 (R u76 Z796 76) 78),(R u78 (R u76 Z796 76) 78)⟩,⟨(R u65 Z1703 65),(R Z5856 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2541 121),(R Z7168 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3677,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z817 1),(R Z5197 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1717,Z5958,Z1717,Z1717⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7209,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3886,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1047 u53 53),(R Z5338 u90 90),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1838,Z6338,Z1838,Z1838⟩,⟨(R u120 Z2857 120),(R Z7496 u104 104),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u1 Z398 1),Z4328,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u120 Z1224 120),Z5471,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u48 Z2041 48),Z6758,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z7680 u104 104) u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z620 u14 14),Z4490,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u126 Z1535 126),Z5627,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2295,Z6885,Z2295,Z2295⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3741,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z868 20),Z5224,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1749,(R Z6022 u116 116),Z1749,Z1749⟩,⟨(R (R Z2612 u116 116) u118 118),Z7280,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨Z289,Z4216,Z289,Z289⟩,⟨Z1086,(R Z5367 u90 90),Z1086,Z1086⟩,⟨(R Z1897 u53 53),Z6422,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z2944 57),(R Z7558 u104 104),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u78 Z473 78),Z4371,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5515,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 Z2128 121),(R Z6796 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3233 u64 64),(R Z7737 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z680 78),Z4532,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1581,Z5666,Z1581,Z1581⟩,⟨(R Z2347 u125 125),Z6911,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3789,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z917,Z5252,Z917,Z917⟩,⟨Z1765,Z6106,Z1765,Z1765⟩,⟨(R Z2660 u116 116),(R Z7356 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4259 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1128 u118 118),(R (R Z5411 u90 90) u127 127),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1936,(R Z6555 u28 28),Z1936,Z1936⟩,⟨Z2965,(R Z7591 u28 28),Z2965,Z2965⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),Z4413,(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨Z1381,Z5545,Z1381,Z1381⟩,⟨(R u107 Z2216 107),Z6822,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3351,(R Z7782 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z710 7),(R Z4585 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5716 u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u48 Z2404 48),Z7003,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3863,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z976 20),(R Z5291 u127 127),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1822,(R Z6226 u116 116),Z1822,Z1822⟩,⟨(R u117 Z2764 117),(R Z7421 u116 116),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4294 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1167 71),(R Z5442 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1984 7),(R Z6694 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7621 u116 116),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u76 Z586 76),Z4447,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1461,Z5592,Z1461,Z1461⟩,⟨(R u107 Z2239 107),Z6863,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3390,Z7839,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z748 71),(R Z4689 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1663 1),(R Z5778 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u48 Z2477 48) u64 64),(R Z7126 u116 116),(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3696,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z840 65),(R Z5206 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1726,Z5974,Z1726,Z1726⟩,⟨Z2573,Z7232,Z2573,Z2573⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4191 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u117 Z1056 117),(R Z5344 u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1853,(R Z6362 u28 28),Z1853,Z1853⟩,⟨(R u120 Z2913 120),(R Z7502 u28 28),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u65 Z422 65),Z4339,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),Z5486,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2089 57),Z6770,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 Z3188 62),(R Z7693 u28 28),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨Z625,Z4506,Z625,Z625⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5641,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2318,Z6889,Z2318,Z2318⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3759,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z877 20),Z5233,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1753,Z6038,Z1753,Z1753⟩,⟨Z2620,(R Z7310 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R u78 Z293 78),Z4229,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R Z1098 u30 30),(R Z5376 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u117 Z1903 117),Z6434,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2948 57),Z7563,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z484 78),Z4377,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1341,Z5521,Z1341,Z1341⟩,⟨Z2151,Z6803,Z2151,Z2151⟩,⟨(R u126 Z3303 126),(R (R Z7749 u28 28) u104 104),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u78 Z687 78),Z4547,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1590,Z5681,Z1590,Z1590⟩,⟨(R u62 Z2356 62),Z6940,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z943,Z5260,Z943,Z943⟩,⟨(R Z1790 u43 43),Z6122,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2668,Z7367,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z328 71),(R Z4266 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1137 7),Z5421,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1949,Z6586,Z1949,Z1949⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z7595 u28 28) u116 116),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4418 u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1389,Z5561,Z1389,Z1389⟩,⟨(R u107 Z2221 107),Z6833,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3359,(R Z7792 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z719 7),Z4628,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1638,(R Z5731 u127 127),Z1638,Z1638⟩,⟨(R u107 Z2438 107),(R (R Z7029 u104 104) u116 116),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3596⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3873,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z983 20),Z5305,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1826,Z6246,Z1826,Z1826⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7447 u28 28),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4307 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1174 71),Z5448,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1992 7),Z6725,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7630 u116 116),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u76 Z590 76),Z4452,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1471 u30 30),Z5598,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u48 Z2253 48),(R Z6867 u116 116),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3417⟩,⟨⟨Z758,Z4702,Z758,Z758⟩,⟨Z1680,Z5823,Z1680,Z1680⟩,⟨Z2507,(R Z7153 u104 104),Z2507,Z2507⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3712,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),Z5210,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1735,Z5994,Z1735,Z1735⟩,⟨Z2582,(R Z7250 u28 28),Z2582,Z2582⟩⟩,⟨⟨Z266,Z4199,Z266,Z266⟩,⟨(R u117 Z1067 117),(R Z5352 u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1868 u116 116),Z6374,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),(R Z7522 u28 28),(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩⟩,⟨⟨Z436,Z4348,Z436,Z436⟩,⟨(R u57 Z1248 57),(R Z5498 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6779,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3202 126),(R Z7718 u104 104),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4512 u127 127),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1560,(R Z5652 u127 127),Z1560,Z1560⟩,⟨Z2330,Z6893,Z2330,Z2330⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3775,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z897,Z5237,Z897,Z897⟩,⟨Z1757,(R Z6062 u28 28),Z1757,Z1757⟩,⟨Z2635,(R Z7322 u28 28),Z2635,Z2635⟩⟩,⟨⟨(R u7 Z305 7),Z4235,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1103,(R Z5391 u90 90),Z1103,Z1103⟩,⟨(R u117 Z1914 117),(R Z6486 u116 116),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2953 121),Z7572,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z4384,(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R Z1364 u28 28),Z5530,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2162,(R Z6808 u28 28),Z2162,Z2162⟩,⟨Z3322,(R Z7755 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u78 Z699 78),Z4566,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1602 u127 127),Z5696,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u126 Z2380 126),Z6965,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3840,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z964 u84 84),(R Z5267 u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1797,Z6154,Z1797,Z1797⟩,⟨(R u20 Z2676 20),(R Z7386 u116 116),(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4274 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1145 7),Z5429,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1968,(R Z6622 u116 116),Z1968,Z1968⟩,⟨Z3018,Z7602,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z578 76),Z4427,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1393,Z5575,Z1393,Z1393⟩,⟨(R u107 Z2230 107),(R (R Z6843 u28 28) u104 104),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3376,(R Z7823 u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z725 7),(R Z4647 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1643,Z5745,Z1643,Z1643⟩,⟨(R u48 Z2458 48),Z7062,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3613⟩⟩,⟨⟨⟨Z141,Z3877,Z141,Z141⟩,⟨(R (R u20 Z992 20) u28 28),(R Z5319 u90 90),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1830,Z6271,Z1830,Z1830⟩,⟨(R u62 Z2792 62),(R Z7469 u104 104),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z365 71),Z4314,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u20 Z1193 20),Z5456,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u71 Z2016 71),Z6740,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7648 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4466 u127 127),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1487,Z5606,Z1487,Z1487⟩,⟨(R u107 Z2270 107),Z6873,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3425⟩,⟨⟨(R u78 Z787 78),(R Z4707 u127 127),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u65 Z1695 65),(R Z5831 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2521 57),(R Z7161 u116 116),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z856 65),Z5220,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1741,Z6007,Z1741,Z1741⟩,⟨Z2596,Z7262,Z2596,Z2596⟩⟩,⟨⟨(R Z271 u14 14),Z4211,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1079,(R Z5361 u90 90),Z1079,Z1079⟩,⟨Z1873,Z6390,Z1873,Z1873⟩,⟨(R u57 Z2940 57),Z7533,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z461 u12 12) u14 14),Z4363,(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,⟨(R u121 Z1276 121),Z5509,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6788 u104 104),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3209 126),(R Z7728 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z641,Z4523,Z641,Z641⟩,⟨Z1572,Z5658,Z1572,Z1572⟩,⟨(R Z2342 u125 125),Z6897,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3782,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z913 u84 84),(R Z5246 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1761,Z6086,Z1761,Z1761⟩,⟨Z2655,Z7329,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z319 71),(R Z4249 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1114,(R Z5403 u90 90),Z1114,Z1114⟩,⟨Z1927,(R Z6542 u28 28),Z1927,Z1927⟩,⟨(R u121 Z2961 121),(R Z7586 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z522 76),Z4400,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1372,Z5536,Z1372,Z1372⟩,⟨Z2185,(R Z6813 u104 104),Z2185,Z2185⟩,⟨Z3333,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3333,Z3333⟩⟩,⟨⟨(R u78 Z703 78),Z4571,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1606,Z5709,Z1606,Z1606⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z6992 u28 28),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3859,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z969,Z5275,Z969,Z969⟩,⟨Z1814,Z6178,Z1814,Z1814⟩,⟨(R u20 Z2686 20),(R Z7409 u116 116),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4284 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1158 71),Z5435,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1975 u118 118),(R Z6674 u104 104),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z3029 57),(R Z7616 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z582 76),Z4432,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u76 Z1439 76),(R Z5586 u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u107 Z2235 107),Z6852,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3384,(R Z7834 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z740 71),Z4676,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1655,Z5766,Z1655,Z1655⟩,⟨(R u48 Z2465 48),Z7100,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3618⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3881,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1025,(R Z5329 u90 90),Z1025,Z1025⟩,⟨Z1834,(R Z6310 u28 28),Z1834,Z1834⟩,⟨(R (R Z2848 u53 53) u56 56),(R (R Z7481 u104 104) u116 116),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨Z387,Z4322,Z387,Z387⟩,⟨(R u120 Z1212 120),(R Z5463 u127 127),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u71 Z2022 71),Z6744,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3120,(R Z7671 u116 116),Z3120,Z3120⟩⟩,⟨⟨(R u76 Z598 76),Z4474,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R Z1497 u125 125),Z5612,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u107 (R u76 Z2277 76) 107),(R Z6879 u116 116),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,Z3441⟩,⟨⟨(R u78 Z798 78),(R Z4732 u127 127),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u65 Z1704 65),(R Z5862 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2542 121),Z7179,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3689,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z823 1),(R Z5198 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1720,Z5962,Z1720,Z1720⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7213 u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3927,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1049 u53 53),(R (R Z5339 u90 90) u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1842,(R Z6342 u116 116),Z1842,Z1842⟩,⟨(R u120 Z2858 120),Z7497,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u1 Z405 1),Z4330,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u120 Z1228 120),(R Z5472 u127 127),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u48 Z2048 48),(R Z6759 u104 104),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7683 u116 116),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z621 u14 14),Z4494,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5630,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨Z2308,Z6886,Z2308,Z2308⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3754,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z869,Z5225,Z869,Z869⟩,⟨Z1750,Z6026,Z1750,Z1750⟩,⟨Z2613,(R Z7281 u116 116),Z2613,Z2613⟩⟩,⟨⟨(R u78 Z290 78),Z4221,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1088,(R Z5371 u90 90),Z1088,Z1088⟩,⟨Z1899,Z6425,Z1899,Z1899⟩,⟨(R u57 Z2945 57),(R (R Z7559 u104 104) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u78 (R u76 Z477 76) 78),Z4372,(R u78 (R u76 Z477 76) 78),(R u78 (R u76 Z477 76) 78)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5516,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2136,Z6797,Z2136,Z2136⟩,⟨(R Z3234 u64 64),(R (R Z7739 u28 28) u116 116),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z681 78),Z4534,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1582,Z5667,Z1582,Z1582⟩,⟨Z2348,(R Z6915 u116 116),Z2348,Z2348⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z926 20),Z5256,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1777,Z6110,Z1777,Z1777⟩,⟨(R Z2661 u116 116),(R Z7358 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4260 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1129,(R (R Z5417 u90 90) u127 127),Z1129,Z1129⟩,⟨Z1937,(R Z6558 u28 28),Z1937,Z1937⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7592 u28 28) u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u107 Z535 107),Z4414,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1384,Z5549,Z1384,Z1384⟩,⟨(R u107 Z2217 107),Z6823,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3352,(R Z7785 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z713 7),(R Z4586 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1634,Z5726,Z1634,Z1634⟩,⟨(R u48 Z2409 48),(R Z7020 u116 116),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3593⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3864,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z977 20),Z5298,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1823,Z6234,Z1823,Z1823⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7425,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4295 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1169 71),Z5443,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1986 7),(R Z6695 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3048 121),Z7622,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z587 76),Z4448,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1464,Z5593,Z1464,Z1464⟩,⟨(R u107 Z2240 107),(R Z6864 u104 104),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3412,(R (R Z7844 u104 104) u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z749 71),(R Z4690 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1666 1),Z5781,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R u48 Z2478 48) u64 64),(R Z7131 u28 28),(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3707,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z843 65),(R (R Z5207 u90 90) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1729,Z5978,Z1729,Z1729⟩,⟨Z2576,(R Z7236 u116 116),Z2576,Z2576⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4192 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u117 Z1058 117),(R Z5346 u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1859,(R Z6363 u28 28),Z1859,Z1859⟩,⟨(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R Z7512 u28 28),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u65 Z424 65),Z4340,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),(R Z5487 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2091 57),Z6772,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 Z3191 62),(R (R Z7695 u28 28) u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u78 Z626 78),Z4508,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1553,(R Z5642 u127 127),Z1553,Z1553⟩,⟨Z2319,Z6890,Z2319,Z2319⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3760,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z879 20),(R Z5234 u127 127),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1754,Z6042,Z1754,Z1754⟩,⟨Z2623,Z7312,Z2623,Z2623⟩⟩,⟨⟨Z296,Z4230,Z296,Z296⟩,⟨(R Z1100 u30 30),(R Z5377 u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u117 Z1905 117),Z6438,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2949 121),(R Z7564 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z493,Z4379,Z493,Z493⟩,⟨Z1358,Z5522,Z1358,Z1358⟩,⟨Z2157,(R Z6804 u116 116),Z2157,Z2157⟩,⟨(R u126 (R u120 Z3305 120) 126),(R (R Z7752 u28 28) u116 116),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u78 Z689 78),Z4548,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1591,Z5685,Z1591,Z1591⟩,⟨(R u62 (R u48 Z2360 48) 62),(R Z6949 u28 28),(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3833,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z954,Z5262,Z954,Z954⟩,⟨(R Z1791 u43 43),(R Z6130 u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u20 Z2670 20),(R Z7381 u116 116),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4270 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1139 7),Z5423,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1950,(R Z6594 u116 116),Z1950,Z1950⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7596 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4419 u127 127),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1390,Z5564,Z1390,Z1390⟩,⟨(R u107 Z2222 107),(R Z6837 u116 116),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3372,(R Z7803 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z720 7),Z4631,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1640,Z5738,Z1640,Z1640⟩,⟨(R u107 Z2440 107),(R Z7032 u116 116),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3608⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3874,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z986 20),(R Z5312 u127 127),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1827,Z6247,Z1827,Z1827⟩,⟨(R (R u117 Z2771 117) u125 125),(R (R Z7451 u28 28) u116 116),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4308 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1175 71),Z5452,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1995 7),(R Z6726 u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3071,Z7637,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z591 76),Z4462,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R Z1472 u30 30),Z5600,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u48 Z2254 48),(R Z6869 u104 104),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3420⟩,⟨⟨(R u48 Z778 48),Z4703,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R u65 Z1689 65),Z5826,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2509 57),(R Z7156 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3713,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),Z5211,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1738,Z5998,Z1738,Z1738⟩,⟨Z2584,(R Z7251 u28 28),Z2584,Z2584⟩⟩,⟨⟨(R Z268 u14 14),Z4200,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1070,(R Z5353 u90 90),Z1070,Z1070⟩,⟨(R (R Z1869 u104 104) u116 116),Z6378,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R Z7523 u28 28),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨Z440,Z4350,Z440,Z440⟩,⟨(R u57 Z1253 57),Z5501,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2115 121),Z6780,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3203 126),Z7719,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u78 Z632 78),Z4514,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1564,Z5653,Z1564,Z1564⟩,⟨Z2332,Z6894,Z2332,Z2332⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3776,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z909,Z5239,Z909,Z909⟩,⟨Z1758,Z6070,Z1758,Z1758⟩,⟨Z2637,Z7323,Z2637,Z2637⟩⟩,⟨⟨(R u7 Z316 7),Z4236,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1105,(R Z5392 u90 90),Z1105,Z1105⟩,⟨Z1919,(R Z6526 u116 116),Z1919,Z1919⟩,⟨(R u121 Z2955 121),Z7575,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z4391,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R Z1365 u28 28),(R Z5531 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2173,Z6809,Z2173,Z2173⟩,⟨Z3323,(R Z7756 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u78 Z700 78),Z4567,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R Z1603 u127 127),(R Z5697 u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u126 Z2382 126),Z6979,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3841,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z966 u84 84),Z5269,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u107 Z1799 107),(R Z6162 u116 116),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2680,(R Z7393 u116 116),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z333 71),(R Z4275 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1146 7),Z5431,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6634 u104 104),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u57 Z3019 57),(R Z7607 u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u76 Z579 76),Z4428,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u76 Z1426 76),(R Z5576 u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u107 Z2232 107),(R (R Z6846 u28 28) u116 116),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3378,(R (R Z7825 u104 104) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z733 71),(R Z4648 u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1649,(R Z5746 u127 127),Z1649,Z1649⟩,⟨(R u48 Z2459 48),(R Z7066 u116 116),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3614⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3878,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R u20 Z995 20) u28 28),(R Z5321 u90 90),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨Z1831,Z6278,Z1831,Z1831⟩,⟨Z2825,(R Z7472 u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z366 71),Z4315,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1196,Z5458,Z1196,Z1196⟩,⟨(R u71 Z2018 71),Z6741,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3097 u28 28) u64 64),(R (R Z7650 u28 28) u116 116),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4467 u127 127),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1490,(R Z5607 u127 127),Z1490,Z1490⟩,⟨(R u107 Z2271 107),(R Z6874 u104 104),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3427⟩,⟨⟨(R u76 Z790 76),(R Z4708 u127 127),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1698 65),(R Z5837 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2535 121),Z7162,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3737,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z859,(R Z5221 u127 127),Z859,Z859⟩,⟨Z1743,(R Z6010 u104 104),Z1743,Z1743⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z7276 u116 116),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨Z286,Z4212,Z286,Z286⟩,⟨Z1080,(R (R Z5362 u90 90) u127 127),Z1080,Z1080⟩,⟨Z1876,(R Z6394 u116 116),Z1876,Z1876⟩,⟨(R u57 Z2941 57),Z7535,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),Z4364,(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨(R u121 Z1277 121),Z5510,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6791 u116 116),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7734 u28 28),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z644,Z4524,Z644,Z644⟩,⟨Z1574,Z5661,Z1574,Z1574⟩,⟨(R Z2344 u125 125),Z6898,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3783,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z5247,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1762,Z6090,Z1762,Z1762⟩,⟨Z2657,Z7337,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z320 71),(R Z4254 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1124 u118 118),(R Z5406 u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1928,(R Z6546 u28 28),Z1928,Z1928⟩,⟨(R u121 Z2962 121),(R Z7588 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),Z4402,(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨Z1373,Z5540,Z1373,Z1373⟩,⟨Z2186,Z6815,Z2186,Z2186⟩,⟨Z3337,(R (R Z7764 u28 28) u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u78 Z704 78),Z4582,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1614,Z5711,Z1614,Z1614⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6995 u28 28),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3860,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z971 20),(R Z5276 u127 127),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1818,Z6182,Z1818,Z1818⟩,⟨(R u117 Z2757 117),(R Z7413 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4290 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1161 71),Z5437,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z6678 u104 104),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u57 Z3031 57),(R Z7618 u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z583 76),Z4439,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5587,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u107 Z2236 107),Z6856,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3385,(R (R Z7835 u104 104) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z742 71),Z4686,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1656,(R Z5767 u127 127),Z1656,Z1656⟩,⟨(R u48 Z2467 48),Z7101,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3619⟩⟩,⟨⟨⟨Z194,Z3882,Z194,Z194⟩,⟨Z1028,(R Z5330 u90 90),Z1028,Z1028⟩,⟨Z1835,Z6314,Z1835,Z1835⟩,⟨(R u120 (R u117 Z2852 117) 120),Z7490,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u1 Z389 1),Z4325,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u120 Z1217 120),Z5465,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u71 Z2023 71),Z6745,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3121 u116 116),(R Z7673 u104 104),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z599,Z4476,Z599,Z599⟩,⟨(R Z1498 u125 125),Z5615,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u107 (R u76 Z2278 76) 107),Z6880,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,Z3443⟩,⟨⟨(R u76 Z801 76),(R Z5193 u90 90),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1706,(R Z5868 u127 127),Z1706,Z1706⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7182,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3670⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34847 ok34847)
