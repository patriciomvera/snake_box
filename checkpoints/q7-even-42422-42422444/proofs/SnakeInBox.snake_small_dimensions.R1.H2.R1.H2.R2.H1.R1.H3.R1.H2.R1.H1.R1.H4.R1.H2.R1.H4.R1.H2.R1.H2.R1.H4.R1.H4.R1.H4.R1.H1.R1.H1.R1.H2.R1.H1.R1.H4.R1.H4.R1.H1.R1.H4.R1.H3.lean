import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1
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
private def s44385 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326217) (lf 7969786163542802956324) (lf 57349)) (node (lf 1318945) (lf 123151745237003) (lf 1318945) (lf 1318945)) (node (lf 1663171) (lf 8855256905078282829868) (lf 1663171) (lf 1663171)) (node (lf 1008928926440472734) (lf 9150612004428334268512) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 1269899) (lf 3178801) (lf 1269899) (lf 1269899)) (node (lf 22542605918217) (lf 1008926172627337306) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291233317385788735498) (lf 8633941017687197483062) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577847463) (lf 1130494776270176282) (lf 16577847463) (lf 16577847463))) (node (node (lf 10403111059) (lf 3539301) (lf 10403111059) (lf 10403111059)) (node (lf 7449468967) (lf 954848888547131420) (lf 7449468967) (lf 7449468967)) (node (lf 51132995510293) (lf 1053959967663112250) (lf 51132995510293) (lf 51132995510293)) (node (lf 1941733) (lf 1130531064717836382) (lf 1941733) (lf 1941733))) (node (node (lf 32437673631771) (lf 116553870016523) (lf 32437673631771) (lf 32437673631771)) (node (lf 101717107859607) (lf 900819985864507432) (lf 101717107859607) (lf 101717107859607)) (node (lf 9150593986187843240136) (lf 8634040106774604464200) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 8121147447) (lf 8560262104693537964044) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1335429) (lf 3277077) (lf 972878685991010346) (lf 1335429)) (node (lf 12953329821) (lf 900825487919087680) (lf 12953329821) (lf 12953329821)) (node (lf 14295802051) (lf 8265006130714777223212) (lf 14295802051) (lf 14295802051)) (node (lf 123709890961569) (lf 1130484879457419272) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 11611119757) (lf 3547567) (lf 11611119757) (lf 11611119757)) (node (lf 32438747488291) (lf 1053967666459263076) (lf 32438747488291) (lf 32438747488291)) (node (lf 129757137682628) (lf 9150539923744552026166) (lf 129757137682628) (lf 129757137682628)) (node (lf 13282196226605859799080) (lf 1130522264463933472) (lf 13282196226605859799080) (lf 13282196226605859799080))) (node (node (lf 14295474325) (lf 3391859) (lf 14295474325) (lf 14295474325)) (node (lf 62125695672361) (lf 9150449837458353291292) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232775720983) (lf 1117021358502264890) (lf 52232775720983) (lf 52232775720983)) (node (lf 16175194287) (lf 1071957875511640072) (lf 16175194287) (lf 16175194287))) (node (node (lf 981871590655615114) (lf 94561892663307) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1581241) (lf 136347495383080) (lf 1581241) (lf 1581241)) (node (lf 120410684874907) (lf 8043744303011894837332) (lf 120410684874907) (lf 120410684874907)) (node (lf 141303956299961) (lf 5903651740395191353366) (lf 141303956299961) (lf 141303956299961)))) (node (node (node (lf 4630618117) (lf 3473693) (lf 1044946176573243466) (lf 4630618117)) (node (lf 12013838499) (lf 1080969471201902603) (lf 12013838499) (lf 12013838499)) (node (lf 1695945) (lf 8412679162496524402732) (lf 1695945) (lf 1695945)) (node (lf 1925347) (lf 1130488178260787212) (lf 1925347) (lf 1925347))) (node (node (lf 1433739) (lf 3342673) (lf 1433739) (lf 1433739)) (node (lf 33538124898341) (lf 954848888546983964) (lf 33538124898341) (lf 33538124898341)) (node (lf 1827023) (lf 8855464076158700388406) (lf 1827023) (lf 1827023)) (node (lf 61030076801099) (lf 1130514568285077542) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 12282224791) (lf 3473789) (lf 12282224791) (lf 12282224791)) (node (lf 132504104607889) (lf 8043744272225569259548) (lf 132504104607889) (lf 132504104607889)) (node (lf 53332287348821) (lf 9150539929242110165056) (lf 53332287348821) (lf 53332287348821)) (node (lf 141303419314353) (lf 8559955859918876213260) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 85837127663781805736230924) (lf 1116987274916986924) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4362559543) (lf 963886874261880872) (lf 4362559543) (lf 4362559543)) (node (lf 14832853149) (lf 8855464092651374805076) (lf 14832853149) (lf 14832853149)) (node (lf 2056429) (lf 7969759136447480545306) (lf 2056429) (lf 2056429)))) (node (node (node (lf 1122313) (lf 3326247) (lf 1122313) (lf 1122313)) (node (lf 11611185285) (lf 1008922874092453972) (lf 11611185285) (lf 11611185285)) (node (lf 14564270277) (lf 864791188308705334) (lf 14564270277) (lf 14564270277)) (node (lf 1062977070778040516) (lf 1130525562193559572) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 401425) (lf 3473755) (lf 401425) (lf 401425)) (node (lf 130304007577765) (lf 8633850931400998748188) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107619411) (lf 981894675969933370) (lf 6107619411) (lf 6107619411)) (node (lf 9224435015574619766954) (lf 1130531061630828592) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 12416458901) (lf 900805696709787676) (lf 12416458901) (lf 12416458901)) (node (lf 12282388627) (lf 8855464061865049227292) (lf 12282388627) (lf 12282388627)) (node (lf 14564384981) (lf 8634103152771341254720) (lf 14564384981) (lf 14564384981)) (node (lf 2023651) (lf 7231889365801174908940) (lf 2023651) (lf 2023651))) (node (node (lf 2214846487) (lf 1053942377691824182) (lf 2214846487) (lf 2214846487)) (node (lf 141300197695665) (lf 1080987063388209192) (lf 141300197695665) (lf 141300197695665)) (node (lf 6376087639) (lf 9150611998930776129622) (lf 6376087639) (lf 6376087639)) (node (lf 1157561459784024256) (lf 8781650062872800903194) (lf 1157561459784024256) (lf 1157561459784024256))))) (node (node (node (node (lf 548869) (lf 3260685) (lf 828759099599880230) (lf 548869)) (node (lf 53330676293661) (lf 125353654517818) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235375299) (lf 954857684640153644) (lf 15235375299) (lf 15235375299)) (node (lf 6510338141) (lf 8855491123045232099428) (lf 6510338141) (lf 6510338141))) (node (node (lf 24740152582149) (lf 3359035) (lf 24740152582149) (lf 24740152582149)) (node (lf 57727112241161) (lf 1053962168901124186) (lf 57727112241161) (lf 57727112241161)) (node (lf 14698504387) (lf 7896107283534492270646) (lf 14698504387) (lf 14698504387)) (node (lf 1908841) (lf 138001058578458) (lf 1908841) (lf 1908841))) (node (node (lf 14161240211) (lf 3441003) (lf 14161240211) (lf 14161240211)) (node (lf 16040468655) (lf 1026906483658801180) (lf 16040468655) (lf 16040468655)) (node (lf 102762974726246480931749908) (lf 1026940568519524410) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7584211051) (lf 6272523563778688778248) (lf 7584211051) (lf 7584211051))) (node (node (lf 50031738724379) (lf 125353654517800) (lf 50031738724379) (lf 50031738724379)) (node (lf 828762948696850582) (lf 1008906378532012072) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 52232909905995) (lf 8412697192288196706376) (lf 52232909905995) (lf 52232909905995)) (node (lf 2040055) (lf 828747003763834900) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1597579) (lf 3227927) (lf 7969903260431649685546) (lf 1597579)) (node (lf 12953329809) (lf 963875879145439243) (lf 12953329809) (lf 12953329809)) (node (lf 15369576645) (lf 9150449846254446313516) (lf 15369576645) (lf 15369576645)) (node (lf 9445746397716005191840) (lf 1130493675550572552) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 253963) (lf 3260741) (lf 253963) (lf 253963)) (node (lf 90068884532267569981440010) (lf 1117018059967332363) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1062970471896088716) (lf 8855401025763917086774) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16712081641) (lf 1130494776941264932) (lf 16712081641) (lf 16712081641))) (node (node (lf 10537312389) (lf 3408249) (lf 10537312389) (lf 10537312389)) (node (lf 62126769446953) (lf 8265042150715703230492) (lf 62126769446953) (lf 62126769446953)) (node (lf 12618104422856248672278) (lf 8043681241621995257920) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1974385) (lf 5534689831825006821388) (lf 1974385) (lf 1974385))) (node (node (lf 18143888236565) (lf 900814492802809900) (lf 18143888236565) (lf 18143888236565)) (node (lf 4094124075) (lf 981890277923356712) (lf 4094124075) (lf 4094124075)) (node (lf 9224362949183415074970) (lf 8855401042256591503444) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1153058410315186360) (lf 1044936278686892054) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 10000343173) (lf 3211553) (lf 1071975470918910040) (lf 10000343173)) (node (lf 15235080355) (lf 1116998270033264704) (lf 15235080355) (lf 15235080355)) (node (lf 1761487) (lf 8634058105779951190060) (lf 1761487) (lf 1761487)) (node (lf 15772442787) (lf 1130500272888872972) (lf 15772442787) (lf 15772442787))) (node (node (lf 1695919) (lf 3473749) (lf 1695919) (lf 1695919)) (node (lf 33538393350181) (lf 1026906483658653724) (lf 33538393350181) (lf 33538393350181)) (node (lf 7584096335) (lf 9150666024534118629430) (lf 7584096335) (lf 7584096335)) (node (lf 13355938164705535475786) (lf 1130534359494672422) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 963870386419851410) (lf 3383707) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8855301943827497320592) (lf 8855401011470265925660) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 66526963769431) (lf 8634040102376557953088) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153054011731837104) (lf 828747003226963980) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 86322065875085) (lf 864791188308672523) (lf 86322065875085) (lf 86322065875085)) (node (lf 532535) (lf 1080980466318344232) (lf 532535) (lf 532535)) (node (lf 1810645) (lf 9150666041026793046100) (lf 1810645) (lf 1810645)) (node (lf 1941725) (lf 828759098794573850) (lf 1941725) (lf 1941725)))) (node (node (node (lf 9740205152082650513412) (lf 3162411) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1026915284114751620) (lf 1080980466318344203) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564270217) (lf 981884780365168694) (lf 14564270217) (lf 14564270217)) (node (lf 1062977070777794724) (lf 1130493676490096662) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 10805715081) (lf 3244383) (lf 10805715081) (lf 10805715081)) (node (lf 1062946280693907596) (lf 7084369465202851627036) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14295916739) (lf 1080973869248479290) (lf 14295916739) (lf 14295916739)) (node (lf 7315742821) (lf 138003608961118) (lf 7315742821) (lf 7315742821))) (node (node (lf 14564139157) (lf 1053928084040663068) (lf 14564139157) (lf 14564139157)) (node (lf 12416491669) (lf 9150666010240467468316) (lf 12416491669) (lf 12416491669)) (node (lf 14564384969) (lf 9150639008433912496192) (lf 14564384969) (lf 14564384969)) (node (lf 2056403) (lf 8560054939110678544396) (lf 2056403) (lf 2056403))) (node (node (lf 253979) (lf 1116992772475125814) (lf 253979) (lf 253979)) (node (lf 140750441873584) (lf 1117018059967332392) (lf 140750441873584) (lf 140750441873584)) (node (lf 105784551419033653416149022) (lf 8412724223781565628506) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227907) (lf 8781442900588476366880) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 155659) (lf 3211535) (lf 972878685722574886) (lf 155659)) (node (lf 10625756967207516225552) (lf 131948912001031) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 55531042054213) (lf 1026915279751823404) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510321697) (lf 137997837049864) (lf 6510321697) (lf 6510321697))) (node (node (lf 9887580933094851559428) (lf 3277119) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 57727649128457) (lf 1117012563684425818) (lf 57727649128457) (lf 57727649128457)) (node (lf 129207314768067) (lf 8633977046484216512566) (lf 129207314768067) (lf 129207314768067)) (node (lf 66527500738633) (lf 1130525562596212762) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1243008891726479364) (lf 3285391) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1071953480082866342) (lf 7379562406379015110684) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 119311307415701) (lf 1026943867054456890) (lf 119311307415701) (lf 119311307415701)) (node (lf 7584210991) (lf 828753600028393480) (lf 7584210991) (lf 7584210991))) (node (node (lf 85232590831888008332066826) (lf 131948911853579) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1107986675685179542) (lf 105557411708968) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 12765570287955625000986) (lf 8634085142770878251080) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 2023607) (lf 828750302298767380) (lf 2023607) (lf 2023607)))) (node (node (node (lf 873787397950750852) (lf 3162395) (lf 1044936280431722544) (lf 873787397950750852)) (node (lf 1335331) (lf 1008911876090232839) (lf 1335331) (lf 1335331)) (node (lf 125907571875973) (lf 7896161321232462676012) (lf 125907571875973) (lf 125907571875973)) (node (lf 1859683) (lf 138001058430984) (lf 1859683) (lf 1859683))) (node (node (lf 647199) (lf 3244363) (lf 647199) (lf 647199)) (node (lf 8633859947400709554314) (lf 1117021358502264843) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 778319) (lf 8634058111277509328950) (lf 778319) (lf 778319)) (node (lf 132506789388489) (lf 1130514568150859812) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 47830836371475) (lf 3506553) (lf 47830836371475) (lf 47830836371475)) (node (lf 91882494649641645491191824) (lf 9150485866255372320796) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 122610110881943) (lf 8855337980866691924032) (lf 122610110881943) (lf 122610110881943)) (node (lf 7584210993) (lf 6124985642184786214924) (lf 7584210993) (lf 7584210993))) (node (node (lf 33537051025429) (lf 1008900880973791243) (lf 33537051025429) (lf 33537051025429)) (node (lf 3959775259) (lf 1080969471201902632) (lf 3959775259) (lf 3959775259)) (node (lf 6241869909) (lf 8634058127770183745620) (lf 6241869909) (lf 6241869909)) (node (lf 2056427) (lf 828750302701420570) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11074117765) (lf 3178789) (lf 8560262135479863541828) (lf 11074117765)) (node (lf 1351717) (lf 1008916274136809483) (lf 1351717) (lf 1351717)) (node (lf 7047028805) (lf 8855446056262632734764) (lf 7047028805) (lf 7047028805)) (node (lf 107598678076773038304280644) (lf 1130485979774369812) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 2214731789) (lf 3178841) (lf 2214731789) (lf 2214731789)) (node (lf 90673421184014633310388236) (lf 774704901707366428) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1513271052682723344) (lf 981890277923356730) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 13355938164155175485482) (lf 1130525563669954602) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 14563860629) (lf 3506559) (lf 14563860629) (lf 14563860629)) (node (lf 3959873587) (lf 8634058096983858167836) (lf 3959873587) (lf 3959873587)) (node (lf 66526426865737) (lf 8412697187890150195264) (lf 66526426865737) (lf 66526426865737)) (node (lf 958515) (lf 8781343810401557757964) (lf 958515) (lf 958515))) (node (node (lf 121506572181645) (lf 963870381587218443) (lf 121506572181645) (lf 121506572181645)) (node (lf 483383) (lf 1026938369496236072) (lf 483383) (lf 483383)) (node (lf 53332690034775) (lf 8855419057754612645974) (lf 53332690034775) (lf 53332690034775)) (node (lf 909407) (lf 972878684917268506) (lf 909407) (lf 909407)))) (node (node (node (lf 13490069641) (lf 3309867) (lf 13490069641) (lf 13490069641)) (node (lf 10846892702916925472774) (lf 1026938369496236043) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 128106595131529) (lf 1080963973643714614) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577847529) (lf 138001058545686) (lf 16577847529) (lf 16577847529))) (node (node (lf 1204243) (lf 3440993) (lf 1204243) (lf 1204243)) (node (lf 3288719403) (lf 8043600157037493141532) (lf 3288719403) (lf 3288719403)) (node (lf 14430134419) (lf 1008922871206674490) (lf 14430134419) (lf 14430134419)) (node (lf 7315693613) (lf 1130525565414785092) (lf 7315693613) (lf 7315693613))) (node (node (lf 14564139145) (lf 94567328481320) (lf 14564139145) (lf 14564139145)) (node (lf 11946721428) (lf 954857684640038952) (lf 11946721428) (lf 11946721428)) (node (lf 15101272277) (lf 8265096218100487585864) (lf 15101272277) (lf 15101272277)) (node (lf 1728691) (lf 8191147079233580695564) (lf 1728691) (lf 1728691))) (node (node (lf 778271) (lf 109960491499578) (lf 778271) (lf 778271)) (node (lf 1597507) (lf 7084369473998944649260) (lf 1597507) (lf 1597507)) (node (lf 123710025162959) (lf 8634103167064992415834) (lf 123710025162959) (lf 123710025162959)) (node (lf 3350935) (lf 8560262115688654241824) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548899) (lf 3326223) (lf 8560262118987189125158) (lf 548899)) (node (lf 12953329823) (lf 136347495383051) (lf 12953329823) (lf 12953329823)) (node (lf 11953940565910847266820) (lf 7379562415175108132908) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 123710025212065) (lf 138002266234954) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 11611021453) (lf 3440961) (lf 11611021453) (lf 11611021453)) (node (lf 10920940892388331913224) (lf 1080987063388209163) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 14832722061) (lf 8043735279319965663286) (lf 14832722061) (lf 14832722061)) (node (lf 66528037642281) (lf 1130494776672829472) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14295408787) (lf 3441009) (lf 14295408787) (lf 14295408787)) (node (lf 62125695688745) (lf 8265006121918684200988) (lf 62125695688745) (lf 62125695688745)) (node (lf 972894631594852500) (lf 1053967664244621370) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16175194347) (lf 7969786148149640167432) (lf 16175194347) (lf 16175194347))) (node (node (lf 120407060603027) (lf 819749693805658119) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711622839) (lf 123151745237032) (lf 16711622839) (lf 16711622839)) (node (lf 122610379350219) (lf 9150611991234194735176) (lf 122610379350219) (lf 122610379350219)) (node (lf 1693419988264583272) (lf 828759098391920660) (lf 1693419988264583272) (lf 1693419988264583272)))) (node (node (node (lf 2483101701) (lf 3293467) (lf 8781623053369664536624) (lf 2483101701)) (node (lf 6644097059) (lf 1026926277485690944) (lf 6644097059) (lf 6644097059)) (node (lf 125908377182341) (lf 8634031084182186917932) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876195) (lf 1130531058946473992) (lf 1876195) (lf 1876195))) (node (node (lf 1302673) (lf 3211601) (lf 1302673) (lf 1302673)) (node (lf 1417261) (lf 774704900767809564) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 8634085132875273601078) (lf 7449862223) (lf 7449862223)) (node (lf 1925227) (lf 1130496976098770982) (lf 1925227) (lf 1925227))) (node (node (lf 10256777044239291965446) (lf 3375485) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 132504104607919) (lf 8412670146501176623132) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430134423) (lf 8265096213702441074752) (lf 14430134423) (lf 14430134423)) (node (lf 141303419363561) (lf 7231790286609372577804) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 51129505521677) (lf 1053936880133685292) (lf 51129505521677) (lf 51129505521677)) (node (lf 4094124061) (lf 1008916274136809512) (lf 4094124061) (lf 4094124061)) (node (lf 6241820701) (lf 8634085149367948017748) (lf 6241820701) (lf 6241820701)) (node (lf 892989) (lf 828753601236353050) (lf 892989) (lf 892989)))) (node (node (node (lf 13221798021) (lf 3211559) (lf 13221798021) (lf 13221798021)) (node (lf 10773348923200854310916) (lf 1117002668079775816) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7047159881) (lf 9150611975841031946284) (lf 7047159881) (lf 7047159881)) (node (lf 107598678076773038304034852) (lf 1130496974890811412) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 3288473609) (lf 3342681) (lf 3288473609) (lf 3288473609)) (node (lf 97318390292645) (lf 7895981168451274506268) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728595) (lf 1080969471201902650) (lf 1728595) (lf 1728595)) (node (lf 129207851638955) (lf 138001058758704) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 12416376969) (lf 85765799510027) (lf 12416376969) (lf 12416376969)) (node (lf 1499315) (lf 8634085118581622439964) (lf 1499315) (lf 1499315)) (node (lf 12691900407449987498056) (lf 8412724209487914467392) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 811059) (lf 7969732107153134878732) (lf 811059) (lf 811059))) (node (node (lf 990878240020267148) (lf 1008906378532012043) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1581121) (lf 1026940568519524392) (lf 1581121) (lf 1581121)) (node (lf 6510338135) (lf 8855446079352376918102) (lf 6510338135) (lf 6510338135)) (node (lf 17249018049) (lf 7453367395972985421850) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 221195) (lf 3440941) (lf 221195) (lf 221195)) (node (lf 12282290339) (lf 1117010363385823243) (lf 12282290339) (lf 12282290339)) (node (lf 58829979639883) (lf 7896071254737473241142) (lf 58829979639883) (lf 58829979639883)) (node (lf 1908903) (lf 1130531059885998102) (lf 1908903) (lf 1908903))) (node (node (lf 10134659219) (lf 3391845) (lf 10134659219) (lf 10134659219)) (node (lf 3154468903) (lf 8855256896282189807644) (lf 3154468903) (lf 3154468903)) (node (lf 1744981) (lf 1117009263874179130) (lf 1744981) (lf 1744981)) (node (lf 15906726061) (lf 1130531063375659082) (lf 15906726061) (lf 15906726061))) (node (node (lf 972878684649324680) (lf 9328607272) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 3691307031) (lf 1080958476085461032) (lf 3691307031) (lf 3691307031)) (node (lf 136904298930377) (lf 9150539933640156676168) (lf 136904298930377) (lf 136904298930377)) (node (lf 958549) (lf 972878683977744396) (lf 958549) (lf 958549))) (node (node (lf 10671579287) (lf 119852807700487) (lf 10671579287) (lf 10671579287)) (node (lf 1614019) (lf 8043600165833586163756) (lf 1614019) (lf 1614019)) (node (lf 1008928926708973774) (lf 9150639022727563657306) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3211529) (lf 7969741127546529169444) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 90117) (lf 3178765) (lf 8560081973902582349860) (lf 90117)) (node (lf 35736342749213) (lf 123154631229498) (lf 35736342749213) (lf 35736342749213)) (node (lf 1728707) (lf 9150404810258172526636) (lf 1728707) (lf 1728707)) (node (lf 1004422578034032798) (lf 8855491120846208843872) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 1400971) (lf 3244337) (lf 1400971) (lf 1400971)) (node (lf 57727112241189) (lf 1026940568519524359) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893198019) (lf 8855301946572114755638) (lf 13893198019) (lf 13893198019)) (node (lf 1958055) (lf 765696606900404250) (lf 1958055) (lf 1958055))) (node (node (lf 12013723795) (lf 3309929) (lf 12013723795) (lf 12013723795)) (node (lf 909359) (lf 963856087936090140) (lf 909359) (lf 909359)) (node (lf 102762974726248130400632900) (lf 1080981565829988410) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 15906676909) (lf 1130534363252768862) (lf 15906676909) (lf 15906676909))) (node (node (lf 50029859676187) (lf 117653515862027) (lf 50029859676187) (lf 50029859676187)) (node (lf 135802102669479) (lf 954863182198259752) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794139) (lf 8855401035659521736776) (lf 1794139) (lf 1794139)) (node (lf 974935) (lf 8781623033578455236620) (lf 974935) (lf 974935)))) (node (node (node (lf 1597573) (lf 3326229) (lf 999900283755282474) (lf 1597573)) (node (lf 15100813469) (lf 954868679756480519) (lf 15100813469) (lf 15100813469)) (node (lf 15369543875) (lf 8412580083304722071596) (lf 15369543875) (lf 15369543875)) (node (lf 141302345441441) (lf 1130485978969063432) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 6346382602072256233604) (lf 3178821) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 90067113590792198824411146) (lf 1080989262411497479) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120959836651660) (lf 8043744286519220420662) (lf 120959836651660) (lf 120959836651660)) (node (lf 16175145189) (lf 1130525562998865952) (lf 16175145189) (lf 16175145189))) (node (node (lf 1220741) (lf 3506547) (lf 1220741) (lf 1220741)) (node (lf 62126769446957) (lf 7822320292945868685340) (lf 62126769446957) (lf 62126769446957)) (node (lf 12618104422856315822162) (lf 1117024657037197370) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 16040943823) (lf 7969876220142187741192) (lf 16040943823) (lf 16040943823))) (node (node (lf 981870491076804746) (lf 94567328596012) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 16711688377) (lf 900825483422728232) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956933029675210) (lf 8265105231896812109908) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141303956185305) (lf 6272586621870053474326) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 4630683653) (lf 3490077) (lf 1071967774337515594) (lf 4630683653)) (node (lf 15235063971) (lf 1080969473014235200) (lf 15235063971) (lf 15235063971)) (node (lf 1761481) (lf 8634040091381441675308) (lf 1761481) (lf 1761481)) (node (lf 1859779) (lf 1130491476795719692) (lf 1859779) (lf 1859779))) (node (node (lf 1695883) (lf 3375445) (lf 1695883) (lf 1695883)) (node (lf 24741897609229) (lf 963856087935942684) (lf 24741897609229) (lf 24741897609229)) (node (lf 1958095) (lf 9150611981338590085174) (lf 1958095) (lf 1958095)) (node (lf 61030076801067) (lf 1130522264866586662) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 14429708439) (lf 3506557) (lf 14429708439) (lf 14429708439)) (node (lf 864788446912544912) (lf 8265105201110486532124) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48934106603593) (lf 8043744292016778559552) (lf 48934106603593) (lf 48934106603593)) (node (lf 1153054011731837160) (lf 8781316788803793485836) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 88521223397525) (lf 100059450884103) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362559535) (lf 981901273039798312) (lf 4362559535) (lf 4362559535)) (node (lf 15101305045) (lf 9150611997831264501844) (lf 15101305045) (lf 15101305045)) (node (lf 2056413) (lf 8191120065332397817882) (lf 2056413) (lf 2056413)))) (node (node (node (lf 9740061023700435124228) (lf 3408169) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 15369347237) (lf 1026937269984591879) (lf 15369347237) (lf 15369347237)) (node (lf 15638012101) (lf 900819985864540214) (lf 15638012101) (lf 15638012101)) (node (lf 1062977070778040484) (lf 1130534358286712852) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 9731940489) (lf 3490139) (lf 9731940489) (lf 9731940489)) (node (lf 130303739076749) (lf 8855211860285916020764) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839151123) (lf 1008916274136809530) (lf 5839151123) (lf 5839151123)) (node (lf 9224444022773874507946) (lf 1130534360165761072) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 14563942549) (lf 954848892238331932) (lf 14563942549) (lf 14563942549)) (node (lf 12416606373) (lf 9150611967044938924060) (lf 12416606373) (lf 12416606373)) (node (lf 123709622509769) (lf 8855464081656258527296) (lf 123709622509769) (lf 123709622509769)) (node (lf 2023635) (lf 7453250294686092181516) (lf 2023635) (lf 2023635))) (node (node (lf 270367) (lf 1080963973643681803) (lf 270367) (lf 270367)) (node (lf 141300197695649) (lf 1117015860944044072) (lf 141300197695649) (lf 141300197695649)) (node (lf 6376087631) (lf 8855491115348650704982) (lf 6376087631) (lf 6376087631)) (node (lf 3162371) (lf 828753601639006240) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 155655) (lf 3293453) (lf 7969786164642314584102) (lf 155655)) (node (lf 10625612834976808796176) (lf 128649974464519) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1613893) (lf 963864884029112364) (lf 1613893) (lf 1613893)) (node (lf 6510338137) (lf 9150639028225121796196) (lf 6510338137) (lf 6510338137))) (node (node (lf 24740957921293) (lf 3391803) (lf 24740957921293) (lf 24740957921293)) (node (lf 26940786647049) (lf 1080983764853276683) (lf 26940786647049) (lf 26940786647049)) (node (lf 15772246211) (lf 8043681236124437119030) (lf 15772246211) (lf 15772246211)) (node (lf 66528037642341) (lf 1130511268944838682) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1220629) (lf 3457387) (lf 1220629) (lf 1220629)) (node (lf 11745452199) (lf 1053928081825677340) (lf 11745452199) (lf 11745452199)) (node (lf 102762974726248130400518164) (lf 1053962166686400570) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129856929871) (lf 7453178234893030866952) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 50031738740763) (lf 128649974317067) (lf 50031738740763) (lf 50031738740763)) (node (lf 1107986675685277862) (lf 1026920777309929512) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 52232909840411) (lf 8634058121173113978952) (lf 52232909840411) (lf 52232909840411)) (node (lf 16712130775) (lf 7453178241490100633620) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1335443) (lf 3277079) (lf 8560199070791429079082) (lf 1335443)) (node (lf 15100813457) (lf 963875882702389312) (lf 15100813457) (lf 15100813457)) (node (lf 13490495621) (lf 8412616112101741101100) (lf 13490495621) (lf 13490495621)) (node (lf 1153045214564941984) (lf 1130494775062216712) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 385035) (lf 3342661) (lf 385035) (lf 385035)) (node (lf 129204361732267) (lf 1117018061242564708) (lf 129204361732267) (lf 129204361732267)) (node (lf 129757137633420) (lf 9150548930943806783542) (lf 129757137633420) (lf 129757137633420)) (node (lf 16175145161) (lf 1130496975964553252) (lf 16175145161) (lf 16175145161))) (node (node (lf 14295474325) (lf 3424633) (lf 14295474325) (lf 14295474325)) (node (lf 62125695639569) (lf 8412616103305648078876) (lf 62125695639569) (lf 62125695639569)) (node (lf 14564384979) (lf 8265042170506912530496) (lf 14564384979) (lf 14564384979)) (node (lf 7584211053) (lf 5682263784414951669772) (lf 7584211053) (lf 7584211053))) (node (node (lf 18143888236557) (lf 954857684640038923) (lf 18143888236557) (lf 18143888236557)) (node (lf 4094124059) (lf 1008911876090232872) (lf 4094124059) (lf 4094124059)) (node (lf 9224371956382669815962) (lf 9150548947436481200212) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153058410315055288) (lf 8191327228716233981974) (lf 1153058410315055288) (lf 1153058410315055288)))) (node (node (node (lf 11074084997) (lf 3244321) (lf 1044957171689521246) (lf 11074084997)) (node (lf 12013887651) (lf 963880277192015879) (lf 12013887651) (lf 12013887651)) (node (lf 117661570236610) (lf 8855419034664868462636) (lf 117661570236610) (lf 117661570236610)) (node (lf 1876069) (lf 1130514566540247052) (lf 1876069) (lf 1876069))) (node (node (lf 927837191354318986) (lf 3490133) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 26941055082509) (lf 1080949679992406044) (lf 26941055082509) (lf 26941055082509)) (node (lf 7584096329) (lf 900825483422728250) (lf 7584096329) (lf 7584096329)) (node (lf 13355938164705535475754) (lf 1130500274902138922) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 10805764245) (lf 3408255) (lf 10805764245) (lf 10805764245)) (node (lf 1080969475564880016) (lf 9150548916650155622428) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 66526426882121) (lf 8855401031261475225664) (lf 66526426882121) (lf 66526426882121)) (node (lf 1153054011731804336) (lf 7453178237092054122508) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 121506572230797) (lf 864791193341919286) (lf 121506572230797) (lf 121506572230797)) (node (lf 532527) (lf 1117009263874179112) (lf 532527) (lf 532527)) (node (lf 14832803997) (lf 8265123247394833252438) (lf 14832803997) (lf 14832803997)) (node (lf 140754267504860) (lf 7969786158045244817434) (lf 140754267504860) (lf 140754267504860)))) (node (node (node (lf 9740205152083120300038) (lf 3195179) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1368103) (lf 1117009263874179083) (lf 1368103) (lf 1368103)) (node (lf 15638012041) (lf 1008906378532044854) (lf 15638012041) (lf 15638012041)) (node (lf 16040927459) (lf 1130494776001740822) (lf 16040927459) (lf 16040927459))) (node (node (lf 11879456905) (lf 3277151) (lf 11879456905) (lf 11879456905)) (node (lf 1062944631225090188) (lf 7379517370382741323804) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14295916691) (lf 1117002666804314170) (lf 14295916691) (lf 14295916691)) (node (lf 7315742765) (lf 138004280049768) (lf 7315742765) (lf 7315742765))) (node (node (lf 12416458889) (lf 1080949679992307723) (lf 12416458889) (lf 12416458889)) (node (lf 12349489316) (lf 819749693805658152) (lf 12349489316) (lf 12349489316)) (node (lf 16711885015) (lf 9150666030031676768320) (lf 16711885015) (lf 16711885015)) (node (lf 2056371) (lf 8781415867995595816972) (lf 2056371) (lf 2056371))) (node (node (lf 6375596059) (lf 105557411708935) (lf 6375596059) (lf 6375596059)) (node (lf 140750441873568) (lf 1080992560946429992) (lf 140750441873568) (lf 140750441873568)) (node (lf 123710025195735) (lf 8634085152666482901082) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260675) (lf 972878685319921696) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 286731) (lf 3244303) (lf 999900283486847014) (lf 286731)) (node (lf 10805829789) (lf 131948912001035) (lf 10805829789) (lf 10805829789)) (node (lf 55531042021381) (lf 1053936877918699564) (lf 55531042021381) (lf 55531042021381)) (node (lf 6510288929) (lf 137999447662624) (lf 6510288929) (lf 6510288929))) (node (node (lf 9887652990688889487364) (lf 3309887) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 10920940892388331929636) (lf 1026943867054456839) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 8634058124478159274122) (lf 8855337975369133785142) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66527500738601) (lf 1130531060154433562) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10182981046450943836164) (lf 3309935) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1450033) (lf 7822284264148849655836) (lf 1450033) (lf 1450033)) (node (lf 121510330671253) (lf 1053965465221333050) (lf 121510330671253) (lf 121510330671253)) (node (lf 7449960527) (lf 7969741112153366380552) (lf 7449960527) (lf 7449960527))) (node (node (lf 85232590957989897477251082) (lf 131950724382760) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1107986125593821334) (lf 109955995090984) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12765570287955624935450) (lf 9150593976835685220424) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 16577650871) (lf 7969714097152671875092) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1089541) (lf 3195163) (lf 1071957878195994672) (lf 1089541)) (node (lf 2617548835) (lf 1008911876090232843) (lf 2617548835) (lf 2617548835)) (node (lf 15369674949) (lf 8043735273822407524396) (lf 15369674949) (lf 15369674949)) (node (lf 7181475939) (lf 1130514566271811592) (lf 7181475939) (lf 7181475939))) (node (node (lf 647215) (lf 3293515) (lf 647215) (lf 647215)) (node (lf 1053937981860438154) (lf 1117021359777448042) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 909391) (lf 8855419040162426601526) (lf 909391) (lf 909391)) (node (lf 136904835899593) (lf 1130525563267301412) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10256632915856606773254) (lf 3539321) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 91882494649641645491159056) (lf 7896161312436369653788) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 16577667287) (lf 9150485886046581620800) (lf 16577667287) (lf 16577667287)) (node (lf 7584194665) (lf 6272559594774731063308) (lf 7584194665) (lf 7584194665))) (node (node (lf 18143888187405) (lf 1026915279751708679) (lf 18143888187405) (lf 18143888187405)) (node (lf 11584825526706189451290) (lf 1116998268757737512) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6241869853) (lf 8855419056655101018196) (lf 6241869853) (lf 6241869853)) (node (lf 2056411) (lf 7969714100451206758426) (lf 2056411) (lf 2056411)))) (node (node (node (lf 13221601413) (lf 3195173) (lf 8560289168072744091736) (lf 13221601413)) (node (lf 55528088969251) (lf 1008916277022687304) (lf 55528088969251) (lf 55528088969251)) (node (lf 4899512329) (lf 9150593961442522431532) (lf 4899512329) (lf 4899512329)) (node (lf 107598678076773038304280612) (lf 1130488178797658132) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 3288473613) (lf 3211609) (lf 3288473613) (lf 3288473613)) (node (lf 90673421238059478307651596) (lf 7084324429206577840156) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1513271053890732048) (lf 1008911876090232890) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 130307900137643) (lf 1130531061228175402) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 10805764233) (lf 100064886702087) (lf 10805764233) (lf 10805764233)) (node (lf 3691405331) (lf 8855419025868775440412) (lf 3691405331) (lf 3691405331)) (node (lf 66526963769417) (lf 8634058116775067467840) (lf 66526963769417) (lf 66526963769417)) (node (lf 974947) (lf 828750301761896460) (lf 974947) (lf 974947))) (node (node (lf 720662262378037388) (lf 963870385144250422) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 450607) (lf 1080981565829988392) (lf 450607) (lf 450607)) (node (lf 6510338139) (lf 9150566962934502342742) (lf 6510338139) (lf 6510338139)) (node (lf 210014640652382) (lf 999900282681540634) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 109960827576452) (lf 3326251) (lf 109960827576452) (lf 109960827576452)) (node (lf 10846928731713944436742) (lf 1026938372113596502) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 128107668906121) (lf 1116992771199549494) (lf 128107668906121) (lf 128107668906121)) (node (lf 1958121) (lf 1130514567211335702) (lf 1958121) (lf 1958121))) (node (node (lf 1543675923) (lf 3490145) (lf 1543675923) (lf 1543675923)) (node (lf 3288719399) (lf 8264961085922410414108) (lf 3288719399) (lf 3288719399)) (node (lf 14698569923) (lf 1026937269984591930) (lf 14698569923) (lf 14698569923)) (node (lf 16175177963) (lf 1130534361507938372) (lf 16175177963) (lf 16175177963))) (node (node (lf 828750302433935496) (lf 100059182333963) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12349374612) (lf 981879282806915112) (lf 12349374612) (lf 12349374612)) (node (lf 136903762026697) (lf 8412670170690432434248) (lf 136903762026697) (lf 136903762026697)) (node (lf 1126035161941164210) (lf 8560081960708442816524) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10805829787) (lf 116553870163979) (lf 10805829787) (lf 10805829787)) (node (lf 5033730115) (lf 7379517379178834346028) (lf 5033730115) (lf 5033730115)) (node (lf 123710025162911) (lf 8855464095949909688410) (lf 123710025162911) (lf 123710025162911)) (node (lf 3482023) (lf 8781623044573571514400) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178773) (lf 828759099868315690) (lf 77978150488493595035746308)) (node (lf 15100813471) (lf 136348770959418) (lf 15100813471) (lf 15100813471)) (node (lf 13490495683) (lf 7822284272944942678060) (lf 13490495683) (lf 13490495683)) (node (lf 141302345490649) (lf 138003608412254) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 95118293049477) (lf 3473729) (lf 95118293049477) (lf 95118293049477)) (node (lf 1400875) (lf 1117015860944044043) (lf 1400875) (lf 1400875)) (node (lf 15906463885) (lf 8265096208204882935862) (lf 15906463885) (lf 15906463885)) (node (lf 62129453998121) (lf 1130496975696117792) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10537312403) (lf 3457393) (lf 10537312403) (lf 10537312403)) (node (lf 62126769446959) (lf 8412580074508629049372) (lf 62126769446959) (lf 62126769446959)) (node (lf 990909030104334484) (lf 1080989262411497530) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 132507192090831) (lf 882806691161735176) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 120407194820755) (lf 819749693805658123) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953526455) (lf 125351036928040) (lf 12953526455) (lf 12953526455)) (node (lf 122610245066955) (lf 8855491107652069310536) (lf 122610245066955) (lf 122610245066955)) (node (lf 1693419988264583256) (lf 972878684514615316) (lf 1693419988264583256) (lf 1693419988264583256)))) (node (node (node (lf 4630585349) (lf 3375389) (lf 972885284000301124) (lf 4630585349)) (node (lf 6644129827) (lf 1053947873035026439) (lf 6644129827) (lf 6644129827)) (node (lf 8412670170696942895236) (lf 8855392013067104190508) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15772459235) (lf 1130534357481406472) (lf 15772459235) (lf 15772459235))) (node (node (lf 1433745) (lf 3244369) (lf 1433745) (lf 1433745)) (node (lf 26941055131685) (lf 819740897712603164) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695947) (lf 8855446061760190873654) (lf 1695947) (lf 1695947)) (node (lf 61030211084363) (lf 1130500274633703462) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 84023517546408279781031942) (lf 3391869) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106114751766673) (lf 8634031075386093895708) (lf 106114751766673) (lf 106114751766673)) (node (lf 14967038103) (lf 8412670166292385923136) (lf 14967038103) (lf 14967038103)) (node (lf 132507192074417) (lf 7453151215494289850380) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 85837127663781805736280084) (lf 1080958476085461003) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4362575917) (lf 1026930672914726952) (lf 4362575917) (lf 4362575917)) (node (lf 15101305051) (lf 8855446078252865290324) (lf 15101305051) (lf 15101305051)) (node (lf 761917) (lf 6494019610548032061466) (lf 761917) (lf 761917)))) (node (node (node (lf 73735) (lf 3227943) (lf 73735) (lf 73735)) (node (lf 11611185315) (lf 963886874261880839) (lf 11611185315) (lf 11611185315)) (node (lf 5973286921) (lf 8855491092258906521644) (lf 5973286921) (lf 5973286921)) (node (lf 128108474425509) (lf 1130500273425743892) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 139273) (lf 3359067) (lf 139273) (lf 139273)) (node (lf 97318390292621) (lf 8043555121041219354652) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839167571) (lf 1116998268757737530) (lf 5839167571) (lf 5839167571)) (node (lf 9224444023324234498250) (lf 1130514568956166192) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 14563860617) (lf 85771235573788) (lf 14563860617) (lf 14563860617)) (node (lf 1466531) (lf 8855446047466539712540) (lf 1466531) (lf 1466531)) (node (lf 12691900407449987481672) (lf 8634085138372831739968) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 679987) (lf 8560027917512914272268) (lf 679987) (lf 679987))) (node (node (lf 990879889489035404) (lf 1008906381418037302) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4362477601) (lf 1080983764853276712) (lf 4362477601) (lf 4362477601)) (node (lf 53332690001951) (lf 9150593984532266614870) (lf 53332690001951) (lf 53332690001951)) (node (lf 17248952545) (lf 7969903251635556663322) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 352267) (lf 3457325) (lf 352267) (lf 352267)) (node (lf 12282355879) (lf 1117010364661170262) (lf 12282355879) (lf 12282355879)) (node (lf 58829979607107) (lf 8043645207327418089526) (lf 58829979607107) (lf 58829979607107)) (node (lf 1958115) (lf 1130534358420930582) (lf 1958115) (lf 1958115))) (node (node (lf 10403094675) (lf 3424613) (lf 10403094675) (lf 10403094675)) (node (lf 385067) (lf 9150404801462079504412) (lf 385067) (lf 385067)) (node (lf 51132995625029) (lf 981902372551442490) (lf 51132995625029) (lf 51132995625029)) (node (lf 16175177957) (lf 1130534361910591562) (lf 16175177957) (lf 16175177957))) (node (node (lf 972878685320429704) (lf 105557411561479) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 7986405399) (lf 1116987273641295912) (lf 7986405399) (lf 7986405399)) (node (lf 15101272265) (lf 8043744296414825070664) (lf 15101272265) (lf 15101272265)) (node (lf 2023543) (lf 1044936278015803404) (lf 2023543) (lf 2023543))) (node (node (lf 14966579355) (lf 119852807700491) (lf 14966579355) (lf 14966579355)) (node (lf 13624713411) (lf 8264961094718503436332) (lf 13624713411) (lf 13624713411)) (node (lf 8265145767599913156766) (lf 9150666044325327929434) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3227913) (lf 7969759141945038684196) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 155653) (lf 3195149) (lf 1044936279626416164) (lf 155653)) (node (lf 53328528793629) (lf 125351036928007) (lf 53328528793629) (lf 53328528793629)) (node (lf 1859779) (lf 864785690750566444) (lf 1859779) (lf 1859779)) (node (lf 1843297) (lf 9150639026026098540640) (lf 1843297) (lf 1843297))) (node (node (lf 1663115) (lf 3260721) (lf 1663115) (lf 1663115)) (node (lf 26940786663433) (lf 1026940568519524363) (lf 26940786663433) (lf 26940786663433)) (node (lf 14698537163) (lf 9150449851752004452406) (lf 14698537163) (lf 14698537163)) (node (lf 2023591) (lf 1130496975293464602) (lf 2023591) (lf 2023591))) (node (node (lf 14161207443) (lf 3359083) (lf 14161207443) (lf 14161207443)) (node (lf 11879702699) (lf 981870486714007580) (lf 11879702699) (lf 11879702699)) (node (lf 102762974726248130400632852) (lf 1117010363385823290) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1941677) (lf 1130534363923857512) (lf 1941677) (lf 1941677))) (node (node (lf 32437539397651) (lf 119856096297000) (lf 32437539397651) (lf 32437539397651)) (node (lf 135802102669463) (lf 963870381587218472) (lf 135802102669463) (lf 135802102669463)) (node (lf 52233044189259) (lf 9150548940839411433544) (lf 52233044189259) (lf 52233044189259)) (node (lf 974903) (lf 8781650055176219508748) (lf 974903) (lf 974903)))) (node (node (node (lf 1204363) (lf 3162391) (lf 1044936280029069354) (lf 1204363)) (node (lf 123705863938193) (lf 954868679756480523) (lf 123705863938193) (lf 123705863938193)) (node (lf 125908377182403) (lf 8633941012189639344172) (lf 125908377182403) (lf 125908377182403)) (node (lf 1153045214564942040) (lf 1130488177992351752) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 139275) (lf 3195205) (lf 139275) (lf 139275)) (node (lf 90068884478223274941366282) (lf 1080989262411497483) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129755929673868) (lf 8265105215404137693238) (lf 129755929673868) (lf 129755929673868)) (node (lf 16712016101) (lf 1130531060557086752) (lf 16712016101) (lf 16712016101))) (node (node (lf 14295408773) (lf 3252619) (lf 14295408773) (lf 14295408773)) (node (lf 62125695672337) (lf 7896107269240841109532) (lf 62125695672337) (lf 62125695672337)) (node (lf 103367511432038939215151126) (lf 7822320312737077985344) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16040943791) (lf 8560172030501967134728) (lf 16040943791) (lf 16040943791))) (node (node (lf 981871590588432522) (lf 864785690750451723) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 2039993) (lf 954868679756480552) (lf 2039993) (lf 2039993)) (node (lf 9224371956933029675162) (lf 8412679184486756958292) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303956185273) (lf 828752501456273430) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 4630814725) (lf 3522845) (lf 999917876880851032) (lf 4630814725)) (node (lf 11476983971) (lf 1116998268757737479) (lf 11476983971) (lf 11476983971)) (node (lf 1695939) (lf 8265123224305089069100) (lf 1695939) (lf 1695939)) (node (lf 1859747) (lf 1130494775330652172) (lf 1859747) (lf 1859747))) (node (node (lf 1433759) (lf 3391829) (lf 1433759) (lf 1433759)) (node (lf 33538124898317) (lf 981870486713860124) (lf 33538124898317) (lf 33538124898317)) (node (lf 16040845519) (lf 8855491097756464660534) (lf 16040845519) (lf 16040845519)) (node (lf 61030076604459) (lf 1130525563401519142) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14429905047) (lf 3539325) (lf 14429905047) (lf 14429905047)) (node (lf 1080969475564880044) (lf 8412679153700431380508) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 66526426882133) (lf 8265105220901695832128) (lf 66526426882133) (lf 66526426882133)) (node (lf 9445818464107210014896) (lf 5903651734897633214476) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 88521223397517) (lf 100059450884107) (lf 88521223397517) (lf 88521223397517)) (node (lf 532539) (lf 1008922871206674472) (lf 532539) (lf 532539)) (node (lf 1843421) (lf 8855491114249139077204) (lf 1843421) (lf 1843421)) (node (lf 2105581) (lf 8560054946807259938842) (lf 2105581) (lf 2105581)))) (node (node (node (lf 9740205138888510980100) (lf 3424553) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 125905692565637) (lf 1026937269984591883) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490495625) (lf 954863182198292534) (lf 13490495625) (lf 13490495625)) (node (lf 1044961022799544484) (lf 1130488178931875862) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 10805715085) (lf 3539291) (lf 10805715085) (lf 10805715085)) (node (lf 792728653582860428) (lf 9150359765465805717532) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430150867) (lf 1026930672914726970) (lf 14430150867) (lf 14430150867)) (node (lf 1941613) (lf 138002266783818) (lf 1941613) (lf 1941613))) (node (node (lf 12416360585) (lf 981870490002604060) (lf 12416360585) (lf 12416360585)) (node (lf 12416606357) (lf 8855491083462813499420) (lf 12416606357) (lf 12416606357)) (node (lf 136904298930391) (lf 9150611986836148224064) (lf 136904298930391) (lf 136904298930391)) (node (lf 2023603) (lf 7969759128750899150860) (lf 2023603) (lf 2023603))) (node (node (lf 6375612447) (lf 1080963975456096310) (lf 6375612447) (lf 6375612447)) (node (lf 141300197630113) (lf 1053967664244621352) (lf 141300197630113) (lf 141300197630113)) (node (lf 6376054863) (lf 9150639020528540401750) (lf 6376054863) (lf 6376054863)) (node (lf 3187075) (lf 8781415878990712094752) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 286727) (lf 3326221) (lf 882806693175001126) (lf 286727)) (node (lf 10625756950164884652048) (lf 128649974464523) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 55530236715075) (lf 981879282807029804) (lf 55530236715075) (lf 55530236715075)) (node (lf 53332690018337) (lf 9150666049822886068324) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 24740957888517) (lf 3522875) (lf 24740957888517) (lf 24740957888517)) (node (lf 57727649128485) (lf 1080983766665396314) (lf 57727649128485) (lf 57727649128485)) (node (lf 15772377291) (lf 8265042165009354391606) (lf 15772377291) (lf 15772377291)) (node (lf 62129454227529) (lf 1130514567479771162) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 46731190509587) (lf 3506539) (lf 46731190509587) (lf 46731190509587)) (node (lf 16040452267) (lf 1080949679992553500) (lf 16040452267) (lf 16040452267)) (node (lf 119311307530437) (lf 1080983764853276730) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129856929839) (lf 828752500516749320) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 50031738707987) (lf 128652189450280) (lf 50031738707987) (lf 50031738707987)) (node (lf 1107986675685277846) (lf 1080963973643681832) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 50033349713947) (lf 9150566955237920948296) (lf 50033349713947) (lf 50033349713947)) (node (lf 16712130743) (lf 7969687075554907602964) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1597587) (lf 3293463) (lf 909828291610361904) (lf 1597587)) (node (lf 15101075617) (lf 981890277923356683) (lf 15101075617) (lf 15101075617)) (node (lf 125908377215173) (lf 8855337969871575646252) (lf 125908377215173) (lf 125908377215173)) (node (lf 1153045214564909216) (lf 1130496974085505032) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 647179) (lf 3162443) (lf 647179) (lf 647179)) (node (lf 129204227498147) (lf 1080992560946429963) (lf 129204227498147) (lf 129204227498147)) (node (lf 1695823) (lf 8265123229802647207990) (lf 1695823) (lf 1695823)) (node (lf 16712016073) (lf 1130500274499485732) (lf 16712016073) (lf 16712016073))) (node (node (lf 14295408773) (lf 3449251) (lf 14295408773) (lf 14295408773)) (node (lf 91880723694654925561987088) (lf 8633977032190565351452) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119311441748119) (lf 8412616123096857378880) (lf 119311441748119) (lf 119311441748119)) (node (lf 7584211049) (lf 5903624713299868942348) (lf 7584211049) (lf 7584211049))) (node (node (lf 33537319477275) (lf 963864884028997643) (lf 33537319477275) (lf 33537319477275)) (node (lf 3959840811) (lf 1026926274868150312) (lf 3959840811) (lf 3959840811)) (node (lf 1810525) (lf 8265123246295321624660) (lf 1810525) (lf 1810525)) (node (lf 1121531562716496056) (lf 8781623039076013375510) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 13221568645) (lf 3277089) (lf 1071978769453793374) (lf 13221568645)) (node (lf 15235113123) (lf 981894679258415176) (lf 15235113123) (lf 15235113123)) (node (lf 1646665) (lf 9150566939844758159404) (lf 1646665) (lf 1646665)) (node (lf 59930430971973) (lf 1130525561656688652) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 1187857) (lf 3359063) (lf 1187857) (lf 1187857)) (node (lf 90671650296583557193433100) (lf 1116978477548240924) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7584096273) (lf 954868679756480570) (lf 7584096273) (lf 7584096273)) (node (lf 13355938164705535279146) (lf 138001058709546) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 10134659209) (lf 3441023) (lf 10134659209) (lf 10134659209)) (node (lf 1080969475564863632) (lf 8265123215508996046876) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 53332287332425) (lf 9150548936441364922432) (lf 53332287332425) (lf 53332287332425)) (node (lf 1153054011597586608) (lf 7969687071156861091852) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 88521223348365) (lf 900819990360948790) (lf 88521223348365) (lf 88521223348365)) (node (lf 532511) (lf 981902372551442472) (lf 532511) (lf 532511)) (node (lf 1810589) (lf 8412697199984778100822) (lf 1810589) (lf 1810589)) (node (lf 974959) (lf 8191147086930162090010) (lf 974959) (lf 974959)))) (node (node (node (lf 9731907717) (lf 3244331) (lf 9731907717) (lf 9731907717)) (node (lf 30239724216359) (lf 1117009265149542484) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107668906181) (lf 1026920777309962294) (lf 128107668906181) (lf 128107668906181)) (node (lf 1908963) (lf 1130496975025029142) (lf 1908963) (lf 1908963))) (node (node (lf 11879587985) (lf 3318163) (lf 11879587985) (lf 11879587985)) (node (lf 1062946280693858444) (lf 7822239228152575868956) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698602707) (lf 963886874261880890) (lf 14698602707) (lf 14698602707)) (node (lf 7584194661) (lf 138004682702958) (lf 7584194661) (lf 7584194661))) (node (node (lf 14563942537) (lf 1116978477548142603) (lf 14563942537) (lf 14563942537)) (node (lf 12349489300) (lf 94561892663336) (lf 12349489300) (lf 12349489300)) (node (lf 123709622493385) (lf 7896161336625625464904) (lf 123709622493385) (lf 123709622493385)) (node (lf 1859795) (lf 828759097855049740) (lf 1859795) (lf 1859795))) (node (node (lf 253975) (lf 105557411708939) (lf 253975) (lf 253975)) (node (lf 140750441808032) (lf 1117024657037197352) (lf 140750441808032) (lf 140750441808032)) (node (lf 123710025195727) (lf 8855446081551400173658) (lf 123710025195727) (lf 123710025195727)) (node (lf 3285391) (lf 1044936279357980704) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 286739) (lf 3260687) (lf 1044936279760633894) (lf 286739)) (node (lf 106113677910173) (lf 131950724382778) (lf 106113677910173) (lf 106113677910173)) (node (lf 11953868501719538221060) (lf 1080958476085575724) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 12986944728738600517664) (lf 138000118751274) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 95118293082253) (lf 3350935) (lf 95118293082253) (lf 95118293082253)) (node (lf 10920940888539839889416) (lf 1026943867054456843) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 15906463941) (lf 9150485880549023481910) (lf 15906463941) (lf 15906463941)) (node (lf 57731139051561) (lf 1130534358689366042) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1243039678052057092) (lf 3342703) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 26941189365801) (lf 7896071240443822080028) (lf 26941189365801) (lf 26941189365801)) (node (lf 990910679573217476) (lf 1080987063388209210) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 7449960495) (lf 828755799051681800) (lf 7449960495) (lf 7449960495))) (node (node (lf 85232590957989897410068490) (lf 136347495235595) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526455) (lf 116553870164008) (lf 12953526455) (lf 12953526455)) (node (lf 12765561280206010400794) (lf 8634103157169387765832) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 2039929) (lf 828753600833699860) (lf 2039929) (lf 2039929)))) (node (node (node (lf 872488965) (lf 3244315) (lf 8191327243009885143088) (lf 872488965)) (node (lf 2885984291) (lf 1026926274868150279) (lf 2885984291) (lf 2885984291)) (node (lf 14295801989) (lf 8265096202707324796972) (lf 14295801989) (lf 14295801989)) (node (lf 6778806339) (lf 1130522262853320712) (lf 6778806339) (lf 6778806339))) (node (node (lf 81605370723245044590002182) (lf 3342667) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1053936882281627786) (lf 1117024657037197323) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 6375989323) (lf 9150566945342316298294) (lf 6375989323) (lf 6375989323)) (node (lf 136905372803273) (lf 1130531060825522212) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10256777031044682629126) (lf 3187075) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106114751783085) (lf 8043735265026314502172) (lf 106114751783085) (lf 106114751783085)) (node (lf 14564384919) (lf 7896161332227578953792) (lf 14564384919) (lf 14564384919)) (node (lf 7584161841) (lf 6493920523659648335884) (lf 7584161841) (lf 7584161841))) (node (node (lf 33537319477269) (lf 1026915279751708683) (lf 33537319477269) (lf 33537319477269)) (node (lf 4362575931) (lf 954873077803057192) (lf 4362575931) (lf 4362575931)) (node (lf 6510321749) (lf 9150566961834990714964) (lf 6510321749) (lf 6510321749)) (node (lf 958525) (lf 8781370839695903424538) (lf 958525) (lf 958525)))) (node (node (node (lf 11074183301) (lf 3227941) (lf 8781695132953935151192) (lf 11074183301)) (node (lf 55528357437477) (lf 1053952273296474184) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933166948361) (lf 8634103141776224976940) (lf 48933166948361) (lf 48933166948361)) (node (lf 107598678058756990325784612) (lf 1130491477332590612) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 139277) (lf 3227993) (lf 139277) (lf 139277)) (node (lf 90673421238057828838834188) (lf 7379472334386467536924) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12396716473472877395984) (lf 1026926274868150330) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 131407411962059) (lf 1130534359763107882) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 12416458903) (lf 85771235426332) (lf 12416458903) (lf 12416458903)) (node (lf 3959840803) (lf 9150566931048665137180) (lf 3959840803) (lf 3959840803)) (node (lf 12691792317210438565960) (lf 8855419045659984740416) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 974931) (lf 7969714092754625363980) (lf 974931) (lf 974931))) (node (node (lf 990879889489084564) (lf 981884780365135883) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 450591) (lf 1117010363385823272) (lf 450591) (lf 450591)) (node (lf 53332690034719) (lf 8412724221582542372950) (lf 53332690034719) (lf 53332690034719)) (node (lf 17249018097) (lf 1044936278955327514) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1138699) (lf 3375405) (lf 1138699) (lf 1138699)) (node (lf 10846928735012546469894) (lf 1053959969877868630) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1044953874296242312) (lf 7379562420672666271798) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16040927399) (lf 1130522263792844822) (lf 16040927399) (lf 16040927399))) (node (node (lf 1812111379) (lf 3514795) (lf 1812111379) (lf 1812111379)) (node (lf 401455) (lf 8412535038512355262492) (lf 401455) (lf 401455)) (node (lf 14698569875) (lf 1053958868151468090) (lf 14698569875) (lf 14698569875)) (node (lf 15906726117) (lf 1130522267282505802) (lf 15906726117) (lf 15906726117))) (node (node (lf 972865490509791368) (lf 100064886702120) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1499191) (lf 1008900880973791272) (lf 1499191) (lf 1499191)) (node (lf 14564368585) (lf 8634031099575349706824) (lf 14564368585) (lf 14564368585)) (node (lf 991349) (lf 8781442889593360089100) (lf 991349) (lf 991349))) (node (node (lf 10805829783) (lf 116557561364538) (lf 10805829783) (lf 10805829783)) (node (lf 5570601027) (lf 7822239236948668891180) (lf 5570601027) (lf 5570601027)) (node (lf 122610245099727) (lf 9150612001129799385178) (lf 122610245099727) (lf 122610245099727)) (node (lf 3514795) (lf 8781695102167609573408) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3195157) (lf 7969786166841337839658) (lf 1138821)) (node (lf 123708011454623) (lf 900825483422728199) (lf 123708011454623) (lf 123708011454623)) (node (lf 117111478853827) (lf 7896071249239915102252) (lf 117111478853827) (lf 117111478853827)) (node (lf 123710025179297) (lf 138004682154094) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 10537246853) (lf 3506497) (lf 10537246853) (lf 10537246853)) (node (lf 58827026571307) (lf 1117015862219309152) (lf 58827026571307) (lf 58827026571307)) (node (lf 14832672909) (lf 8412670160794827784246) (lf 14832672909) (lf 14832672909)) (node (lf 66527500509225) (lf 1130500274231050272) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 14295408787) (lf 3482023) (lf 14295408787) (lf 14295408787)) (node (lf 35737416605737) (lf 8633941003393546321948) (lf 35737416605737) (lf 35737416605737)) (node (lf 990910679573102740) (lf 1117018059967332410) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 132507192090799) (lf 909828288926007304) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 711654513434574986) (lf 819749699509993516) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 136902151184567) (lf 128649974464552) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245066907) (lf 9150639012831959007304) (lf 122610245066907) (lf 122610245066907)) (node (lf 1693419988130267224) (lf 999900282278887444) (lf 1693419988130267224) (lf 1693419988130267224)))) (node (node (node (lf 1409392645) (lf 3391773) (lf 1044942878038360132) (lf 1409392645)) (node (lf 11208532131) (lf 1053947873035026443) (lf 11208532131) (lf 11208532131)) (node (lf 14430052547) (lf 9150539918246993887276) (lf 14430052547) (lf 14430052547)) (node (lf 15369789635) (lf 1130484879725854732) (lf 15369789635) (lf 15369789635))) (node (node (lf 1695889) (lf 3260753) (lf 1695889) (lf 1695889)) (node (lf 33538393350187) (lf 85765799608348) (lf 33538393350187) (lf 33538393350187)) (node (lf 14966972619) (lf 9150593966940080570422) (lf 14966972619) (lf 14966972619)) (node (lf 61030211084331) (lf 101166210785318) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 12282159251) (lf 3416479) (lf 12282159251) (lf 12282159251)) (node (lf 132504104607917) (lf 8855392004271011168284) (lf 132504104607917) (lf 132504104607917)) (node (lf 9076798002144061571222) (lf 8634031095177303195712) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303419363505) (lf 7969660049559096819724) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 85837127663781805736280076) (lf 1080958477897957420) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4362575901) (lf 1080973869248479272) (lf 4362575901) (lf 4362575901)) (node (lf 14832853205) (lf 9150593983432754987092) (lf 14832853205) (lf 14832853205)) (node (lf 1711431637323710524) (lf 828755800259641370) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 188423) (lf 3260711) (lf 188423) (lf 188423)) (node (lf 125905692565667) (lf 963886874261880843) (lf 125905692565667) (lf 125905692565667)) (node (lf 7047028745) (lf 9150638997438796218412) (lf 7047028745) (lf 7047028745)) (node (lf 130307766132901) (lf 1130514567077117972) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 3288604689) (lf 3391835) (lf 3288604689) (lf 3288604689)) (node (lf 95119232770189) (lf 8264916049926136627228) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107603027) (lf 954873077803057210) (lf 6107603027) (lf 6107603027)) (node (lf 9224444023324234498218) (lf 1130522265537675312) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 14564139159) (lf 864776894657298439) (lf 14564139159) (lf 14564139159)) (node (lf 1466515) (lf 9150593952646429409308) (lf 1466515) (lf 1466515)) (node (lf 123709622509781) (lf 8855446067257749012544) (lf 123709622509781) (lf 123709622509781)) (node (lf 13651122103079349665842) (lf 828753600296828940) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1302559) (lf 1026920777309929483) (lf 1302559) (lf 1302559)) (node (lf 1441187618913386528) (lf 1117012562409111592) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6510338127) (lf 8634103164865969160278) (lf 6510338127) (lf 6510338127)) (node (lf 17248952513) (lf 8191264180520473935898) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 614411) (lf 3506477) (lf 614411) (lf 614411)) (node (lf 100067236438178) (lf 1008926169741606919) (lf 100067236438178) (lf 100067236438178)) (node (lf 12175256455500754599946) (lf 8265006136212335362102) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1859751) (lf 1130491477735243802) (lf 1859751) (lf 1859751))) (node (node (lf 12013707411) (lf 3457381) (lf 12013707411) (lf 12013707411)) (node (lf 7449468971) (lf 864776894657544220) (lf 7449468971) (lf 7449468971)) (node (lf 51133264076869) (lf 1008923970718318650) (lf 51133264076869) (lf 51133264076869)) (node (lf 1974509) (lf 1130525566756962392) (lf 1974509) (lf 1974509))) (node (node (lf 972878685320413320) (lf 105557411561483) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 101717107957927) (lf 100059450884136) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711950553) (lf 8265105225299742343240) (lf 16711950553) (lf 16711950553)) (node (lf 991351) (lf 8781559983183671934988) (lf 991351) (lf 991351))) (node (node (lf 14966579351) (lf 119856096297018) (lf 14966579351) (lf 14966579351)) (node (lf 14161584323) (lf 8412535047308448284716) (lf 14161584323) (lf 14161584323)) (node (lf 1008928926708973726) (lf 8634103170363527299168) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3260681) (lf 8560054952304818077732) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 286725) (lf 3244301) (lf 828755801064947750) (lf 286725)) (node (lf 53328528777233) (lf 125351036928011) (lf 53328528777233) (lf 53328528777233)) (node (lf 14161633475) (lf 900814488306401324) (lf 14161633475) (lf 14161633475)) (node (lf 53332690051161) (lf 9150666047623862812768) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 1155085) (lf 3309873) (lf 1155085) (lf 1155085)) (node (lf 57727649128487) (lf 1026940571136852058) (lf 57727649128487) (lf 57727649128487)) (node (lf 15772278987) (lf 7822320307239519846454) (lf 15772278987) (lf 15772278987)) (node (lf 1108016365787955366) (lf 1130500273828397082) (lf 1108016365787955366) (lf 1108016365787955366))) (node (node (lf 12013756563) (lf 3391851) (lf 12013756563) (lf 12013756563)) (node (lf 11879702695) (lf 1008892084880883740) (lf 11879702695) (lf 11879702695)) (node (lf 102762974708232082422267924) (lf 1008926169741606970) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1957999) (lf 5460866824533992112136) (lf 1957999) (lf 1957999))) (node (node (lf 50029725442067) (lf 125351036780555) (lf 50029725442067) (lf 50029725442067)) (node (lf 100617327796375) (lf 981884780365135912) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398212635) (lf 8265123239698251857992) (lf 51133398212635) (lf 51133398212635)) (node (lf 7986667575) (lf 8781695091172493295628) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1335435) (lf 3211543) (lf 1071957877793341482) (lf 1335435)) (node (lf 123708011454621) (lf 954868683447631936) (lf 123708011454621) (lf 123708011454621)) (node (lf 14295834821) (lf 8855301941074556616748) (lf 14295834821) (lf 14295834821)) (node (lf 1013431976714764448) (lf 1130491476527284232) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 647185) (lf 3227973) (lf 647185) (lf 647185)) (node (lf 90068884532267570048622602) (lf 1080989264223535204) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 129757137682572) (lf 8412679167994082541622) (lf 129757137682572) (lf 129757137682572)) (node (lf 15638241481) (lf 1130534359092019232) (lf 15638241481) (lf 15638241481))) (node (node (lf 1745045) (lf 3375481) (lf 1745045) (lf 1745045)) (node (lf 35737416572945) (lf 8043681221830785957916) (lf 35737416572945) (lf 35737416572945)) (node (lf 12618104419557713788950) (lf 7896107289032050409536) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1080995317913600174) (lf 8560262102494514708488) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1286173) (lf 864785695783780396) (lf 1286173) (lf 1286173)) (node (lf 16711688377) (lf 963875879145439272) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956933029609626) (lf 8634040113371674230868) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153058410315186392) (lf 828753600967917590) (lf 1153058410315186392) (lf 1153058410315186392)))) (node (node (node (lf 9463472261) (lf 3178785) (lf 1044953873154637912) (lf 9463472261)) (node (lf 12013854883) (lf 1116998268757737483) (lf 12013854883) (lf 12013854883)) (node (lf 1761475) (lf 8412697176895033917484) (lf 1761475) (lf 1761475)) (node (lf 15772442819) (lf 1130496974353940492) (lf 15772442819) (lf 15772442819))) (node (node (lf 1695903) (lf 3424597) (lf 1695903) (lf 1695903)) (node (lf 59926403964941) (lf 1008892084880736284) (lf 59926403964941) (lf 59926403964941)) (node (lf 7583948873) (lf 9150639002936354357302) (lf 7583948873) (lf 7583948873)) (node (lf 58830516477995) (lf 1130531060959739942) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 118209782145171) (lf 3359103) (lf 118209782145171) (lf 118209782145171)) (node (lf 1080961229026328720) (lf 8634040082585348653084) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 53332287348809) (lf 8412679173491640680512) (lf 53332287348809) (lf 53332287348809)) (node (lf 1085498367919587504) (lf 6272586616372495335436) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 121506840682651) (lf 100064886734902) (lf 121506840682651) (lf 121506840682651)) (node (lf 4362526767) (lf 1026937269984591912) (lf 4362526767) (lf 4362526767)) (node (lf 15101304989) (lf 9150639019429028773972) (lf 15101304989) (lf 15101304989)) (node (lf 2105565) (lf 8781415875692177211418) (lf 2105565) (lf 2105565)))) (node (node (node (lf 79791760605864921497911300) (lf 3457321) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15369281669) (lf 1053958870366240852) (lf 15369281669) (lf 15369281669)) (node (lf 15638143177) (lf 963870381587251254) (lf 15638143177) (lf 15638143177)) (node (lf 1062975421309026468) (lf 1130491477466808342) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 11879456909) (lf 3162463) (lf 11879456909) (lf 11879456909)) (node (lf 1062946280693907620) (lf 819740897981153308) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698586323) (lf 1053952271081603130) (lf 14698586323) (lf 14698586323)) (node (lf 7584194667) (lf 118759604789336) (lf 7584194667) (lf 7584194667))) (node (node (lf 14563844233) (lf 1008892087766876188) (lf 14563844233) (lf 14563844233)) (node (lf 12013838485) (lf 9150638988642703196188) (lf 12013838485) (lf 12013838485)) (node (lf 15101272279) (lf 8855491103254022799424) (lf 15101272279) (lf 15101272279)) (node (lf 2056419) (lf 8191120057635816423436) (lf 2056419) (lf 2056419))) (node (node (lf 2080595991) (lf 1116992771199516683) (lf 2080595991) (lf 2080595991)) (node (lf 106115221553312) (lf 1080989262411497512) (lf 106115221553312) (lf 106115221553312)) (node (lf 6376054815) (lf 9150666042126304673878) (lf 6376054815) (lf 6376054815)) (node (lf 3195139) (lf 8560081971703559094304) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 548871) (lf 3162383) (lf 909828290939273254) (lf 548871)) (node (lf 87046201075363972919820304) (lf 128652189450298) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 55531042021443) (lf 1008900880973905964) (lf 55531042021443) (lf 55531042021443)) (node (lf 6510338081) (lf 9150666053121420951658) (lf 6510338081) (lf 6510338081))) (node (node (lf 80999653353768227677749252) (lf 3244351) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 57727112224777) (lf 1117012562409111563) (lf 57727112224777) (lf 57727112224777)) (node (lf 129206509461699) (lf 8412616117599299239990) (lf 129206509461699) (lf 129206509461699)) (node (lf 62129454227497) (lf 999883787524096026) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 46731190509573) (lf 3539307) (lf 46731190509573) (lf 46731190509573)) (node (lf 16040452263) (lf 1116978477548388380) (lf 16040452263) (lf 16040452263)) (node (lf 121510330785989) (lf 1117012562409111610) (lf 121510330785989) (lf 121510330785989)) (node (lf 7584211023) (lf 7969732104954111623176) (lf 7584211023) (lf 7584211023))) (node (node (lf 85231410240267290920763402) (lf 131948911853575) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076626847213796245654) (lf 1116992771199516712) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765570287955625001034) (lf 8412724213885960978504) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 2023639) (lf 8781343814799604269076) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1597603) (lf 3326231) (lf 999900284157935664) (lf 1597603)) (node (lf 8265006124671624773776) (lf 981890281211904064) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 117111478853765) (lf 9150485875051465343020) (lf 117111478853765) (lf 117111478853765)) (node (lf 1153045214430691488) (lf 1130500272620437512) (lf 1153045214430691488) (lf 1153045214430691488))) (node (node (lf 385055) (lf 3195211) (lf 385055) (lf 385055)) (node (lf 783720904639398026) (lf 1080992562758418538) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 647243) (lf 8412697182392592056374) (lf 647243) (lf 647243)) (node (lf 136905372803301) (lf 138001058660388) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1237015) (lf 3473785) (lf 1237015) (lf 1237015)) (node (lf 91882494582086001678942224) (lf 8855337961075482624028) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14967054551) (lf 8633977051981774651456) (lf 14967054551) (lf 14967054551)) (node (lf 62129856913457) (lf 6051198665889813790732) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 15944730714125) (lf 981879282806915083) (lf 15944730714125) (lf 15944730714125)) (node (lf 3959840795) (lf 1053947873035026472) (lf 3959840795) (lf 3959840795)) (node (lf 6510321755) (lf 8412697198885266473044) (lf 6510321755) (lf 6510321755)) (node (lf 1153058409375531192) (lf 6272613645666841002010) (lf 1153058409375531192) (lf 1153058409375531192)))) (node (node (node (lf 10000375941) (lf 3326241) (lf 1071984267011932264) (lf 10000375941)) (node (lf 8338730055520019054755) (lf 1008916274136809479) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973286981) (lf 8412724198492798189612) (lf 5973286981) (lf 5973286981)) (node (lf 57731139018789) (lf 1130534357749841932) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1140957193) (lf 3490135) (lf 1140957193) (lf 1140957193)) (node (lf 90673421238059478307651620) (lf 6715389547731715719196) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1513262256589701136) (lf 963875879145439290) (lf 1513262256589701136) (lf 1513262256589701136)) (node (lf 13355929156955920744490) (lf 1130514568553513002) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 12416376981) (lf 3473791) (lf 12416376981) (lf 12416376981)) (node (lf 1466419) (lf 8412697168098940895260) (lf 1466419) (lf 1466419)) (node (lf 66526963769429) (lf 8265123235300205346880) (lf 66526963769429) (lf 66526963769429)) (node (lf 958563) (lf 8191048000041778364428) (lf 958563) (lf 958563))) (node (node (lf 121506840682637) (lf 954863185889493046) (lf 121506840682637) (lf 121506840682637)) (node (lf 3959873583) (lf 1008923970718318632) (lf 3959873583) (lf 3959873583)) (node (lf 1826911) (lf 8634058128869695373398) (lf 1826911) (lf 1826911)) (node (lf 974943) (lf 909828290133966874) (lf 974943) (lf 974943)))) (node (node (node (lf 13490004101) (lf 3260715) (lf 13490004101) (lf 13490004101)) (node (lf 88858040197222780681601030) (lf 1008923973604081750) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 119310502109321) (lf 1053942375476838454) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638225063) (lf 1130500273559961622) (lf 15638225063) (lf 15638225063))) (node (node (lf 792721505079361672) (lf 3408225) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1433647) (lf 7896026204447548293148) (lf 1433647) (lf 1433647)) (node (lf 14430134467) (lf 981901273039798330) (lf 14430134467) (lf 14430134467)) (node (lf 7584194605) (lf 1130514570298343492) (lf 7584194605) (lf 7584194605))) (node (node (lf 14564139169) (lf 1116978478823964700) (lf 14564139169) (lf 14564139169)) (node (lf 101167016476820) (lf 864785690750451752) (lf 101167016476820) (lf 101167016476820)) (node (lf 136904298930389) (lf 8043735289215570313288) (lf 136904298930389) (lf 136904298930389)) (node (lf 1859763) (lf 7969786150348663422988) (lf 1859763) (lf 1859763))) (node (node (lf 6375596055) (lf 105562444922938) (lf 6375596055) (lf 6375596055)) (node (lf 1153027619828400288) (lf 819749694074175532) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 123710025195679) (lf 9150593986731289870426) (lf 123710025195679) (lf 123710025195679)) (node (lf 3318163) (lf 8191327234213792120864) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548883) (lf 3293455) (lf 1071957877524906022) (lf 548883)) (node (lf 123705863954589) (lf 136347495383047) (lf 123705863954589) (lf 123705863954589)) (node (lf 11953940559313576148996) (lf 1116987273641410604) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 123710025212121) (lf 138000521404464) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 10537279629) (lf 3408193) (lf 10537279629) (lf 10537279629)) (node (lf 10920940892388331929608) (lf 1026943869671735392) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 13624713357) (lf 7896161326730020814902) (lf 13624713357) (lf 13624713357)) (node (lf 66528037642313) (lf 1130493677161185312) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1220755) (lf 3408241) (lf 1220755) (lf 1220755)) (node (lf 35737416622121) (lf 8043645193033766928412) (lf 35737416622121) (lf 35737416622121)) (node (lf 990910679573217428) (lf 1117015860944044090) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 13503521126143666798638) (lf 828759097586614280) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 87421711769747) (lf 136348770959400) (lf 87421711769747) (lf 87421711769747)) (node (lf 1515703) (lf 119852807700520) (lf 1515703) (lf 1515703)) (node (lf 12765570287405265141786) (lf 8855464086054305038408) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 13872496543863466164312) (lf 7969759133148945661972) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1409359877) (lf 3277083) (lf 8560262124484747264048) (lf 1409359877)) (node (lf 2886000675) (lf 1026926274868150283) (lf 2886000675) (lf 2886000675)) (node (lf 15369543813) (lf 8412670155297269645356) (lf 15369543813) (lf 15369543813)) (node (lf 6778806307) (lf 1130525561388253192) (lf 6778806307) (lf 6778806307))) (node (node (lf 1187979) (lf 3178833) (lf 1187979) (lf 1187979)) (node (lf 1053937981793255562) (lf 1117024658312331376) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7449731147) (lf 8412724203990356328502) (lf 7449731147) (lf 7449731147)) (node (lf 1117024664621449416) (lf 1130534359360454692) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 10256777044238822162438) (lf 3219847) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 132503030849709) (lf 8265096193911231774748) (lf 132503030849709) (lf 132503030849709)) (node (lf 14967038163) (lf 8043735284817523802176) (lf 14967038163) (lf 14967038163)) (node (lf 13577312605488510992432) (lf 828743704692031500) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 51129505521685) (lf 1053936877918584843) (lf 51129505521685) (lf 51129505521685)) (node (lf 4094124077) (lf 963880277192015912) (lf 4094124077) (lf 4094124077)) (node (lf 6510321693) (lf 8412724220483030745172) (lf 6510321693) (lf 6510321693)) (node (lf 893021) (lf 7969732114849716273178) (lf 893021) (lf 893021)))) (node (node (node (lf 13221666949) (lf 3162407) (lf 13221666949) (lf 13221666949)) (node (lf 10773096719422698307588) (lf 1080973871060746312) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 57729259970569) (lf 8855464070661142249516) (lf 57729259970569) (lf 57729259970569)) (node (lf 107598678076771388835266596) (lf 1130494775867523092) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 2214731785) (lf 3277145) (lf 2214731785) (lf 2214731785)) (node (lf 90673421238059478307602444) (lf 7822194192156302082076) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1513271053890682896) (lf 1053947873035026490) (lf 1513271053890682896) (lf 1513271053890682896)) (node (lf 131407411765419) (lf 101166881873968) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14563942551) (lf 819740903416971292) (lf 14563942551) (lf 14563942551)) (node (lf 3959840787) (lf 8412724189696705167388) (lf 3959840787) (lf 3959840787)) (node (lf 12691900403601495457864) (lf 9150566950839874437184) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 811091) (lf 8781370831999322030092) (lf 811091) (lf 811091))) (node (node (lf 990879889489084556) (lf 981884783653765174) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11732417493144888000542) (lf 1008926169741606952) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 53332690001999) (lf 8634085150467459645526) (lf 53332690001999) (lf 53332690001999)) (node (lf 17249018081) (lf 1071957876719599642) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 106507) (lf 3391789) (lf 106507) (lf 106507)) (node (lf 10846928735012479320070) (lf 1080981565829988363) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1663051) (lf 7822284278442500816950) (lf 1663051) (lf 1663051)) (node (lf 2023657) (lf 1130525562327777302) (lf 2023657) (lf 2023657))) (node (node (lf 1812127763) (lf 3375461) (lf 1812127763) (lf 1812127763)) (node (lf 7449485359) (lf 8633895967397272535068) (lf 7449485359) (lf 7449485359)) (node (lf 8043744303020015894674) (lf 1080980466318344250) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1941739) (lf 1130525565817438282) (lf 1941739) (lf 1941739))) (node (node (lf 972878685320429716) (lf 3892641803) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 3691405335) (lf 1026915279751708712) (lf 3691405335) (lf 3691405335)) (node (lf 16711885013) (lf 8855392028460266979400) (lf 16711885013) (lf 16711885013)) (node (lf 958565) (lf 909828289194442764) (lf 958565) (lf 958565))) (node (node (lf 14966595743) (lf 117657073008698) (lf 14966595743) (lf 14966595743)) (node (lf 6644342851) (lf 7896026213243641315372) (lf 6644342851) (lf 6644342851)) (node (lf 122610245099679) (lf 8855491117547673960538) (lf 122610245099679) (lf 122610245099679)) (node (lf 3178761) (lf 828753601907441700) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204357) (lf 3227925) (lf 8560081977201117233194) (lf 1204357)) (node (lf 10805813393) (lf 900825483422728203) (lf 10805813393) (lf 10805813393)) (node (lf 125907571876035) (lf 8043645201829859950636) (lf 125907571876035) (lf 125907571876035)) (node (lf 141302345490593) (lf 1130480481410842632) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 11610988677) (lf 3522881) (lf 11610988677) (lf 11610988677)) (node (lf 58827831877675) (lf 1053967664244621323) (lf 58827831877675) (lf 58827831877675)) (node (lf 15906414733) (lf 8855392018564662329398) (lf 15906414733) (lf 15906414733)) (node (lf 13282160193960214593576) (lf 1130514567882424352) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1286293) (lf 3359091) (lf 1286293) (lf 1286293)) (node (lf 26941055115281) (lf 8855301932278463594524) (lf 26941055115281) (lf 26941055115281)) (node (lf 1761367) (lf 1080992560946430010) (lf 1761367) (lf 1761367)) (node (lf 16175194319) (lf 1044936277747367944) (lf 16175194319) (lf 16175194319))) (node (node (lf 8043492070650799079562) (lf 94561892663303) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711622839) (lf 131948912001064) (lf 16711622839) (lf 16711622839)) (node (lf 122610245001371) (lf 9150666034429723279432) (lf 122610245001371) (lf 122610245001371)) (node (lf 141303956299993) (lf 1044936278552674324) (lf 141303956299993) (lf 141303956299993)))) (node (node (node (lf 2483134469) (lf 3440925) (lf 999910180299456586) (lf 2483134469)) (node (lf 11476967587) (lf 1053947875249963072) (lf 11476967587) (lf 11476967587)) (node (lf 1646787) (lf 8265105209906579554348) (lf 1646787) (lf 1646787)) (node (lf 15369789603) (lf 1130485979237498892) (lf 15369789603) (lf 15369789603))) (node (node (lf 1302667) (lf 3293521) (lf 1302667) (lf 1302667)) (node (lf 26941055131661) (lf 864776894657396764) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 8634103147273783115830) (lf 16040714443) (lf 16040714443)) (node (lf 59930564976683) (lf 138001058676774) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 14429642899) (lf 3441021) (lf 14429642899) (lf 14429642899)) (node (lf 132503030833297) (lf 9150539909450900865052) (lf 132503030833297) (lf 132503030833297)) (node (lf 1777753) (lf 8855392024062220468288) (lf 1777753) (lf 1777753)) (node (lf 132507057856689) (lf 8191020978444014092300) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 85837127663780156267462668) (lf 1116987273641295883) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094009373) (lf 1117002666804314152) (lf 4094009373) (lf 4094009373)) (node (lf 1810651) (lf 8634103163766457532500) (lf 1810651) (lf 1810651)) (node (lf 2105595) (lf 7453250302382673575962) (lf 2105595) (lf 2105595)))) (node (node (node (lf 319495) (lf 3309863) (lf 319495) (lf 319495)) (node (lf 15369281699) (lf 963886877818667092) (lf 15369281699) (lf 15369281699)) (node (lf 57730333745161) (lf 9150666019036560490540) (lf 57730333745161) (lf 57730333745161)) (node (lf 128108474179749) (lf 1130522263658627092) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 270353) (lf 3440987) (lf 270353) (lf 270353)) (node (lf 97318390243469) (lf 8412490002516081475612) (lf 97318390243469) (lf 97318390243469)) (node (lf 5704933395) (lf 963880277192015930) (lf 5704933395) (lf 5704933395)) (node (lf 9224444023324234301610) (lf 1130525564072607792) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10805747849) (lf 864776894657298443) (lf 10805747849) (lf 10805747849)) (node (lf 12282388643) (lf 8634103132980131954716) (lf 12282388643) (lf 12282388643)) (node (lf 119311441764553) (lf 9150593972437638709312) (lf 119311441764553) (lf 119311441764553)) (node (lf 2056439) (lf 828755799320117260) (lf 2056439) (lf 2056439))) (node (node (lf 2214846491) (lf 1026920779927552054) (lf 2214846491) (lf 2214846491)) (node (lf 106115288670369) (lf 1026943867054456872) (lf 106115288670369) (lf 106115288670369)) (node (lf 6510338079) (lf 8855464093750886432854) (lf 6510338079) (lf 6510338079)) (node (lf 17248821441) (lf 8191327230915257237530) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1155211) (lf 3522861) (lf 1155211) (lf 1155211)) (node (lf 26940786663461) (lf 1008926169741606923) (lf 26940786663461) (lf 26940786663461)) (node (lf 12175328513094792527882) (lf 8412580088802280210486) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2023663) (lf 1130493676758532122) (lf 2023663) (lf 2023663))) (node (node (lf 14161191059) (lf 3506533) (lf 14161191059) (lf 14161191059)) (node (lf 385063) (lf 900805692213379100) (lf 385063) (lf 385063)) (node (lf 48933972254741) (lf 1026938369496236090) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175177901) (lf 1130534362850115672) (lf 16175177901) (lf 16175177901))) (node (node (lf 1269787) (lf 105562444922920) (lf 1269787) (lf 1269787)) (node (lf 101717107957911) (lf 864791188308672552) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711885001) (lf 8412679177889687191624) (lf 16711885001) (lf 16711885001)) (node (lf 8121147479) (lf 8191327223218675843084) (lf 8121147479) (lf 8121147479))) (node (node (lf 999887088878043286) (lf 123151745236999) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 15235326147) (lf 8633895976193365557292) (lf 15235326147) (lf 15235326147)) (node (lf 1008928926708908190) (lf 8855464099248444571744) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3293449) (lf 828759099465662500) (lf 3293449) (lf 3293449)))))))
set_option maxRecDepth 524288 in
private def p44385 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fd44655223860e246a86bd0d70c29487e3e180c5017207cc90f8342a4431df43cc521f85be076a90ec3a106d5486e4a588dd927a237290cc1f304420682495c92d1255485e40b80b4a42b042c1b65213919e23d44a848c5927a2312908c11f06d9483e2b38628a41b0e841f552038bc6470a900c3d90f62480c90052078f62481a905c7311a3d48263d88c13078a3092903d20319ad481602f87b1226609bc8cc8e84a4070f443d883c5190148061e48c6ea3ff1efc3e08748a3fb02043d882b5056600ac062911aa3f703ec0d251f983e6459a8fbd17707dd44c60fc9130a3eb02043d980fb0392068a8bbc0e522ed207640e89370ff147ce74286c51d1917f62fe8e24a3e31efc3e087b1098a1d3439351ef85e20bcc75c51ed896a471a8f5c28b1d5147a607191a0a24b02e405f9124a3cf479c8f48e3d035239028f4c1b30356394a8f3ce551cfa06bc72151e586d238828f1ce9f03c239ca8efc1dd1d36077c0f08e85226239b23f6c7ed23bd478609980f701e6394a8efc05f23bb217413b51db816a45644354869926a21a28ecc7b30f62434476751d7846e09da8eac92510b5474e0998e6ca3a303640698e1ea39f09fc1428e28a39b212c8e5c9250ff546de02f8285236d470606e91c11d3147263d987b1096e471e8688ec0a38b088c2ff51c380ba02d48c1813aa38303648dfc16b1c5546f607080b49113252444451bb87f612aa8dcc0dd01b2389a8dbc03700c546d649b8804a36744b419750898eba1ef4844891ea3634644726513f8eba44fc47b51af80a2028a8cfd19f234146b603d805f046e465c15291ab90b246a649b886aa303460442d51a780be465a8c8c4c1232146960ef81ab016a02448d1c80f126a200a8d0c07f008e028a8cfc7c302a605340ea47f1816a1fc440c519d902602d28cdc4bd0c05466611882b6a32f08dc13851918f6646428cac02b056d464e8b38e9ca32314ec301518f8f661ec425b918da1a23b6a898c0812261462e4148132a3134344746518780c60014099488781c212cc4434331866202d28bec4b322f945fe8bf80b4a30b24944144baf8f622ebc3848bb0a30720a48c0c925102545fe3f68814a2fb0bdc0708887816a1cc4198c81706621fbe3f78886a2f71b14739517980f201ec742517780fe07348925175926a20928b9c05d0072035c8b8c06322df02d4895d12b0fed20de4888836a2db0f64105516b90ba1fb63f6882b026545168a28856a2d3079c0995167838a45428b2c93510ad458e49b8832a2c30bb48afc23f056d45763d9915b8f6243428acc9371021455e423820ca2ab082c05a9153a256211a8a8c7b3229f02040d05127a24e06ac03f8e4ea29b02e41a147e58fca1fdc031514b9056244442e51498266018c8a3c825228b24d43fb51439092450649b881ca27f252448f50b5810a42d289ec7ef10bd44ee0b58e3aa27324f4483513790be02d43f78816a2631ecc8985135810244c2899c23704dd44c608081a4a25f0cb4896c0b5110244ae49a880ea2531ecc3d880e1065a22043f2880f016a12bc8905127834e06a40d58e631c9e449602780a2a2471ecc3d884b52243434477d511f9d6e246e11e827c8fe71fcc48d511d8f861da42168514a2371ecc88cc0810349445e2608602a22b109c889c5c90a29444612382490ee5443e35687a68feb1fd4498510d828a0e3a885c1890375442610f81daa20f0d641b651058f1a440e1cc87aaa2031e343ec839d0f55439e3ea90e6a1ff42ec01848f18c2a1de426d88f1118e141287ec32918ad43ee11f805104d143e61d2836ca1ef1ad43a150f589ca1584879c5cb0242145a878c3a1024e0db23cdc7750f3543be2df87caa1db1e2c2b590eb8fb243a61d187aa918f24b446348db9292236a873c6a90f4d43960768342a1c71ad43d350e1844e18ba86fc523118623364a488cc86730d0419c80caa1bb1d9c84750db8b921c0421984a0a1b31bdc2df848d0941435e495892d11e143563bc854309b6140a869c4c10a5e42aa868c0850976100424950cf8fae1eba866c7d70fb61ada865c857126a2202864c78f0895431e488882aa18b19b433b8772a187030c01850c18dda42fe3bb8659217b1ef447d892d127d42ee12082430ee542e625d844aa16f02143d88e37216b12f424950b38f1617e2858c0ff09ed42be2e284a6a15b1d843b6853ca15707dc2fd50a98fb21eba853c7890f59429625784d291cf24d447350a38b8a12aa850c7050f95427e062822ea13b03ac039447188e201ca84dc935116d426608b909784b600c22fece330b1638da2fcc5fd018e17e284ac4ef09e21dc4849c36b2123099c12f8030a11f17343e5508d8b1e422e3de88db2113252449c5087861a0aca842c245055d420e3ba87990ca6420649488f9927a23e283fc2cf20fb1ef443d891d128141ee38290798b8a1f2a83bc7710ec607e41c650758b5e1642839c927128f25244a350718fae0e7c837c57d0f5541b6084819ea0d741ac6dd85451bb141ae2a4854f1b5141a63ba869d0aa61e72833c7750f021e6a832d065076a0ef45865065963e0ee466c506389d213ac0185061a0c21bac5f5506184c62de282fc5af0ba24176270858ea0b7416c2a4854b1a55416e69385531a89416682c8c890aa6329282cc5490a96323282bc3230dde0b3a3cbc7750f2d) (q (ReplayFast.packedGroup 6 0x19cc76392cf88ba0192966c035006e39148fa8e56a597016c01d845700c947b63d987b123d94a6e258929aa5930c0c76a52c781b602d2962c3db06654b0e93a92a51d554a6e94d927506ea07cc0ee80c7018a02fc02d87b30f6209f4015802f0346124c0d38e9f1d9e035c03d82fb016a203c49a88470792082a94dd27506ea48dc0bf925303e6077403e929b0d8a3a6c18192a525833aac8b9828f0cf23b4a952c0c512354a6e1ba929b254a1a0c88fc375018a447a952c07d24ea48dc0f981dd0d063a9c76a82fb22e54a6e062827d047a1a0c75b8679051e3c1291bd13103f639dc8b58e6b0fa21a0c73d51998c1e13528b6c3d9069545ae0f981fb22620774062805b22da45ac7338e7701ae0bfc9519237254a02d4409892510b646641408e6924e2475c7365199818a02fc3d8913304de46647365237a26245ac17f81f31cce035c8b6876b0ebe09ac1c9805b0f7e0fb4737828507b6272491b516b83e601848b5929b2567035c8dc8e9ca53745ac8b691310ed61d7c135839303e607ec062805b25660a141408edf1d3a3ab494d89111056213495a92bf253d4ace8b681dd05fe4522955c0c5017e1ec4899826f23323a6a8a4c05b230e23b442f826f002a001c8a4516ba2da07ec0ee80c5017e016c3d892ab05fe45ac959918711da217c899826f25774664768518780b61ffc4169186a2d74aac17f916d03e60774062805b01ae033c72191f52516395474d80f322d644ca959d2ab05fe45b402d92b31222217413a52b78972448a959d16d25664ad495b5181a30209d295bd16d22621dac3af826b072607cc0fd80c7018a1f0c3df87b10fa217842e98ea70e4e3a94315845d194a110c64652b3a55645b4898876b0ebe09ac1c987b3170d4aae95580c501724adc1a582810512036c8b691310ed61d7c135839303f6016c959929b12224afc96092bb0fa2490c75952c183e607ec75292b51e061cec7804ea59d4a1cec75352bf8f664af61e28c68a5770a04144817f24a6031406381fb01724adc1a592b3017e1f0c3d987c10f621b143e891bb1ded4ae68688e9ea56b213441581dd017e016c3d98133027203c42e881a3034e0832959d2b924e23b4495a8ed2a557031405c92b706960a0414480db03f64aac95992b99d663ad43e8873b1d6d4ade140828901b607ec06380c50f620f6495592b31d563acc8fe833d0e4e1f4475b52b383f649c47688ed325664ad639d92b0a56749c406380c50f621c9c958c7d11da94abe4888890a55b3a6c9388e96a55745b40f981fb018e031402d87b125362444415884d253e3a8c75287d1250e3a9a94fc1dd017e016c3d98133041603c494f516d86f245b28a9c0b522a608428ddd1bb092545b60f9913100b61efc73380d705fe45b41f6921f050a0f6c91b92a787a227b291bd13103e6399c1ed81fb1cee4a8c0ee80c5016a203c49a888106661ca491b516da26245b471f803503f639dc95182ff03e6399c06b81dd00b6031495280b5101e24d44238803017202fc3d992a70346069c105808f07b24aa615c8342a54f44c40f98e6701f639440d98090a2db44c40fd8e7725460bfc0f98e6701ae077402d80c5254a02d44078935108e1fdc8fa8e51006e018c1408e6922da48fa952c07b00ee39b49458e3ea5471ecc3d884b525434344739529f834e068a90fc3791cdd45b60d381f3226207747348e6722da487a94ec1dd017203143e082eb1d2e45b41a1529b85f208dc8ee529981ee079c03d83b106f2063c934918510694a5e9008cd6a2b3006c05a91590fcd457e47688709d5b1ec47568ecb0106457a944c7b1046e4a541eb83b10fa23a4c9448e94a52b223c949c92510b609da947d28f1d2949c611f9270a523124c758528f87623b52453c925114d4a36177928b05f63ae2945c07f0f620b6c159528986124a1e39d8726a50b468c05a5283926e4a0640880b4a13702d484d84cea4ff02d426a909ba136203a93ec3090e8549ee06b80cf1d3247e4722527981ea03cc74091311cd547863d991e10266020407881a2a4ef0ec47655275810648e244cc89907b949ce0738342a4e31ec404182d9056949be58d83c5161149b602d80cf011e0194935d1cb100d49a607b8132a4cf0ec415152658b5e13842e88590a4c703b40f9913101021dac3af8393060e032c92c834aa4c301ec151525fa4424976149925b90ce24ba915d22b016948863ba9220a4b31c7c3df87c10e85068604087c30f660c1c1a180b901ce068488d80fb03b5495e1dd831d07b949561cb836ca4731ec491c5253a43249041cb91310ed61d7c1c6488b927a222a928c05b01ae07841058133249f4614425524d8f861ecc3df924b8c5e17e2924c3950719491e46088951019202e476880aa48b39fc921c0e705be0d0a920d219072e3a2291fc07f01ce0b7c8d7523d845a18ba44cc92b11311fc63f888c0a47709441b85239848a0c2c15b5237a2621ec406381fb0e4e39dc3e88e7aa46b0c1c13e52338f3248b63de8929127a24ea433c91d10cd486691683d1243148b690092070f661ec465889e1245a088410c822d034232e42e98e91246313042ff512ba2560192917c01f008e076c0d1522da402481c3df920ca457244440a52298f7e057c0b283eaa44f053c912c14b07d548663d88a0f2402481c1d087b30f7e3a2490c83ea8feb) (ReplayFast.packedGroup 6 0x395c92283c301ae080406280bf00b61efc3d882ff22920a04144870b056646ec07b926924a220a40d381ab124a09cc44783ed07ae0ec4723923f1d5546ee14e87b1018a02fc159917903ba02e402d8e871d263a141a382370e763a5425980b52526204a385ce5703ba1fec06b82ff22920a04922812f0ed61d7c1c983c3053a031c06287b30f621c2c9298e871cfe49c4139833d0e4e3a5486891f28e17077406b82ff22920a0410080c7018a016c3d987bf0f6201e407b926924a220ac4148911124a09cc40a888f07da0cf405a83d70e4e0ec40c4927b19621c2c6594e578ff60804097829d03fe0f0c06b81dd018a016c74080f724d246ec92888291c8a069c0d489251cae223c892928d1d720bec8f7c3b107ad1fee100812f053a07fc1e180d703ba031402d83791d0201e407b8ebf237639148f781a70352395c89282b9251a3ae417d83b1253248fc7548169007208d476182a310da21ac49289370ff620a44248065026a151c10852999cae3afc3e0836905cd4a3615c805b25160b7475d8ea905ea0a2c01c832d00c649e68e58882a3df46ec722829d1d020f0c06b81dd018a02fc02d87b10416462c42683cf0762244475c8885056e0acc945823f05723aec754828b065946ee14e8e8100f20f0c06b81dd018a02fc02d87b10356082c8c5884d0762244475c880905660ae401a808ea31703dc03c818f0f6620d44198925126e20a44248135041a147c8b5c6050bf10f0e1e483d901ae04bc14e81dd0172031402d83c304e63a0403c9269104a20ac49a891110061fdc40a916b016a462c754803900c60a2c75d8343251a0ae494c8e44a317035c05c80bf00b6462c0318033006a391491f80a31d760b748f7518b853a3a0403c83d901ae02e406283171d7648fc1a18e45057200d494c516b8f661dac3af87b107264afc9008479238d09ce06b829d03ba031c05c80c5017e1f0c3d987c10f6245ac922918b1d0e494c1398e7f24e23a1417c914905120d2c749873b1d2a46ec8f9427381ae077402d82810466461c476885f04e5462e0ee924522d6035c02d9269104a20ac49a89110fee21748c58e4924f200d41408062a48b035c14282f32291462e02d81dd24d220ac488885d104a24d43fb880322d6035c922918b01ae02e4062805b05020a241a1834b05724a6c8ee830124f61cec76992711d694a6e03c80c5017e1ec41188007056e391c94cc1ab011d49ee76a92711d6d491602d81dd24d220ac488886f00f202e4062823705f20d0c91bc2b924cd45ae0ee80c500b645ac9348825105624d448887f710ba48dc142828124f24a2c92192451d5549e60628ead248b08dc17c827687870f64100829d0f86075c1e1916b00f21f0c100829d03ae016c0ee916b24d2209449a87f71056244442e923705020a144148925106a03dc0d380c5031e4914756829b24ed4916062928b24864a64755523781ae016c8c5c063000e09ca8b5c0d7053a0774062916b22920bcc17c8e8725163a128b5c29d018a0a1414092451d0d0f0e14e81a701ae04bc0ee805b0f661ec4740807901ee49a441588291222249440a8835031e06448e3807903ba1dac3af839324020f0c23c80b4853b077406380c5017e1ecc3b5875f0f6244c40fd81f322d648dc94d829d072649ec7628e99259a4b4475c91fd056e0ae4015802f0346124c0d38ec100fa462c1ed92bf1d764ad494589111c8a2024047518ba59a49ec1059251109a49e44888e57101247d40478e44853b49d496a918b09620a728c5c07b00fa476214ed275253648dc0f981dd00b60a7474d80d7253e02d4409929d124a00148c5529fa4ea0c0c3418ed4a53b48dc0f992751d36035c96a929b03ba02e406280bf00b61ecc4078813126a24944018847105204cc94f80f107b20f6c0d18ecb034e0d0c94e82b9011d0a7606d929b246e077402d829d000a4aca14ec0db253648dc0ee80bf00b61ecc14e81a301e24ace099882b1222205496e429d83e6018414e92b3053a0bec0d392d5253648dc0f981dd00b602d44078813253a24d449292df108e20a415f813925c23a7214ec1a725aa077402d829d01b64b7494ed29b246e07cc0ee805b101e204c49a8925108e20a4099813901e64a74970c5d904194a7672191f51ca90a760d3927502fe494c0f981dd00b61f0c3df8087019e076c96f82b9053a0b0c05a880f126a211c0d0929d06d20faa96fc0cf03ba016c0478805126e204496ec2fb01694b5693a929b246e07cc0fd81dd0172031405f805b0f663a8c76880d700f60bec96a80b5101e204c49a89251006211c414929f02660f641ed80f1000a03cc76f81a31cc20d0c0d391f50572023c72652d583f61ecc3d892daa53748dc8b581f303f607743d987b106ea4a6c7628ea324ea3b4403d82fb254a3acc96a917325b74b5c96cd0d11ded4b5e25b86831e054b5694d81fb06ea45ac76292a51d6649d4768817f24a6031c06280bf0f661ec4147827d1e0200bc33a84931e064b4e3628ef6a53745ac0f981dd018e031405f805b0f661ec494d927b1d3247b496692d11d7247f415b82b9005600bc11f81a309263aa40d38ec100fa4b4c49b8805011e39149458ebb07b60bd4145912ea5a7204442480b5078e082a968d16b259a47b493d817f24a6077402d807b05f602d440789350fee457476086c51d92))) (q (ReplayFast.packedGroup 6 0x47b405a880f126a22dc06387b1018a2144393872921963b1c307845d09a94a56754827303ea1c2c14e805b252a3a44751807901ae4a8c94d87b10f664aae86884af1ded4a8e94a88510e160a141448edf21963c0294dc1dd016a204c492885b018a02fc3d89137232e4aea94acea9018e03143d8827303ea0a740ee80bf00b61ecc94a929b1cfa035c95092a3056e00bc1188493226e01f474652a3a2f23a1411b9136a5431ecc3d884b523114a6e94a8ea90f6209cc0fa81dd00b61ecc03c929b2542036c89b84b525714a8606280bf0f6208c411b92b4a53701e494a8ea9018a1ec40ee80bf00b6035c94d8231000e08dc15b91d9096a45c294dc4b1226d4a56142828105120a74428929f04e607d438380c70f620314393929525354a7e74390cb1d254a6e7528e9ca52b214413981f50e164a54770c6731dc14a563d887c30f661efc8658eb50c564344938860f1df23b4c2c592878762341a754c2ff018a214413981f50e160a743e187bf1d023a6476282fb05ea3ae475d90cb251649c476381d71c8a3aa4315828f0356183c563485190a239e618182ff1d91214606d827303ea1c2c14e81dd018a02fc02d87b11cf23b2474a8ea71e06448c03c80b5101e24d442892871daa0adc1598231047e0ae475b82810072095a943c29d1d2a01e40ee805b224602d4408893710d620cc05c87b30f620ec411b82a30572449c0c992458b16448273cc0db0e160a743d987b10fa23b147488e791da20ec492284b725b1491673c8ed1046e0a74748807903ba016c3d987b1016a204449b886b055248de36292d89cf30a74748807903ba031c06280bf00b61ecc3d882b7005e08c411f84931d663bdc14084b7226d215e3628d0a84e709cc14e8e650e1639dc05f87b1018a39e473682b71cd608fc73482812546215c03c81dd00b6036c17f9137a26e09c273cc2730e1639dc9518e6b10ae0a74732807903ba016c17c92371cf639e4138885f11da205c9634e79850a0a2473790cb1cf148de139870b0fa239da385c27303fa39ac38582851cde0a2473c90cb053a39941408e6924e239b41d8885700f20bfc0fb8e6701ae077402d92371cf61ecc3d882a910d624dc86888111ce612dc05a523783fa09cc735870b050a39bc1448e79219639ec1408e6924e239b43d987b10d8a4a82865c0c7018a1ec49434ead895e02d272bc4b301691c2e13981fd1cd6215c17f805b0e1609c242bc0c5017e1ec41188237056e39b2385c1fd04e607dc73380d7053a399403c8e6b05fe077402d885f11da205c05a87b30f6243442578e7284e70774062805b0ed61d7c09782730e16491417f837907263ab442b8e57252a033c86581f7246e4aac721885b2516249474d888f23dd432e1bc812f053a07fc86580f706f20bfc02d8275043b07743d9885f11da20b409d85d90bc246ec10e8caca52b07741bc82ff1d5a4522944c7b30f6212dc95c50cb853a07fc7748edf07be46ec94f8c609caf09cc385924506f204bc3b5875f07263ab442b82ff00b60c4c06c90cb1cae48dc9448f02a46f0de475688570f7e07dc1f69236a51301e417f92891da20ec45be528983ba031c06280bf0f661ec415b82b3005e0ae4249912f096e3bda72bc05b05fe0de475680d92196215c03c829d03ba031405f92b31cae1f443d89129251e481615c82b2a197031c06287b10e4e1ca4865827490af0bfc14e80c7018a02fc3d8928d240a217c42b88ed126a205c3ff88810fa23a54393872925123a1c06c8332a513031c3d880c50e4e0a740ee805b0e763a4c06d84b108ba02d400180669d5b0de417f829d03ba031c02d828505020a24756928d1d0e39fc93892891d093ab6140828506f20bfc0ee805b1d5a3a74956823707624a541eb4ead85020a141bc81f71d5a4a6c77483df1dbd3ab60628e5707623ab475783df237606242e98ae9042e31f2757cecd24e23aba72bc7b31cae31a295fc2f3018e03143d887270e5209c4865d0cb06654ad615b8e9a924324f4490875ca567016c0ee92ab10be23b44169268a48b0f643858273025e0a743b5875f06f20e4c922928d246e4a6c94e529f80f20bfc06280bf00b61ec41d881891da20adc159928b04620ae4726826f019e00d4047880b9016217a94ec3c516f94a6e03c82ff03ba02e4062805b050a0a041448edf1d663c041a1834b24e2490c39d82b91da2393478182370762033c25991db054548de03c837905fe077405c80c500b607dc934882b1222217443792ab050a0a0474e92ad068608dc91b529985720a8a949c925105249a2946ce9103ee39f2922c379025e0a742e781ff257e0f1472bc5d3043631aa385c273025e0a743d9876b0ebe1ec47408e9903ee0e4c762870b1cae1fea633c3c918cd1fee1e492be8e1709cc74c81f71d8a47b4062812f0ed61d7c1c9829d1d0201e40ee80c7017e016c3d987b10e163b2439387290ff63ae415b82b3005e0ae42498ec10b1646ec19e8ebb01b20bd419851bb8f6646be63d83d119a11fee1398e9903ee3b1414e8e810f661ec41d887fb19a2395e2c591c68ff703141398e9905f6031c3d8870b1d921c9c39481f71d8a47b410a87fb1d760f7c75f47fb853a3a0403c81dd017202fc02d80d906620ae415f82bb1c8a46bc754470b84e63a640fb87d11d890f0e02d82810072018a139c1dd0ff6) (q (ReplayFast.packedGroup 6 0x49d48bc81dd00b6061c1bd81f503ee45ec96d80b5102224dc419886b115e1a0c3d887b321a24b2496086c3a56a39ea1bdc187053a09cc93a917903ba016c3d987b1248a07f48bd92d90d8643441bd8e19106624dc40880b524d20ec4685918b0e263a9a70cc3b103250dee139917b053a49d48bc81dd00b60dec70c80b48d874b640c387b30f62069c91b91270762342c38986c2a24f069c91b92d904e649148bd81fd030e0a7493a917903ba02e402d87b30f6202d44088937106621ac457912721a24b0694c92b581ee0ec40ca52b38012019294cce73223e120291bd2d904e649148bd81fd24ea0dec91b524584e645ec96c827325b6061c14e927522f2077402d80b5102224dc435883322f20774922819307624b22922c1dd01724b2489387b30f620ec468590d10fa24b4a893cea7224e0ec415c8195002a0a8a40cc8190169061e14e827324ea45e40ee805b0f661ec40c381f722f64b5496d80b5102224dc419886b115e4b6486882a7031a448e3e88ef69c3b39dc2c58e72854f3c0c2c59120830f09cc0ee87b30f620a9c0fe818722f6448c92290d10d060ec4934918b1c3949a673d84b71ce5462e02d918aa48b49d4341837aa2f749d434192aca247061c15381fd053a09cc93a917903ba016c3d987b1016a204449b883310d643443418e192246063c00a80f7055245ec73d5123854e061c1d88e1990262494414880f126a211c139927525663a6a0c3c18725b2386270ed2451d4d386625986c3895e44821bdd1d9096e3b520c3c27324ea4b6495682a703fa4b640d3829d04e649d48bc81dd00b61ecc3d880b5101e20444098935126e2494423883310d622bc414923721a2061c7538e9f031b447c8914187830e16cc0c481a703fa063414e827324ea45e40ee805b0f6606b40d481ab25324b1c934851f09c20dd42fc86050422387490086bd0d861b1470c837a9c3b0dd470e912124021b1c35f837aa533394471f923f253148de14e827324ea45e40ee805b016a204c4928829101e24d4423818d1d3639b476a92b5247e4b02153c27325b649d496a829d22f2077402d87b30f620ec417d80b5054e204449b883310d64b640c7801505524b7c91b8f02a5b71ecc3d88683256e4b6a153c1a704e649d496a82fb07620a748bc81dd00b61ecc3d880b5102224dc43592d925be3c0c75190d1035206ac77b8e611c9a1b1489282b9054d4b7e2c587d122431ecc3d89120a5b31a0c13952d5a3b2162c76852d1818e02e405f87c30f661f043d880a30046014c24984a0a5933aa476a52999cda38fc7349125046a4a62963c05b02694b0e1399275053a4aee92991f31d2912063628480a5730ebc1d59088a5670a7413992751d0a077402d92b2a56b09cc93a8e9b053a3a140ee805b1c8e06ac3e88ed1256707f4736926923160f0410552ad85f64b22952c37504f94a8e28f929181ee04d293fc60f24fd49468e588ba831b09cc0c680c7018a1efc3e087b124a2463c3858ee2a4a309cc93a818d1d960bec14e8e8722f2077402d87b30f6202d44088937106621ac45790d11db6447c3418ee322471b1423f511f85f60ec400b8019032a11ec1544baf8fa23b7a0c6c273018e03143df87c10f620634385c70b0e4d06365d7827324ea0bd40c6829d0f7e1ec488f9245224639f474d83ed07624a8c66b5245896e4942891c1f7031a09cc93a82f5175e447c14e917903ba016c05a880f102a24d4488888111221f449468ed107620f5c1ba92a5248a3aca88fc29d04e649d48bc81dd00b63a9c76a928f03ee3c0c89180b5101e205449a8911110222441eb911f248b0a2c15d832c975f09cc93a82f5031a0a748bc81dd00b61ecc3d88baf1d2a3a9c94781f503ee39ec78180f7224602d44088937106649140ca4baf80b60a74139818d24ea0bd45d7929125471b143d987b10fa24a6c0fb92b8a5371ecc3d892d8a4a31ecc3d89289097249421bdc37b06ee4222949c4230ccd2ebe8bc9241175e4a4674d81f71d531f447684baf83ba1ecc3d883b10fa22ebc754886b126e204405a928924a307dc96c4ea98f620a9c18e8b9c975f12dc05a8811126e21ac45782a9003211fa0c6c3db1d5209cc06387b1018a1c9c3df820107da06345d7927505ea0a743e092511d2a3b5442882e7047a09cc93a829d251e3a540ee80c500b609f4776837507020f5c73d9293111d494614e827324ea45e40ee80c7018a02fc02d87b30f621c3c897828b24a209f49619207005e08f43629290a4a30a74139927522f2077402d870f016a20544888891101e24d442387b30f620dd41eb87092482354c0c4820a975f0c841918b9106420c8c06387b1018a1c9c14e827324ea2ebc947418d8f7e080413980c70f620314754872707da49d414e87b325360f6c6aa8cd91ace0a7c76a8e850fa206340c483d11da207f49288e6ca53709cc93a80c70f620314754872705ea1efc10083ed053a077402d83db22f21ec41988cd91ace1c4c9474ea98f7e1f047548748a52b203c05a4ea98f7e1f04385827290a30f6c1d88c048e1719d43a64273853a077406380c5017e016c3e187bf0f621c2c13981f510a21c9c3948ea9252a3a0474c8ec523da01e406b929b07da3aec1ed833105720acc75c862b0762183c669529b84e607d494a8e9901ae0a7474080791d52077402d870b1d8a) (ReplayFast.packedGroup 6 0x3ad60f4809500f2061c02d87b30f620c2439390d10e521cec98f8eb526423b147638eb908ba0bec1d880b519c2203c221893519f622dc2ec84d4a64307a404a807900b60bfc05a8811126e22bc96e845d08fa3be296ec05b256944ae02d80b5101e24d43fb8067000e44da75ac1e900f2016c0048eb51d8e117475c912b25b94c7e3d8808305664c7619f80caa257016c8954eb5803207a403c805b05fe02d489b881105120a0449b8ef91d6a20cc435911f24e23b4a98cc4ad012a01e402d87b30f6207a42618e79016a204449b88af21a24c5498c931aa2471204891531b8fa211f477b531980b6025426184ad00f207a473c80b5102224dc41993171026249442d8017003206541e88276a62b204449b886b106607a403c912124f6447c98a53179d8a1f447645315902224dc45784ad012a01e423e9120a567203c49a87f725654a1e3df87c30c5602543d98f031d4e49ec3079286a6270dec2535311816a460c09a530fa5de4c3603f84a6a6171ecc3d89309810a124a04ac0db01294c1e1bc93058d8a31ba951c30701950636419886b115e06328adc7bf0f821ec4259870b224102563d9915b0129457622984ce812b45741d881e9012a01e40c3805b0f664a8c25686030a3e4c148c88e7301ee04d4415891110de4c1c34184b31df54c1e73982fb030e1dac3af8ec1072608dc1bc82a9138e452438982851df64c0476d5305895e4a8a981c3db19ad4c0618492eea5ff01ac978d1cd04214a8e8ae82fb03d2025403c818700b61ecc05a8811102624dc492883310d622bc41492f1031a464426092a31ce54bc68ae82fb00f207a402d80b5102624944148095030e1ecc26086030a3e4bf434192f325e24a2c8c88e72a5fb1ecc0c384c10c06147c02d929125f14bc63d98095030e1304301851f22ba0bec03c81e900b602d4409892510524bcc11b928b25f24bc497dc05b226e0a141448ee0a5e30c2497852f9a32239ea945c1e900f24a2a978c05b016a203c49a88b725e14bde1bc89c6a5e31ecc0c384c10bfe181430187b1214a133c394845b0e4e14bc77f52b380b64aca0c6c1e900f20632385c30f0e15241e483893d25a7252c3e9515da2ba4b4a976c8b7099d4b4e97684b325da0c0c0f4809500f2061c02d87b3016a204c492882925a649d48c884c1254639b2969d2ed012a4bac978809503d20c0c03c805b016a204c492882925a64bce0c3805b0f6646442608e6b25474a8c30152d381060c0c02d80b510262494414880f126a22040c387b30ed61d7c3d892f30192180c28f919107264bd414292d3056a0ae4196832f0e124802969c813124a216c02d92d2a5eb016c90f81391cdd4bce04181870f861ecc3df87c10f620acc15b823f05da130430185ff019614bc072862ea5e3020c04a8187060a4bbe3e187b30f7e130430185ff019614bc076862ea5d70c0c03c81e9030e1ecc75c919109824bac73652ed812a4ba477d84af1daa020c91c8ec91cf207a403c81870f6646442608e7b25d7180c07b83790a3e470a93dc80f126a1fdc76a808324723b241e1927aa5d31a0c0c384c503d24b0c971919125be3ae47658e6d25cf0a14972c37922914b8e17a82ff1d754b863d984c50c06147c0f4807923224b7c75c928b1cd94b7e3df87c10f620c3496dc72725b319cc3a652d3846209c2961c7b3098a180c28f85ff03d201e43e187bf06124644297862f01da032c0418ecf1d7239b417f84af251703dc1bc91c2812b1ec43d990d101b602521bdc305251502561bd8ef7012a0dec78184b700f2016c0f48303016a204449b883310d622bc9619275031a3b42961c09506f63c0c25b807903d2016c18180b5102224dc4358ec525863b4436283b1046e0aa2961c37b1d8a025478184b700f207a402d8303016a4b0c76f828525a612dc05a8811126e22bc384847f003244da969c08306061ec48d982b9056a08c489b52c38106203c49a880306f601e43d8830525160acc72682b9224d4b061fd80e709550dee8ae837aa24f00d4049437b812a162c0c5c7d11df502563d987b121a20dec77b807900b6036c257809505de0c24187830d1dbe3b147688285046e07a489b409586f63bdc25784c3012a3b440f4837b1dee12bc06d807900b60bec05a8813124a216c34186731d8a449c78040958f621c9c394837b01b6062c03c818700b61f04041923905660adc76282b9047e032c759833f05023b7c17682f3236602540c18abca56b02d4960880ea48b03640678e4886f70dec187830905de162c0f580790f661ec492290d125690a7614e80b4a58324d445b84d0a56b016c76d8ec101b612c411b8285226d49161bd830d0b16476291bc60f1405462e72582e910a30afc428437b8f661ec41bd82fb21a2162c0f5807900b6036c25880b51026249442d86830ce63b0477c91278512465a70cc00500c90dee2c581eb00f20dec70c91d886f71ec4767808324720adc118823f06f5062e0c5912700f21ec41d88ed1010648e41868e19056e3b1477b8231047e0bfc759828100b6036c2579136a24f162c0c580790f620ec496a808324720c3415b8231047e0dec70cc0830f620c3415b802f0f6612fc249437b80b63b0475880db09620bfc1409136853b204c8e58066830f036c0c34273a2463bea0c3c2730f661ec40c390d10d064b0a0c3c29d04e6)))) (q (q (ReplayFast.packedGroup 6 0x39ca8c9c18701ae03648c99244a3070bec17a8eca892746ec0c387c30f661f043d8918323ba49d418391c72346021424992c1254547763d987b121a246ec73c91830032494c0c3805b0f664a1c0409131034a471c078830523e6180c28f9195256e1b147608e73046e0de48ee8136a56f44c47678e6d03da4a3a8cac05b1cf63b5476481ed06f208dc8ca91dd905624448ee51f3860a00648c791f325364a3e3d98081030e069407891310032494c02d807d096e1b1475c8e6d06f204cc4158911102a02d406b80cf1d36459c72351f38032463c3d98081030e0694078913100b63b54781919500f64adc4158911102a47cc05a52878032061c74a91a301060c149779286a3e7035c067928ea38f1f0c3d991c6a347006495d5183818646ec00c81870f6613048c7918324ea4ab48d181a501f649d49568019231e036c256925300b619e4964807b016a203c49a87f723e61b1494dc7d1253547ce06d805b1cc63c1401b92cea3070064260918f237639e406d80c90186061c3d987b1234644c40d2802b01e20adc86884ad0032494c02d918300f602d44098925105246543628ec1253239ca8cac05b1cf64a647645183895a0324061805b232a3ae4736807d06f202d48c191d2a347036c25680c901860064929805b0f661ec474a90d123e63a34938837b056601f473f8e41057202d401c91a301254b760f68e7b1ce64b663628e6ca5330de4099528f9d4e459c72752878fa23a4291cc7c30f824baa8ecc2fb05fe3ae28e3c08122a2069407d91c7019546ee3d887c30f661f04868930d0f621ecc06d84c321a20c24393873b0e5246ec17d807b0032061c02d93010196463c36180ed016a203c49a88b723b23be422e92dca3b31cec39480db0e0e4294268845d1e02183c75251bb8032061c3e187b3237649d4742808122a2069407d84c32546471e07380ed03b546ee06d83090032061c3d884c30e4e19cc394931f23b23a1475c8ed300fa12bc04082ff08ba4bbc8c792dca32b00640c387b30f623a3476791950349463e0f681f11cee44c4748518d9d9e49c4758401981b600628bdc1550725448676d84b51dbd3bfe1ed8cd09de71fec8dd48afa31e3b8a04ac4ad25bd006600c8095030e1ecc3b5875f0f6222bc25684b3095e1b0c890915b21a2464476092e9072639cc75ac3b106f231a25d7c7b30f624632457c0190f7e1f048e38749012a01e40c3805b0f662ebc8bd8ef324ea4ab40f480b51026249441488af0e621f44686885707624a3c30148afa38e3bcc93a92ad00f2016c04a81e9016a204449b88af10d620cc75a4ef383d2471c73c807900b602d440989251052203c49a8881175e00643df87c10e9202543d98ef30e621f4468683c506660a149798ec49de7471c73c807900b602d440789350fee2ebc8bd91211d920a1491c8067089a116c2298eff1de60fe4225851f0a6a4a2c73d523980f2016c05a8811126e22bc04a800908f945ee8e3923924ea4ab40f4807900b602d44088937115e21ac4199275238e0254260917aa47307a48e38baf1cf2471c26080c901861ec491c82b7056608c415c931700f2016c05a8813124a216c04a8285225e09bc1ba87faa47301e402d80b5102224dc457886b1066471c04a917b90ae1f4475ad1211d6a3b525d7c0190f7e1f048e38749012a01e402d8ee322f607a41818083247202d475d8813124a20a49438baf030e1ecc301853b0a3e4bd2943c01909822eba8e3c019238e130c38551c783d200643df87c125b201e402d929905ea02d44088937115e20cc00c80950f661ec494383b1032a005c00a92fb08fa471a943d29909861ec4393830d250e19cc22e8ed2a533006403c81e909864b7c3418ecb1d764b8c948c23725f51c2e3df87c10f621c2a943c0791d720a14895517b8f661ec493b8ee31a161c246864019803245ec25984af0d0644828bdc1e922f52a063078a80a2f74a6400c807900b645ec05a8813124a20a49438683060e49d404a81870f66215c301928f076227f4977528f8a3e016c29d92911cd9215e3d987b11da23c0c86883b110ae3bda943c07900b600648bd80b5250e1a0c00c5287a53200641839275012a05fc0c387b3250e03b406589fd0fa24a3a943c5cf0fa24a1a975c07f010a129a927d24f04214ace3d98d070bb233ea94cc1e9003249d426192ad00f2016c05a80950f661efc3e087b1262a1f4494c83b11a161c2468692ab8cf21d0a94cc4c11da149ee3078210a303460405a511f85f244ca75ad11f08f9386649b88ae8033006404a81871c3212cc2578eb5224138660f48019012a01e40c3805b0f861ecc3df87b11c32180c2ff851f1d6a39e405a8811102624dc492883310d622bc41492fd25e643448c8852f25164a6431792eb01da448e041830501953ad63d987b10612434497792c31d5f0ec44fe4e198982006600c86c38f661ec425892aa80334c6475a8e79262e1ec43d990d100f207a402d80b5102224dc45780951c32116c00c931b224607a403c8095102224dc41992870d86055c77f4019889a01e40f4805b016a204449b8833012a0fc400b80190896065428f83b1226e4a2c93d82810fa23abc77e815d1ced386640889371066203c49a87f703d2025403c805b25664c841d88e1903294c863d887b321a24c6e4088937115e025403c931b24f5) (q (ReplayFast.packedGroup 6 0x198c0eb833d004239ec0ac8073071605342328ef323ce162c9378f011d66193c7784e7b80f200647158e1f1c6e389c5d78e2900be0bfc25a8e7a9d1702240fe87bf0f8607d4315912123260ec48c781fd1d15464e3df87c30c561ecc74d92d51da2183c65683d11a0d463e2c581432565461e3df87c30c5600643d985fd1c6e389c8adc60f1a0d44860a08088a1130a0c89b4eaf87624c12754c0191c5a0ec47574e7b807e46924e1c0eb00421f362358072875f0ebc1d587cd2111215e00c8e3b0fd71f4471b4089811216161bd82a78f821f0c2534273a50a024a044c08903d239ea044d179054e161495d8ea923b21ecc0448ec11ce63bec02f823701ee0de43e88ef704ee1304301885f0a3e04ee476882d027502261d8876b0ebe0e4c8ec87b30f623abc075808904e61fac68587e50d8a0de476447eb87623abc07580890f661fac2ff86030a3e14bc42b8ec91cd647240c6805d01ee24dc413813490af0ec43e187bf0f620de43f28e712402335c1ef862e84e71dac3af8393098209cc3f588571de61f441ef8eec8fd7162c70e83791d8902261d887b30f62270c4e38c6918de11e42c587e50d8a11ec07b8ec91e06130411b86030a3e4a2c09d882b1052244449287eb10de20d400d82a3031e00cc04482b9034e028c7274eb595ce0f2457e4eaf80321ec47158e23260e38ea754c58525760a9c8ec87b31d9e3ae47368ed5096e3aa426086030a3e4a2c00c8e2d01d61f0c3e080d51c8e3ab60238a818942208623280728f9f0ebc1d5858d0b0e1f3436086bb2111161600c830910423ab21d6c7cf07520eb42c2482186120a9c3e187c11502130c98783090f861f0472c80eb104139663b5875f072600643d98e2b1c4617f475a4a81861200643e187c11c5a03ac2618821a61a032a153c8211cb24aec7578153104239648ec9191257645e4153929b076246443d987b1096e1b145058d0b0b160634751893710222a02153d191054e3c0c763c7c30f7e18ac7634f0582b23b92139c2730f7e1f0c31584ad23b23c147628f031d46017c06f928303193c162c58ec78f660ec43e88d070c1e3a9a757c0190f661ec47198e3b07621b1468591910bf9396641080190612396407684c3019646440a98e2500321ecc2fe8eae9cb30c2400c8e591d5b389407584c32472032a72cc8210986464472c8e8b803238dc0ac8ee89cb31efc3e191910c560c2400c8e590bfa162c07583b11d3e48dc0654e598f7e1f0c8c8862b07620c2400c87b313fa341c95980cb0a6a03ac3058e349ca7037c74f4baf8032037c7134821904246449644a8181be02d2410c0191c5a054c18480191c5a03ac7428ecf0f861ecc3df8e9b01be130c96180cb0c563b442c58a808e173b942c58ee889271314385418792222082054c05b016a016c409892510524a9409940198f661ec4868801924a602a45d79275234644c496e80a9175e49d48d187b30102061c0d280fb01e200b40158493232644c4956805b1ca639cc72e8ecf006e01ec72c80b5095a456a72cc05b101e204c49a89250fee20a403281350266113428f83751d15394e0548baf24ea468c3d98081030e069407d80f1005a00ac2499193226200649298589255a016c03e8ead0032494c93a87e500b6203c4098935124a1fdc4148e530d8a39648e9803706ea019409a844d0a3e3a2e13e8e698192112a729c80f126a1fdc02d8e63006e018c14886791e092ebe05484930032061c3d98e791ca644c48a88baf03da078c8c78e67098247125d7c493015239e47299193226239a48dd8bae9cd302a473c84931ca63a2c25791fd057201f43d98081030e06940789151034e464c898805b016a203c4098935124a200c3fb88291d8e39a4966808f1c8a018c16e91ea9cd301f402d80b51026249442d880f126a200c15c8285226e09d4003823306f2024c73482dd1c7d3b1e02d8e6f25323aea745c7b30102061c0d280f122624a3c8ca4e538032061c74a91a31d0e3a34740807d096e394c73dc1ed231e46447324e53850a036400c805b016a203c49a87f71ca639941bc91809ca70a1406c80191cf603e48db8e529cf7020c00c805b0786018c73f8033007608fc01883f91d1539461ed820a8fcb4b6473d45899db63b2c3628ee28153124c261870b0986124c00c81870f661624040913122a206940d380fb23ba0c343f280a903da078c8c78e6f1ca239b473386030a5e00dc8b38e751c7e0afc22d926c8fcb124c2618589010244c40c391930f6606948ee830d01e24b8c02d87e50c06147c7638eb91cd63b0403d81351056244440a8eac9d8f130c3d981870fca180c28f84930b1202048989193034a477418680f125c6016c7638285238e465c03d823710be4bec476882d095e39cc770c37902753b1e249921f1cde3b8414491488fcb124c26185892326477418692e300b6448475d8eb9259a3b1403d91ed0ce602d4763880f05221f92890c49309861624898919323ba0c349719121050a471c8c392e51ce5461e11b807b00b64bec8cb84b510be39dc4768379230d44862498edb00fa44828eec7bf0f821ec496d51c7a5ca39b2890cecb22424a422c4d2e30032061c3d98e871d1a3a0406c82850b12180c29d8e6503da4b922c4c01925be3a1411b807d1d0e03648c78e9125424bea2c2c5890b0a42228ddcec125ce) (ReplayFast.packedGroup 6 0x432c71940958f8202243d8813b01060c3415982b7047e0bb404a80e504624b8c3b5875f0f7e031c0fa8727072639648c681f703ea006471585fd1c6e473c711805f0ff609c407b8379043908563e080890f6204ec041830d05660adc11f82ed012a0394778409582760c343d88083056e08fc15982b901124b8c0f48079042a3b0476d8eb11d3e017c13f83db01ba025489742158f7e02243e087b10276020c18682b7047e08c401082150172031c3938e59231600647158e272372473c02f83db257d396601080190f7e1f048c58e2e842b1f043d88083061a0acc15b823f05da0ae497181e900f2006404a8215098a032c0718e591c5d08563df83ed25c607a403c82151cb2038c778c4c30195396600c8e2b1c4e46e48e7805f07b644ba10ac7c30f661efc74e8edf0b1618ac3078d4f078a341a09dc1e901121dac3af82151cb23b047678ef103ea07dc1c98e7302763bda778cecf046e017c76d80191c661ec406380c50e4e02e43df83ed1d3e0f6c06e8eff257e464c1438ef89cb31ec410a80c7018a1c9c05c80890ed61d7c3df87c11de207d40fb8393054e463c8c68e58a31f07dc0fa80b925c600647168ecb1d723b44736919300be162c07b83791da61fec10e828704e93bc63d88215018e031439380b901121dac3af87bf0f820fb48c781fd07260a9c77883b1231a00647158e2f1c4e388c1ed837918c1464e02391869de307f49718ef0a31f1efc04483ed0f820a8c40b918d808e462e3a691878d5601ca70ec7bf01120fb42c242158112006410a8e331c3a432e0b58ee49c3b3b3c1d88edb0f861ecc3df83ed1d3e0f6c70e8f018f6633443e187bf1dee17842e98ccf241e334a77fcecf1db61f048c54eef82d63ba2754c7bf02d60fa2732c20f163a2c5c42684792455392640a80b490e31dac3af8edf10a3162c73f8ef3106705641c948178f861f0417481d7102e0ec441988710b163a8c4288e4c90e31ecc6688c0d07b60afc72148338f663a747248edf0356162c58248178f663b2c7238e9b1da206ac1ed858b162d0a8e00c87b31c5a38bc71385fd07623bfa10ac089042a0a8c40b816b1d7d205e1518eb90762022475d87c30f661efc1f68e9907b633442c58e1d1d890a8e044821525c607a403c87b300be399441984c50bfe0a9c75483b1046e3c0415c8eef054621c447688171e0b12bc8de4f0181d2088c8d04eef82d63b62754d2e31d96038425792e09067017c97181e9054e3bbc1d882371d5212bc07480791dbe038405a8811126e20cc43582a3057246848bb81a71cc203d40c74eef9da23aa62c5816b1cff1dac3af87bf07160fa47794e658112085497187c30f661efc1f682a70fda387626289c38bfe180c2b3862e8fdb038c02f81e900f216141d8823710be204449b883310d60a8c15c91a10fda069c0c9818f01ee387242fc4af016a038406f8e9c8fdb038c8cf45858f7e1f0c31587b31d963a6c76883db0b16183c6a74215a5c607a403c80191c5638b4717805f01c212bc1d88237016a204440a8937122220cc435889105460ae415f82bb1c3e38a403f8051042a45dc0728e21014603d40d3818e842b0ec40f480190f861ecc3df8e27230e0f6c26285ff0c0647bc31783790a62388a044c7b1011202fc06281dd042a3a34740807d00be0bfc2c292bb1d2a49c41bd82b3096e39fc72082b9007e09cc06887d12519161674082ff00be3a3403e81dd018a02fc18987b1253e12bc2c2927106f60adc73f8e4104620a0c3f645859d1a12bc03e8e81003238940ee885f01aa1614720485f9d0a08dc17f805f0032389405a88131d12249442d815904ee0de473247ed81aa44da2c2c04701721f0c3e08a80842b022406280bf00321dac3b3875f0f62085473c85851c663b043f683931ce60de442f8ecf056e270c343485f9d82017c77d807903ba1ec41d8823718de1f443898ef704ee07dc42f88ed1ca6485a3f6c58500323c1471945858b0a02243b5875f0fda0e4c10a8ea89d8f1b1494b4ea99d5202e43b3875f054e011c756c7cd0d0d1fb604481fd03ea085473c81dd0172031405f87bf0f821ec442b81410fda0adc0ac89c307d61d0c1a547ed80f21ec48c983b10d863c0c75184b70d8a063406f89371022282c05a46c38b163b1a10ac0790112077406380c5017e1dac3af87b121961c9c39482151d823be402f82ff0d860e4c73980f706f23ab411b87ec9d5b1ec4767918d05660a0c19e8e7ba53a2dfa09dc37901ee0bfc02f87b3076208dc63482770bc204ec42f46c383ba031c0fa81fd1d3e394c77b86c3016a203c49a88b72332113422884591dde3bd41fc8535089508563e187c126261dac3af8e7b0726022403c80b900321f0c3e091d9042a0a9c77883b11e023ab47154f0183ee02e400c87c30f661efc78083791c4639c4890c04700e605c4221924a9e0308dc02f87b103ba1f0c3d987c118de31a413b84a108f2217c02988ed102e02d45d7846521393bc60fb80b900321f0c3d987bf1c5a3a6c75c8e6d008e12bc06f928b0a3e17e40398e8b8af618ba10ac76b0ebe39ec1c98089018e00643e187c10ed207fc15382151de617f4250846507f205b429e844a842b031c3d880c50e4e085419e92d09cf7022406387b1018a1c9c86580b9017e1f0c3b587670ebe1f040fa81fd1d1649c41bd82b3056e))) (q (q (ReplayFast.packedGroup 6 0x62c7198edb1d3e3b3c77f83db0762011c0718cd71e02124c77d870919b2461c3a2418d847a09a20c5c089012a1efc1f6818b24ea08740c682a30f861f0454087c30f661efc05c80bd13850a8e2c286c307623b7c75183db10a106363e187c1110d062e93a80191c5e0a8c24985fc812b062c0c68311003238cc0758089043a3bec93a8ecf03d24ab48bc87bf0f8202547298743096602d440b8856862301741888e7290af03ac1838811102a24dc488886b1122499c42b92a8902f49d476780191c6608d440b8eb0915f037c7534887808e0134254418d811249d48bc818b043a06343df87c12556025242bc0eb03d20f648f78375230e0cc60109234812b03ac18392750f861ecc3df87c106960d1c1f5809522420baa0c6c1e924ea4ab400c87b11c7638b425b86c50762282c0c6893710222ebc05a421581be0354721418b8112085477b8683031508560f48089060e49d48bc821d10ae03ac198834b24ea1efc3e082150e86205e0259186866307a493a91790f7e0fac04a821586623a8c06f84af0f7e1f0c31592ad0f6208541988f031da20ec43628235141616368ed82a886631b0c958421d8d06022210ac7b31d563acc74b83b10b16456a04ac39b2445022604480951d1200640b58e2481130254746808925c63a1c3df83ed1cfa0f6c10a821d1d2a3a1c3b5875f0f7e1f043a487310fda0e4c188c1fd2321087674084af00fa087406e81e300be02d4407893511020f6c3d892c506620ae41888e85075f020c8434311850e3a4c00c8e2524820a7c15f8cd91c82038c8c9421d8e6a19cc74942158112025474092e31d0e39f406e8e8d00fa078c02f8e91254202d44078935108e0f6c7488e7d01ba49ea09dc04b00e5025600c821d0276025404487b3043a16340fb92e303d201e41d78311042a3afc02f80e10e623c144078935116e429430292308fdb33641e88c82842b087400c91bf00f207a404492e3012a08743df87c10e920ebc25b82150622205c0b580190ed61d7c39881550726388c1bc8587878a31c2188c5871db108560448095043a163418883af0ed61d7c10a87ed07163b34438c7b107623b1a3f6c7bf0f821d243f683af875e3bb2188c7bf25c607a403c83d907d20ebc25b83110b0e205e0b5808300321ec471580e100be02d4398917d101e0ae449a82b5110208fc8e7833286231efc1f483af0f821d2418887ed82d61f3e00c87b11c5a0ec4362920a86230c440fb80190f6238bc2c4927701d2283c3f6458d843a163400c813a8b1b163410e808900321f3c7778e368f9f1dac3af858b1cfe45ec77946c180321faa2c6c7bf01120fa410e809502d6215a2c3c01902d638ba1d7c0192275087604a808925c607a403c876b0ebe1efc3d883ed043a02fc06283af1d823b6c77d8e9f00be0f6c06e818b1dee07f41c98e73240e0de463083b10e261c24767920506610ebe10e80b9018a02fc3df808907da02543b5875f0f621f3c0fe83930d820acc15b881705ba161c74c8e131d3a3a9c7338e9706f209fc94e83ae8b0f0ae43b5875f07263bcc97181e900f2161c1ed80dd240e11e42c688871cd601744384887a40e017c438c709066116367648eb700be09fc89745878ed61d7c1c98ebb1c2e3b8c90f83af24020f143848e5918e10ebe77985870b1a0ebc90346c18ed61d7c1c987bf07da4b8c3d888710d823a6474d8ea71cce0de475746c19de6161c2c681e900f20f6c06e920708f21f9402e80b5102a244444888870d8a1b0435d8e151d720de49458c610f064ae2443c1e91d923b541bc91ee90e31ec42c49277252d1f3e3df808907da00643e788711c5d21463d987b119a2335c2c587fb8d8a3c0a10ec089012a4b8c0f480790f6608747608edb1df63a7c02f83db01ba1fec0c58ef7110e17fc4ae884d1222205472b47fb9db63a7c1ed8efb0f7e0fb43e087b11d9e0ec466b87090e92336210ec7bf01120fb404a92e303d201e43e187b3043a21443e787fb115e3a6475389c300be4a2404187b101920acc15c82dd01c21cc474b827f23650ebe36086bb075e3182457d2e303d201e43d983db01ba22bc76491c9098217fc4ae884d1222205405a805d232239aa457c0dd07b607a403c87b300be22bc25b80b5101e24d4423888712ba17fa443c05f01061ec406482b30572221a457c05f01ba0f6c0f480790f6622bc2ff86030a3e2574425892510524be407b8ee092bb181410848af80be020c3d880c905660ae416e912904fe3ada3fdc5cf25c61f0c3d981d7102e03242ff86030c0a147c3fd8e991d4e4a2472180d32516464473347fb83d201e41ed80dd115e39140d5895d0ff522be0f4807900be1fec0d58e4f096e4a2c8d88e3e8ff71ecc3d88e648f9f022404a87cf10ae038c02387670ebe3ab23e7c7bf07da1f0c0eb88570f9e3a9c3e88ea28f9f1ecc3d883db115e1fec70d8e4d03562c5c57e87cf163922be3d98f031c9e162c0d58b1690a31efc1f680190f861ecc71787fb1dbe13044e1481781061f043d8916105651fee3b5875f10a108763df808907da02541888215043a17f4153807f01c61fb626080ca8bfb00643d88e3b1c5a389c36283b12605087604480950f7e0fb470e881705464b8c3f686c31d89085697187b10b123aec7659277115e3b8c5058cd70792063449b885923ad025604a82148277) (ReplayFast.packedGroup 6 0x35120d0cef5226239cc72e80f300ba3a7c8f19151034e082c4258925105204d428f8521249a3bda05ac095062249d48c187bf07da022405a816502e20dec02e81ed034203140fd86c7075a39547508ea301e6148436043ad8ebe44c43b4853d0f7e1f0c31481ed0b1203741ed83ac8d8f12d496b43ad80ba01f404087b3075a068c0d391548b133b7476f85210c1a35141e28cfc875b017401580f104fa0dd41d681328343022404a927523060dec0f6805d01021ecc0d280f1095e06842c486c1875a04d22c4cea10a3e14849268ea2834302248a881a7012a49d48c1837b03da017403e81a101ba0f6c8aa41a18112017404a9275230605fc72d86830b1248641ba81a1075b20ac48888150fd50dee03e809524ea460c3df83ed011244c47338e6f07b60dec360868324d10dee93a87b114761a0c3f240b580fa44c400c8e2f2372388c713805d03da0f6c1bd8e2101e60eb40fd8e37096a02d44078813126a24944238829042204cc09a83750ba23bca1d6c0192262388c02e807d0f6645440d3820b1096213449289111052205409a80b50a3e12b425a86031c6d0dee00c8e2d1c5e38443d987c123ea03ec70f82e922360afc9048c1f03f6301435f86c7075a38da188c08922620c4404a801906f638cc7608edb23c63a7c739816506f203741ed8e5d034205c44128ef5126a211c385c61304210dee04491310ed61d7c1c987bf012a0fb477992e302fe4864188807d08f20dec0b886c103da1c2c05c80cd0ff602d2385c089012a44c43b5875f07261efc1f68ef302fe486423c837b02ca05c43618073089a44c418892e300fa1b040f687eb101e204c49a8925116e20a43fd81fb102e069c38580f31cb6397c730860b099e037472a481783da44c418880810f66068c8f080f106f204d476185211d891fee898831101021ecc8a881a5034e03c438547eb80fa217a385c1ed101e204c49a8925108e20a409983791d763a648e08e508d8344c47338e6f03c603741ed80b5101e24d44238211041639d430681a71cee07ec8a8437b9de605fc90c847900fa4b8c8988311003238ac71791b91c46389c1bc81ed07b602d45bf8813239e249441491e5034303cc0994095812a022489880810f661dac3af81a103e606940159235071a0f7c33c92628343025493a8089226205fc3b5875f0f7e1f041bd83eb071a068490c9223246a0bac360802123ea039c039849388d205da1bdc089012a0e5c91a802b223607ec3af91310ed205fc90c86c1004202e40b8853d03ba02043d981a30f861efc315837b1d3e39cc77a8ef70c1a148465283d119f90dee039844d034e0c1c93a91310d064ab43f2805d06f60d2c1ec8493095e01f406f91548d83025493a80191c6638b434186c51c75124e74d86c51d4d0dee3df87c10e861a24394837b09263a6c3628ea4892712bc03e80df24fd0dee3fd8ed0812b022404a82a383e6459c1534215803238c204ac08922621dac3af8393012a1b0c1518e7901d605fc90c80810f861ecc3d88073089a124c1bd8305056e00ac0d181db245205941a58729042a3b92249c08922621dac3af8393012a0a8c73c817f24321efc38583eb0d821fac3df87c10e86124a3f5c0eb0f9a1b0e02487ea892703ac89887c1069a0bac8fa84928d83025407587c30f7e1f0402586c301021ecc1a586c1018a47ea3f5c0810f861ecc917470b812a05943b5870b06e1124e18880470f9e124c76091e31d9e394c77d8eb11df208dc03d84b32111124e188807d0fca12bc0f687eb0d8a398c45780f309251fae0f68eb91d363aac769837901be0a0c8c047cf81d61f32385c7bf012a1f0c0b280eb0f82012c1d086c10d871d0c23884a08d831f0c1a5834d018a0b7c0ed915089270c4403e87e5095e02d44098925105204cc1bc8eb90d8a3b22151c7c30f824c4c151421580fa0852151c309011244c43b5875f0726025407587c30f7e1f04151849307d60d0c17591f5008e05dc2fec0730b0b11bc2504493812a1dac0b2837085470224898876b0ebe0e4c04a80eb06124764151807b02fe48643df804b213a113424983eb0696490c3948ee5042b0854779831108f239c40f692b489270c243e187c10742490c253431180ba017c73542a3a2623b3c75c8e9b23be39b403e805f06f212bc06f821d816a204c492882910b604cc0c5c05f002a09da04ac17f243244c404080190f6238ac7198e271c460bfc0f18379012a38ec3628e2d060a0adc015911b03f61faa04ac07d00be00643d88309175e12bc05a8813124a216c13b8231046e0adc7164089812a022493a8683257502560c5821d012a02243b5875f0546124c0b58153071a16141888eec8b0b0c3c3b5875f071a3bcc33a91f10e15124e04a82a3043a3aa2151c21d011249d434180191c5e38cc3df87c11c761d243e7421d812a02243b5875f043a062c2c2815302d60e3477682a3062321c477242a38112025410e92750316161418887c105460bac02380ed00e601fc10c844125450a8e07683070ed61d7c1a3834309260f7c01082a3246916161d8830700321ec47198e3b0d821b140fb8a0f25dd0c460b5831089270f7c076876b0ebe054c1c68219246a009c8c3925925450c463b5875f24460a8e0a9838c8317022404a801924ea38b40b58ecc812b1efc04a83ed011249d400c87c10f62)) (q (ReplayFast.packedGroup 6 0x499476e88de9dbf08041f54edd92561e6a76dc6330d9d3b563ef87ca9da713742ca4ed180fa12dc4564ecd80fe03940654ecb8b7e16a2764c3f908c2112a726c20b1c9a023a763d30907f6428a762d17510053b0e0d9808e9d830bd41ed83d69d7700ec06c829108ae019a75cc6410db53ade2e381da9d6717d427685a29d6307e4080819c9d5f1c1425448718b3a21c2316c57b0c4f18b43e386269d5b023c726820c9d57041c0ce4ea9a152433c1174ea781d611c602684709d4b07b41bc81329d4713b42dd85eb0b453a8607d81f30386067274fc26906b60db271cc3f90a7638e274ec0d50082024a721c6f51c853a6e0ce914f0212168a1c8c2f9046e0ec41bc83908ff719243fd4e9981fa03fc74bc67b0cfe1dca74ac5830c053a4e03f81d8880b101420187728b1b01ec17d83b10b193a462e284a09d1b451413843e587ca1f2a1f0c3e10f950e461c882a89d1313742c74e8784660f0c8a2826e9d0b0d641b54e81868e39fe3ee83ea9cfb12cc33990429cf312c44564e77806a114c7324e7591821352739c30906921cf637e873d0f9539c637b86e09cdf45d48ab4e6d8c761982719ce33104d39ae184873b068d11ce23981769ccf12cc95a4e659c6a0192731c8030121398637e87ca9cbf12cc4564e5d8b921f2a434c3b105f602544348e5d002a0aa272ec3b103d2063a72dc2e10dc21dbc1b64e598e4e395e32086e08abf157c27291148e371c6c0654e5581f20522729c20d1c9f0244726d1b5109139161fe843a9c8718ec3704e41903e201a71fc6f30dc138ee92884ce9c7313042254e37900e0242711ce23022138d63fc8e33a36a0242718c5c90a2d38be21d8701215d38b6309820c9c5704d48a5827685c70b8c3e54e29911224e2713c45b00d5389685d82689c4745d440d4e21915a455a70fc4ff022538768e580669417036422d8a0a87230e444364e1b913e1ef270bc6ed11e938561fc84630875384e37b87ca9c2342f432b4baf88521c0486e86608ebb148c467875c9503472c03543ff87f210ea1fec3ff07fa1dca51dc1eb1159282e39884b309a11ebe3ea87ae938711ac09d4391a3aa22ba1c4c3890eca0e422c2c1f10b09201602d880484e701dc139495d80be44da4a4c05f230125160f0917292871e3c29e49418246426249ec07b24cd24ee06d915c926f12c48cc493585ea4b12240c07d090124b603b926c924b0784963491d80ee449a48ac2f92359244e3d990b680cf016c033406380b6018a034c05b00d1019602d806480d7016c03546558eee195232bc7770cad063e03c818e84df017c137409380ee024a152c07b0549064603c8190832b01e40ca408f80ee023a23fc07d08fd064e03c819284ef017c13b427180be09c213ac05f04e904d602e8134826f017409b413980ba04e2099c05d026511f603e847c812301dc04845078ef2141a285c7790a1514263bc85088a0b1de428242a980f60aa23ccc7750f311e763ba879c8a071de428149118776415a32cc7770cb119463bb86508ca71ddc3294865925a219247dc92d11f523d649e893a90ef24f443b483d927a20f200dc9250035235649288d490ab249442a481f924a207a456c93525291f8e49a87e2914324d4456489f9142227a446c8a1111921fe450887e908b228442248f391ea23ca471c8f511c5233e47a88ce919723d4465484391ea210a485c91d121523f648e88fc8fd325243f449059292241244ac8951229236644a88d89183225446048ab912a22aa476c8ed1225240e476890291d7244447548d79222235a426c91110991f9e49b87e6914b24dc4524853926e214a3dec9450f7924fe4a187bc927724ec3de493992721ef2491c9410f79247e49f87bc8ebb248c3ae47e9923e1d7200dc7e900351f9e3f3801a8fc71f8c00d48b5876207a417d83d6915f017c88f489381ee01748b4480f83be203a448c7d521c5221e30e90d28dbb1ec436e42b781060ada157c083055d0ac604182b08567020c159487b8106421215ac083056916963d985a48dc31ec437045a78f66169a2d4c7b30b51168e3d985a2814701fc05146df8f621b7a371c7b10dc51b6e3d886da90e30204836419f8102067a0cec0810339068e04081a28b571ecc2d5486b88ee022242fc78921cd216e20090b890af012c84e4851803238ea418c0191c6920ae00c8e32905300647154825803238a240bc0191c3d205600c8e249027006471c48119096082a407c07901ea06a40c748058c26116c97f47fb8c8e00c23f5c7e10f951f9648e887a8d8f1f7c83c46c38e0a0b9a360c7df20f517f615c91768b131c1425045858bc2480a1d6c1f70c050dee2ff860109da16a2188c6f905d10a9e4768892834b0bfc02f81e923de069489942a38f8e0fa20d2c85b124a223a0d0cc69078a31ea05ac8951169025649a8830811302241518095042a0224361809522621f0c3e080b5017201cc15391f50b0a05da05ac0890d86025489880810f861ecc3e09151034a03ec0ed817701c617f204ac0950112006405a816b1c6601f40f991510386069c8b39131003238bc71191d11c3e388417a805d03da00f40d0808f100a24dc4088f048343006415c82bf23fa38b205ac7bf012a0fb4044913100321f0c3af8769016a38cc76d8e9f1ce6059406e83db02e23bd40d081fb1dee18a429e85210c1a) (ReplayFast.packedGroup 6 0x27a2314c92311fa19420a7c14f24b2499c314923d077216b43e48e59244e49dc7cb83d11f1d3e5e05f80250292021404081891f2d3e3e3ba8085010626744e587bd111a0ecc14f8e57256539664b392588d77242c365414f8c5249640a7929f12cd053e31487c901064964933923d077216b43ba80c3018202140408e590dbe4ac42df8fd12566053c35d8fbf0d7a24fc47187d10b251aee35d86c5127e1ef4471888d07661d6c3e88590829f02047da8f8f029e3f5a7dac08100fe3d440d98fb502aa3f5a959c3d113c14ac605f8025029249649338629247a021404081892562489c7cbcfd125663e5c27685310b554ace0428ea30b7a0f4494452ad85d2030495652b18c5203043e4808300fe0ba4956c0b706954aa613182eaa543396436f529f8f9201fc041833d05d14a760c4829f1f792a260c48a88a4ef0e8493b49bd937a2abc37789b8937b1b9c37589bca44f1f1c91352998d261a2c4c9528da51a1bb43748aaea51b2a843738aa68c53499c92c8629247b0f444ab4629a4b218a40a8815d247a055c94e523d804a02fc0a492911fa24962314d2590c5202fc012814925223f461e889d69f2f01fc04183b11eca06bc7cb4629a4b218a44b3c3d1253118a631489638fbe48f2314c0bf004a052431490e724ce496403f8081251a05544b183d125123de2170c2e1068d258e4b389630a9e3f42946c0bf004a052431490e724ce49641e889572512062403f8081251a3e3294ec189253701fc0408fb11e9206cc7c4529790ae0fba946cfb303663d324e5c08501061bac378928d13c118a694b80850112052c0a787cb07d61b9409380bf004a0524948929b0296042c3ba926724b20f444ab89cf13960ee42d9818909ba24fc42188e30376164410485cf0c52276a94dd29d13ad4a5e94b929aa53b0f24517529ba4b20f444ed87df25330f144e55297804a02fc08581492522499c92c812707a2255c4e789d70b6e062426e854f0a0a230c46d92958ba61642948c085010249ae27685a8923b00d4032926b12394a3e1109282a51b390c4ef528b84420faa944c9cf0a9e276a943c07f0102171c11181d69fa3020c0408fd107624082933c07f01024a1c0a59266a50f01fc0409283823e074a93dc7f50a09496692c895b023e49644ad807f0102499e2e681d8a4c71e2c3d55259a4ce49641bd926302ae0faa93bc34f06d9498e933925924c60dee06180c1017e021404180810f8a1efc3e387dd0fbe28541bd8e591406169c36f89fd141e174c384904ca4e31fcc4915043a086247a936d1810a0522463ba8890a4c702fc012814924ce49649348a1b00fe02041f5822d0296280c9318f78a4d31e2c2b587d90f55499e4e383a1079227ba7aac1af1ea9498e2a9854f13e227d42139136a4b327bc7cdc3c9138d3de67cd8fd1035e3de2929d2cb228e04ca926c23d246a1e441ac836d02960e32925c7bf248b092c1268772a48301ec1789216a46f1874300523181da0f7c1a1522f81ee474a915d309245316fc8d1521f8522405290dc2ff03e24672907c12306e512562e284950f95482e076920983ee032a903c30505b2481611f82aea4071a2c32c9201a1021e628fdc43d0061195e3198656a3eb1cdc3f9892ea3e7486c2c848d98ab2236440051f1806a02428f7c58b08f947b64048090831f079c07b818ea3d7494426851e7a4d6023a8f2c8f3127d478e06d84af23a5387e0218e1ea3c343448efc6f70db9207622a84ff103a01928eec0f301ee3caa40ec81d0225476e0839118a3b31f9c3fc51d78e6213fc61d51d380ba4c428e8c0590061473e32187910ee547263808666a38f1cc419948e183f204040a4434d91c62544470890b0e121b243a987d2868b0d3405d8344a38b173405081daa3831eec8de85d9118646ee4a387d2874f0e9c8dd4edf8bb23b7c47851bf96020ef466648f18f76150447851bd89b6150428251bb845a1f641f551b98c2a23cc4a851b7845a0faa8d9c7d90f9546c62e187caa35b170c28a51a58f1a1abc3ea87a8a34713b42d251a181f606728c8c7d92321467e2148660a333139c88a519789ce14528cac7d51cc1464e37987caa3230e8c1f5518f8ca2463647d8908a3171f543e551678faa459a8c1c76f0ccd4606465893ea2fb1f5c3e5517b874a1eaa874c78b21d145e62e991738b5e18528b4c5bd09ce145a776c6e91dd9459e3d887caa2c3231447c86510eae140a2cbc5e10b2d457620590d8a16f1b9c85b515b89ce146a8abc26306e145563588660a2a30284255514587420dca890c5bf0efa18ec24685a322421b6a89dc793071944de2728518a26717642a48614a26310b428e512f8fbe1892894c6992441449e3ed862ea2431c1c2e787d2a23f248c48586cea1cf139428b50e38866147286ec35906dd434e4828874a19710cc33350b98f2605141c650b78e121b3284cc7db0f95422631d86daa10f1f7c11383eaa10b16fc24685a2a0db18fc01850578ba6164a821c8c70a093c163be879a9e071f743e54f01925614143aa879a9dff18fc31e80309dc716dc7714efb8a9e140c20584aa9df3139c2d14ed3866e4c72112c5b11da5085e112821701953bde09583709deb0c8c1694ef3908a1ef2448d22d0f2d15ce2b988909ddf08fc1584eed80fa01ec76d4ee592562422771c07900ee0ef410481bc9dc3))))) (q (q (q (ReplayFast.packedGroup 6 0x1f143a54e8f820a14e40a4491583924682439c5bf090a3aca192c0e300e50c7e03e86c5046e0c7c4ae8271122a218419288950e2d0c7e18f82a510e646a444a928106561c5a18fc321063e49dc38b4e8d9246242c3644e598f261dca72bc4111c5f18cc3284e298b8e18aa483c397220d0d3637385d3069a1d5c3aa89070d910d362e986e7069a27d25d7c48d0951267631c899c93fb1bb43848633231e1b224fbc35d023a0dc24fac5af0ba6163a174c70501420ba2218c41f086200c24f0c6f10776095418e82d693a715c48b449c7810a020c72b4975a00e403c3629016923323ec48c42c5858a022c7cb89c70f12274c72c869907a225d24e9c3d113c9271e344808b1f2e0e841bd89c7156e264c34992a9154d271e04589c70d161a649548988938f0e84344837b0116265c34792a91555256e3c4837b8fb21ea2162c08b1f2e28544ad89c707420dec085812713ea25e49548a090dda0b143478a1b0fb20e9c9348a0313ee46f446488fd13a6094432c841113e21e2435687a893a701fc04189d2858b4aa4504807f01060b1412889d38e0a0baa162c68b0dda1e04162863121050dee04583a106da0dcc3b2876f04a2098c4bc808b1f2e285450489c707420b1450d87d9074e1eac501857f099627c2162c68f0dda02140418781210618cc50787050dc1022e04589d314360dec50a83a1138e1e0495f895b0eea268c958892911ea28544d180c1016e01fc0418979068e0c847b682c52035256e4fe8a031fae256c2d985b913c1275e746806686f70e8404589d314361dd44e3837b13464ac44eb8979251e280c95989fd125223d41df895b1c521a7434989f1175e2822714c07f010640941628f7a93fb16d42d789e193ea3ed44fe49dfa04a3dec15f903093af0e8404589a3029e030400e802704fa25e44eb86a3141209a412a92f71f49275e4d1808500fe00740418027200e3d7415f82c320123fdc39f82690cbe12924e9c08b07421f641d387890f52280c35686a913e2132c50a49cf810a01fc014801d1c5e128a4e5c5c50fbe384a4cec6a70cc116ae331876f06d50d5e12a865886ab0e843ec928a811b1e243d4408b87a2022c1d08085010227a44ce83b7139602344ed835513ae3ed44e787790b6a24fc46590ed13a60d5c8de85cf021616ac4a9c77106d90d5e4e583b70b6a1de449f88cb00fe02042a084db08f60804282810b03a6255c0d4929a86ab01fc040835512ae4adc1ab447ba3ca18521abc35512ae276c2d7899d13960edc03f8081139e1de493489d30b9a0764085918123790d560c4926913b616bc2c1899d13960edc06180bf010217ec4e992650ba2238c747893e811b022c4f483a1247202342e287d91fae255c0c4926713390b1e2b29262811b1f641d080c3017e021404089d70b763a8c2d385a90ec61eac91b83ea81170e8491c814f010a020496282c713be0f444ab89db2512273c2dc808b13ae16ec75185a70b52274c2e784d90efe151496388cf0a45022e4e785b913960edc3ba818909ba24e446d8905044a164425a8189139e16e44e58953076e01fc03a808301024a3c2e289e51f6e278414f847b1e8e3e8c714808b011a07bc3ac835706aa1b2c3f3870d25014a3e2e292c2a5131f7c7da85c313ae0624933c08301023ef414f8e1313c1467e11683ee9f7f1f7c1d091b69f6f021403f86f7094d3de63ab8373021614224e6c8cb0a050b1e96282c713992a262e684a6939b0f444e649df80fe020494749cd8c0a0edc3ba807f0102272c4ab92b92512273c2da893f119608840eb81d30b82042c7df42c7a58a0edc3ba83a12472053c04180810b6e0b1c1e889cb139e24e47da88db13ae062493289d309ca27342b089df1f820a7c4f049df89ca01fc04180810ac23d347e082bf05863f2c7db85c9222a1bdc1f2885702f5273629f8553222a2732163c5b7258a0edc3ba83a12472153c16389df0f021e6c49488f50de2499a4efc54f0b6e1dd403f80811396277c47a8f011252042c3cd879d1ef21dfc34889d30ad22732163c0850106390c2a785b7034e0edc3ba807f01024b24965919f20ce24a447a86e50dd626f43ee87cb15123ef41638f48a33f02140418e4313c20a7c81286990d3a27944e686fb0c72467a965c3b70eea1a2496589cb259b23d4494879ca59702140418e43076e1dd4833892911ea1a8c4de52c98b6e153c1db8775259223d4494906712e94b2604280831c861bac4c652c7876e1dd4498893f20ce272a962c3d113393e267c88f8903563cda961c6fd25d54aa603f80830e064aa2960c56d0a294afe87489789f2f01fc041833d1f2d4aee3e482e8a57301fc04092b78b9604ac0ec4fd780fe02047eb52b3a0ce41a42a489f1088627da958c08501061bac3788a0f1c86282294fc5c30aba439a93bc8ed242d499e1e889de951316fc5444edd9dba247a92cc0c3017e021404092910c02169a916c775245948f63198652a45b48b4874c6990f312a2654489689faf171c11381d69e0316d43ba854f127e247c4658f009fa313742824fbf8a0a13744eb4fb5810a02042de84e70b513e3e34789969d071abc3d3466b8cd61dca0a7d25912ce053c92c8025017e05247c78e830ad639627c7c7d91cb13a0e92c80bf004a05240a78f8e9c53020c04083b31d0638a27cbc6ff05d13e3e8748e5987a2) (q (ReplayFast.packedGroup 6 0x189aa0bc255210550562a78cb6a8271bac61154118b8a1892a07c5d90fa550362da8af2a0db19a4331843720d949f693e874ca817233c3c1940989b617642914e838f161f54741526d8ef249b2a03c793028a14f2a02c4ab010e0702a01c6a90f514da63559368a8031a4472b53ff8d561d0a9fec7070e913ace2038eb2a7f715142a78dd4a0fb41f416a53f9a1021e729fbc6390d46198a9fac08705d94fce70085411bc111ee2ec847aa7e3137426d8dcca7df15145a153ed8a8a375a85ec6330dd23e1e85e86529d1b18cc3748e8c9eeb3dd439a8f86a7d724a446e905ea7d302f498453e78bc2163a9f2c02d26114f8e2ec8dcca7c31a2c3468d9ca7bf154c2a58dd6a6e31dfc9b853dd860a0ada9edc02b005a0adc0649308a78f031406393c6a77b1bb49de53d98a9e3bec3ce53d782fe075a9eac4ef0061226644c879a9db71ba476d53d38c2a1414100810b23894f463c08798a79f084c0654efb8b9a24a44628efaa79b232c47f53cb897e0c349e353c9a11608929e3c2b7005e4c2298cd31912994f16214899ca78707e4080819ea783151476e53bf897e1c9a9dec68b25994eee10481c0a5fb1a9497e53b98ba617646d053b78fa240e29dac5490aa635b29d9c4dd13e94ec62788772a75f038495a53ad8dd235629d5c54f0a15395672a817aa753176430a53a7878a347286ac41121a94e9634386ad08954e8e3568686a74310a4333539f80b212aa9cec54d0a8236029cdc43727330994333539783e6032a9cac33d26714e4e21b84aaa72323d49c7c92924414e3637687bca717463432953898a9a153c59853878dce38329c2c54d0a9e36729c1c77d21053e76182834a9f233e443078f9ca7033b9485b511f8eee447a0ddc20903754dfe2a38da6a6fb091418582b6a6f715342a785411b094de637386e916c1447e3748633223d4dde3be8edca6eb383c3768e0aa6e70c3439353718a923b72459c4b711653ab60688eaca2431bdc890458d83d21632402c0db100904560218114a68f036c9a3530581a24c128f2c3f323c9471e07091c6a437017c90d536f81ae08328e0c7832381149e3bf8526a2170ee4885530781ea4c1a97fc03f25fd0d36384834c939f17144e7458b83d6162a72bc6e91cad2ebe2df8baea6db03540484ec3807a3b0a2cbc4e10b2d415e2d79056a6d71f6c3a653698dfa1d3273bc0d51ced24f617d893c926f037c49b493581ba24d2496c03512594b062e192c0a68b01649a25337895e4cda96cc1fb25b14d9e0fd9320a61f00f498751518b9a45429b2c7dd25a13ede2e28fb68caf1ba432b51bd8b6a46f2489c0191225462603c87b10f6601f48c453638f66068c01687b1229e031c9848088a1131bd4844459d83f61672163c7d7058d4d8608f8906864b011c192487183f621c243dc30b10f54d7e262830d01954d76260852f1d914d6e9ad89b50dea26da9adc7030df22a7a9acc56d0c494d5e83e82d2a6ab21dc1695353922e1cda08ac4ff02294d4631d86f50cc54d3e8a380649cab39540be474b846e1d2a8dfd1bf076a0ee45894fb3876a0ee458a4f55a082413c36290248a4f151426d85269e9b3d347aa8fb2a69b170c28b534b81da189a9a4c68d269136669a48d990d322eea9a4c69b0d2e2fa28f3c03523cd445e29b91169233246439b459d821216729a3c45b0c2613528a5d14b02714d1616c865f268708fc134534183f6468299fc0d5096609ca885c5b322154cf63b983fd2677191401851bb8efa46ea99cc7dd0e914cde1f9847ca3cf033c8f38062a66b04242d09118882f0114228864f082d4b6625e92d8a6671f54998c3a50f514cbe37b864709161b6a996c7db25e54cae02980a2a65317340ed53278b92146a992c1c5033d4c8e2d884dd0a0541ce3e990730f354c1601e9304a4ef08cc93b53218b3e067a98fc7dd07d94c76930915f248139360d980d11c994c6e2c1847c9e9b06cc0d48f4ca63324ac91053178ec61dc41c9504da09a40fc3629022a62b0c8c1dd83dca6271bf43828348a62316fc253530f83660344048530d8f260e4a983c03d035e044a730c7db0b8a3982982c1b31ca5390601e80d11c814c0e3b6851aa603173428d52ff8596024a97ec6390cc11fc63f884d2a5f746748ea837904ed1fd63fa879ca5f31dfc3cd52f786f209ba97ac23712b9469e17c91a69d0f0a0474352f38dfe1f2a93bc27f24ed21ae0f08210905721ac41552ef8b623f428ddc7972376249a974c6330dd2194a973c6390cc54b8e35b86390ccd4b8617f92e4a5bf17248734e418366390296ec77d0fa54b6e24686daa5b3167c2ff51518e0a4542917c1e7245d4b5e2de87ca9c8302447208112a5ab00ec0328417114a1fe21abc6f106ad4b4619e83ee873b1e341ce837aa59f1c0c3e552cb89b6140a964c3a30fb24b1e3c487aaa58b0ca41ee4f1984fe0a0478c5279a4f20cba961c8a508294afe16c8342a56f17043e552b3850a0a047ff529b8e06098c945d18306d54a26010827c9d83078c760527785e62572934c76d0ee2093a933c5c103b548e61199237860209c270ece1d11754796257847d082a229c458518f8c821b8a2cec59d22314606888827c916711fc38b88ed1165162e2c581949f4b01740f792169f4703940e280a29d6710243b94ea3816e0fec02b80308e970be413b47478e8e) (ReplayFast.packedGroup 6 0x4acc7fb554f863a0b32aa6c55319b9552e6a083c519f155261b0838aaa8f1e4c9d855458dc21c741575543823600c2aa0d4a32a7f0d6c1ae8030a6ef1dd49bb436186be0d82a9ec1fd02f554eea9d817302864462a9dc13f02e554ce27695149e2f54cc78b436186c200c2a9cc3c907a22e4218fc301063d41ce3be9072a773336c1e88c849b474ee46d142138062032c109819703a954de0cc85a892f7017c02d829712f554d64fb837106b600c2a99c28b04fe3c42a98c12b06e554be78f9031050a4052a94d5290fa542662e39098aa5b076c0ec8213223154ae2e79318aa530f241e28c6b0ba631a2886c7932219549e0508a88aa4b047c1b955238ee20e2a633c3c518cd51cea398ca0a8db153c6324d2b9a5634cc6a0854d1abd34aea3685510a9e34aaa90c2230c4d36b62a88cde9b47368c2f08dac9e2f40249598f16839f073c3e5551f87920f14639551d98ee546e1e88ccca2fb171c8be551981fa03fc3b953cf83ee180210fc21f279d5446a88900905123c5a757c5cd1d5d545e3e381d4aa2b17042d1551386120d2aa88c28705223c4298cd31925b9543e1828346aa1b1df4763c777240213f49c84483a15e3b1c24190b4aa17542c2a885451b01542e6ba854b1b4d5426692854b1a6944568cc9114aa0f13742d8948caa0b1e3c343550391c2075288ac5c7084e445428e84e92a061f1425584a1039a42d431355038b8e18bc31281cd216a128aa7ec29b29f9540616591e6a9ff1cc43f854fd88ee1b3aa7dc6330d9153e634886930d162ef2a7bc7910d0d53d63498bb0a9e7137426d8d42a9e31c248fa879ca24f15ec89354ef844618baa76c1690c5d5236a468938a4271e0c90987d2a1a7434c169510f8b8e443a283c10b0a0d53ae70c88b88af31e242bc510f844653aa47fc4110d1a23fa2bcc7d70af2443a8f9c7830bc213848f987d2a9d71f5c2bc862ea9d302f43014d8f9b1e43d46ea4d8f8a9652c46c754e787923542a72c5491b494dc63ba9370a9c71e3c3b9933b8c864ceaa70c6fd084e1282a6fd43d006153763c09416a9b7108428d54d9805e09a2909d2130a49535e34594d5a632518291ec7092479505e31986e9282d4fe69fc8652986315242a78c30a9871ba4a614ee18a923b82a69c68f17b9505e3499416a9a311dc2c754cf8dfa12aaa66c877112d0af6384868f0579532e27791cea993491c267523d8d160af285ec8db28ed0b0693d879c857b1bc43bb82bd11ea24e485e8917120a1cdc15d94b2857b0af448b88f9227248f416094b2a1030954840879ca63b0bc498e54c78dd23122a62c6f10dd230e2a61c7972103420491e54b791f2231491e94b70a09530672488eb0bd12466374868f0652246491e54bf825252f604e9328a97705fc0ea48b1916211f2a5cc5cd2329500e3ea878d0732500aa5bc10b24754e2e02a818ca0eb1d5483a4c57881612a2164c32918ad0af63198737057a0b249c594b298af1a3c39b4c5598aa1b9c37586e918ad37462e985d91ba152d69408e19266d52ce31986caa6af0c8c9ab46bb924618cc35d54b1884e516aa57c4bd0bf552b625f8eb3261152ae01784f6a953307c12a8ba8a94f1ddc85e53cda79a1962a52c0bd0c01528e08f83709dc31dfc77054a189de4242a4fc32306422e92a4ec3291831526e1918321175152661d09210a92f0c8439b549589de1dcaa49c70928ad524623b840b0941523e1cc9106a91b236c2c8548b91be231c991548986522dcaa43c39f0f5952161948736a9070c8c39b54818e121e143e952d391ea4b4aa3fc4ed28a9455637d9154a8fb08d400d886d24c10ac611f82b0a8f718e433253c18efe4f02a3cc6fb27ed51de26e9074a61b0514986529589ba4a529c9c5cd0e0202749c9547586420b3aa39ccbd0a9a3252a38c7f50a0d51b669c85531a494ed664d855119194dee24284a09ae335c49bd93b528d94eae2da93aaa8df3fc430790529ae335c4a38946e9ae3368c6de854b1ae151c62a285511af951be6c985431bb551b66d585471af13b763ba8edca3771c248dd546b817a17ea749c0811d25478e03e91e2a8d3087c0ed80e302e9519e3c0877f18f1519606480bd068d0ac618282b0a8c7044c8a1820ca8c31c2496e545fa8be37dc3758c4aa8bf1b9c3778c4898bb317437586e718bd517637586e71801516e2e581210aea1472a2cc5e125b9515e8fa9220a8ab1a1ca29c4c308954f1638093c4a8a317642a491baa89f17843e9544d82fe16529f3c4e127cd512e2bf90a698bb383c3778c5ca893512434586971b29512670486911b353156a2486ef0dda3152a24ce090de2316aa23c04f014551162db85af16a106ee2db81baa88715242a98d80a8832d7c3788ae0a7c7174c9f1543f996a0f246ab543d8f2219143b9543ba87637bc2d98b5ca87716bc2db8b54a8731a445d154378b5e2b12a1acb170b5e2c62a19c5e11ba950c686b879aa85f102c28d542da1021e5aa15cd5f0b6e2c82a14c6fb0c721a8c33054278f1e1dcaa12c6e90dd62b7aa09c6e92825508e25f8746a67b1e4499e54218b7a139c02c80550a354e5637f9394a83f507c2d785b3166d507e6d685b7166950763a193130e8d480637492011c5d395e37888f491ff23fc71749cd8822395c47fc9cd11fd506e2dc941aa7d74fac3cb541b8b6216d45a654198402))) (q (ReplayFast.packedGroup 6 0x590e02d80d905e2392296bc7b325ad59062e992dcac7f15c428e546381e60784a31563daab60fec0445637a8021544a1653b1a53e170c2ae80570a29437e96584db21bd3ec63c090e89ea719049d84853ac6e3ec47a9425790b2214c12b563b81f603fc2d256398e323ae2b1bc1b31ea558d617f8274aa471d8ca914fc580f601e47e25633819e019ab18c1e301be2062b17c30d056d41d62e9894711b641d43e9562d8b9214727c9c7790b7223d27c6cf3d1f1a06ac7c94f539ea606a47a44fb1835e3ec2b15c6951c19585e01c9616ac530a44035562780720192442c84d1109589607b8134ac471a4c565562181ee0642b0fd245055d58760f0820aac371e5435b561985ea454ab0bc28b00c520569b18814ac2b00d40324c2b8dde1bb46155613820a0522b08c1fb0339583e3f78934ac1b01ec03c8f46a25b0bdc89691c687233ca47958f3107223cca927c1e1249e04cab05c2f106655826455880cac0f1be48be56058fae18ba716c0df1c59580e31c86a50cc55806122830b04f957fe0c695fd86b20e5402a836cab7b1bd4ade55fba66e52caafcc48d1d9557de38785dd0fa557d60938372abe7036493c8066a2e717448b955f1895e13422b2c7d70ac957b6a9f95ed006157be2e187db26b157b608b836c8583136c2a282c0ab9b0d64ae655eb824e15d428c55e98256441aaf3c7b30b82462aaf2c12b22d1578e3d886f72365578668895df87a232daaeec39b2bb708841f355d9872a441a538c26314e1575e2d995d5877223d2ae9c3951d090b9e31988fd12160b9c32955d18e120fb41899456a63f0cf498f50ef8f6643baae7c0591edd57361cb90b8ab97252c39687d28d771ddc35d55af8a8a56bc78255c983e6067214ec05b0539547e01b80f50352035c0c8951f00c9571e0f785212acd5716868864123c1570e30681e526dd57060809366903b00dc40e55bf89fe10529b9c6d726e556f631d86dcab77036403344e381e6138c29255b988ee1b6aadbc18924c956d626d85228417035c10591cd00c950c62da854f286156ce1a787e8a3b34764033527ba4f61e5a173d41f04a20a6c17355b18dfe1f7419e8744ab5f24a4ad6c8c5259556ae34c83210dde515aac1c6fb085a2672a7dd245056d06ee1de81baa38f0bdc8e345658f161592a70c5c12b054ec637993b09d5f028475754b38dd253eaa0fc6e92965506e2e494e0a797506ca0f539b8e0a4e6a97fc6d7279538be3748e2ea1971c0486540d381a64bfa5d7c6f7175d3b0e0688ec2aaf716ecabd55918e0656428cbc5bd232d41c63c69070a2ff1ecc3d890d1011139f602e917e9cb712bc73e44a585b2396a251c4a50f92128aad4c1e12acd569e229803b00c948be03c922eab4b012c87f4e578eee395a19dc77711e90cd619d83350195190e321844a8acb15943d355a382920d741b655a184a21962acfc3092415567610485b70c29566e06280c70e4d5666abf8346ab2f01fc04284a8ab2b020404285a8aa8f0d84aa35407828a501c3b8913aab27074c4708172aa3f458c3fc547389ba14229dad3b528e5084e37d951f0425564631f825d0cc5563e0f99118a92b1e4ca4a558d85d60bb419b82b69ce7099c739548ba9164ecaac5c359239d562638e957f0e91561614f82ceaa1354242a285511a4d55ee2f591a2aadb40147bd82c3204955160398174aa8313ac8485423884a13a428d53b18e321b72884c78f27611ce660b83c51851084e10985cd2af61ce435191090df6129a9c9cccb07a231d2884c6fb284656127b7c0852ad91ce631d957b0b9a084c37d87390cc655140428f6f090e046c3a381d90e3a065c0658ffb823e44227b7c63b0cc2198c04283fb21211ce62e686fb0f621f2c31d82130e721b7404184ab27264cbc32f95409eb33d6480e8f6f058640027accf5905760b2c7b24f599eb20afc7fd558187920f145f74b7f97220f445bf557b8b9a55bc10986fb2af655ccac084a6ab0f02dc0608342ab031becac09585ab0a18f42118660ab0b02149849583212241b2ac1c11b03320762ac0c6fb0e821f2c9858423095551fe3b1947eaafb541442d4e5989da3962ab9c0c92ae555ee2e6956f04261bec31d957f21ca0d0c05b84a7091655ec3a081d703b655f4331557f860a0c2436e557d81f64242abdc7b10df6423aabcc305055d55de02c8660aaeb0c7414c514d818a4532ab9c0bd06854db6020936caae308fc15a556f844248363ee920caadb0fec018556b87425492aa6d54d19c61544678554d8a9e5532ab4c135002222b2ab3c0f30269084e10987dd0df617343e595658ed65262ab1c6c50549556e9858088a76b4ed42a98c94a9435284aad554f8776553aa50d5472941084e1099428a9d302e4a744393871605741c952cd8eea4b32aa2c63b0df64224370823f2a89556e1ac8e58a7ef122425050359fde0f6c81a4c95990e32342a78c949ce74244a9f955a8427125caae86390df64fdc3518423012e084c2e68089248639cc06483072ac1084e37d93f700fe1a8c12f84232122046c02980970e8e1d34390871f0f8e084aab0d5050895557e3c883610ee5557637d951f84c64fda9dcd51f2771556e08d836caab332541e88ceaaaaf0f24aaac3c518c5554e1e28c6eaaa3345c2ec8d04aa7334cc1e28ceaa5670fe4a9f4e7baa7239ea78bcf171e1a) (q (ReplayFast.packedGroup 6 0x54742a791b198fa459e1e88cd2a1bb050c0bc4f9b8f2614f2786c5cd0941387606d8e1d2be12abe0798e7c954f12cc51f4a8d8a9e2f7a529c683255528fe06d845b09aa494403249f1a48e13424f7c9ef200a40541408f1e93df27bc14482831e1927be7fb828f1e21273e10d8626937b5444a9749a9878a26161e48c6a92ff16d42db8ac092f317fc92c80ca92e30ef41da8afe92cf06e44f04961878a2e4a4aac3bb077a2b522b2c5bf0ac9247637987190e85222602680728acb1bcc8b342c592e222241628955057224744f783bb016e03041a186890aca1bec4c2858328524ac44bc869d14a627c49bb936b085a259c7cd491d816e03044aa897105720d0c344856511120b1437d967f130a160c1db83c5147e25fc37594290d3a102c5298a2112c224749b5842d09ba49b44b3c39712cd25c616296b90aca1a7416292a9135125865109583144d255644482c50aca3e5c4aa89710d3a26a24aac8891f2e0b1404593610736192c4c28083010225849ff8955253a25e24b0c2c50aca1a744de89cf12c126f6162967f1379273e2b2869d053e22247cb82c501164d841cd8985010602047de8189139d295e272942694130f144f849678a7e030c05f85ff280e29ba48ec96713dd0b165048565123a1a4c162897e94ab171c111912694a702142d885af14a6506cb5b4a09923a159434996b2923b2824b5482c5803a009c16248898aca2474b3f856511122abc34b89bda78a2952444c889278a295c2b24889acfe4aa44de85650d2e2a9c86e8a8d111225869e289f091131a242b2869722fe09444c28775076e0a7c04589391246222448287e52b0a0c4c39786cb0c621d64b4f83b308520624aee8960951b159434b90dd25522a9c34c967f137a1dd43448a8d06460eec49189790fca5614128917f8e024b9a86ec5ad2d5d2a9e2b2869713512a369e28a20939f4f144b049a9a78a26a24c2c9851f6a273c8bf4a4d823e3a4a521c251142b0e5c86e42c5858a2a9cb554985930a273c8bf96bd14860f1450a49cf949a15924c2caa7139e26148d849cf8aca2a342df9259045a1f7c74589cead7b021403f870126212936b5e8a4c930b5af44c285649c7f02140418e3e94df5afc2a2854f14dd5afe52f854914c15af62df928f24b12936b5e8a87130b41e4526869d13095af62b2869313095aee26d85450a095ae69548970a5331c0494c51b1803a009cb5582c49f1b1f6c8d84f4d9e9a3e32b5bd28f14c1294e2d7928f14a54ffe4c6967f13114a662e484332b2d295e52b869d132545fe2b28a8d951a1a644c24ab78b8615b48984aab8ada4d32521c56514721a2c5214a158aca28243458a14954f15947cb92a9123b24744c48699154d247694c8565923a159252cc561024e4b7a48ec5c9123a021403f84a321b6129c2138aab0dfa29643468ab6a0f3021403f842909453f7637e93fe8acb15943208a91810a020c7384565923a159454885bf24b12a465598a9d0186030405f8a910bfe41e43938a6d0ba61de404280810dfa45fc4b796b7143606241dc8fdd0d7e541ab5bc96f010602047e18189143541e65368a91153a174c06180bf0bfe16d450d9079031225bc8bf86e50dfa1c143808ab713822aac384829f076e1aea8bfc08500fe2a2283cc085010602047e18fe10d8a3f7248ec0c300521a243c49079089615ac48e50798afe1e24344891d874a1eb22b2c0c300521a2448e85650af2112a48ed28f12393f963d98f8f8b761f2a48ec91d138229243ef917f20f22adc3818f8f15553f5e37c89c6923b292450d8fd7123a2aca7ebcfd712de2adc06180c100fe020c04086b9053e1c243938fc71ed606ac1168fe49d1b1ddc7464a4994920f1450d49978e0a423a48ec91d132d463e0428083231d5ad637686e7155659fc5594f9b878a3e6ab59c3c512f15ac61d0895aa2b313842c8491d810659fc555868f1ea62ada0c2c0cf123906060c0818522b15abe38092eaad5b3cbc3278f38ad5709a4ae956a9878a28e2b53c1ab04195a96288843aa0db1c0483656a38e1256aab50c76506d55a7e3808660ad3b1bfc8c553038b9210cc98190caad371a443bf942cad335a6458385b516015a662db85b919e15a5e01684f32d2b3b2cb0885a2ad2734e42db8b12a85b50b471756918d2258dab47c7090d161df43db879729e2595c497568d967e16d45ae568b8b6e16d459c5689ad1216cc2d88b00ad132c142dc8ceead0f5a1c68385b716095a1e2d985af160d27f625584a7081611dc4fe5435a86a16dc2d98d4ead0b109c255568388424fdab40c4850bda168ab3fc083010a390a9ccc70308724e62a22c63f04ba432a6f5d44516b216cc6f5567d8dce3b72b3dc3bf0b6e23d2b3cc6250f921d0ab3bc5630bd61892b3ac6ed112159ce7cb808aace308b42c0566f81e607bc09a52038dda480a89fd13f0ca159b61798270acd746d498756698fee018ab33c1ed2acd599606d95a6acc7567c3a15661864a05d2896c0e12259597ea8284430d6d597637c965b8c821b72b2cc3992349595e18982e6acab095497456538a5e216ab28c4070b364c22b27d5190061593676593410b4556161db9584ac970d14b24c70304c64b9ab23c7030cc559162e484330a29551eaa38030ab3f1314acf533d898a12f475c4c3b86c24cf25b8cb71065230ea107c60f041d) (ReplayFast.packedGroup 6 0x7841414e75ad8a3cb4260844b0a763ca40f0851f09663d0c3398f4101520a0e1bc914b2c6902a614182871e5e215c79a401581523c1c00a844d01723cdc0b88f3d1112113c79c40a9802a0e0c0548f31018e116c229845d1e7a3ce47a08ec926ba19cc28f85351e7e3d0c79494ad01570c040c54015870602a47988015096612c47a18f3f01563c1c73a828923bb19cc7a04ea5ab4e3ce2055c015095e3cec2588f3f01563cf42349652815702a4798801509623cfc0fe8f2906f207dc79681fb23ba0e0c3098ea5249e20bcb8188c10e52135a00ac383269e3c1c05596511e5a02a4798805f03ba0bfc724884d002a3ca40fe8f3f0c1e49fc39482112e0702e406283d907b60d2c79a401581523cc402f83830156077417f919d23aa0de413b80151cf902ae1c180a91e62031c03e807901563cec795840103f207ec7948f3f0316147c290844b08d23cf29a7c38301523cc4b8180790006004479581f91e524d3c7525703870602a479881dd2e063d0414482ff22555c0eb71838301523cc402f81dd018e0c048ce912b23960a04ad380651e5e3ce4019800507f2118c32f844b1c2a147c96f91d30a6a3ca2b28c38301523cc40ee81f503e65944794438381b6037c1c156d787f2128ab6ac2ff1e61594679591dd05fe0de4b2856179182133aa56c4b92dc5451e8a3806a9ceb02a479881dd03fa4b84794458b8f921d32249c0dd01b20e0e79696c51e0d092606c9616815302a4b679704815302a47949703049102a6b6080a8851f117406d84b10539092679681f71e7e1a0c3e88f4281535c14b628f2d015205dc1cd96d70d0619e47a18f4109263cd439783db0e8e2ec2054c2491e523e240544249851e5804799807b018a09f41238249005e008402e80b91c7a02a4b6280731e5a113433c86832daa3d047a18f3d05fa12cc39680df0c2639d4b18428f872e3cda054d6ad1e0e077405c80c51c7a5c2414782911e7e3cbc79b8f3512360e041be837507063ca40548f2d03e60f7c9188f2b23ba0d2c16c88931ea63ccc41383b122c6162c0ca87d11e76160ca568f42ae1307f40fb8f2901523cb2b83c5c30a355c1606296d704f95c0e05496ad8cf23d02b28c0791cf902a6b798f0701ae02a479581fb2bb92516b00807b1e6507fe16c834681530804097817f03fe01e418180c70e0e3c1c71e80a9049208f41228f2f051e1a144a29111096e594479d40a986063c1c25980f700f2077406280a8acd322b40039668aca3477cb285313872e488a529c1ed2dc9124eb6280eb2d5a01cc24980eb00e60c1c3c88f41058a0df41cd834b262638f43418a532e0357747a14a53880a19f42218a5300621dcc3ed84f50bf15ab67a0804b009a5ab4a3d8f391e6e11441cd806f2dff34b41e28ce4adfb12bc1f9847eadf711ac7a056f98e6a57c2b7bc3db04210c2e1858f3300f60c1c79a830f1e86017417780c9018a0384259873110324a0444a91630e2e1b143e88f3b1e7e180c2c1859f1e564774b7b56ab9e861cc425980e105de032428f84432d563ca402e81ed03163cc4185867d1e66490447687170d8a1f4479d8f3f2df247820c5c1ed00ba0de4715919d238647540c54e2b8022004c71556ab888e5aaab7cc51f0a763ca42cf8f2b03ce47742c18135104e458cb7bc3b103294ebe39893ae863f12dc18f56f589665bce3418f42846b08d417c828104e15bc618982012ddf01c407756ed8a763cfa93fc4b124fd11c60258f2f04fe3cd47c48f3701d605ac796817105063d0402f804d1e7219cc7a183011e52078479e80df08e2113c30984b31e76216c28f84cf2ad322ec45b91852ad111c6257807d01be11c479c86731e8619e4798805f06023cdc0b881591e7a3ca4309844f03c2426a3e6c7cd1e815bae07580ca947f3cb4b70837500b601840668f3d02fa0e041cd8f3105fe078c4568e8700f6000c7978f33147e0b643948344add3078c17a88acadcb01ec17d919cadc35b94b7396e102ab055479b56e782ba3cdab72c159028a12bc2598f3b1e860214200885b0f221a0c0379548adc33c1c0be83811e625b841448f4109665b8e3398f42adc33c1c1ba80a71e7a116c03587f722ca58d2b6fcf3707023cc28e8c3fd23a15b767c48f28adb70bcc17b8f310cea3d0ab6cc4b31e855b5e11e824706e15b56234853308965b4e05e8072ada3038439a84d4ad9f0e0479b5289a51201ca198c33100e55b36226885aad9712f4b2856c987e63ce4b63c46511114bd603d92f4ad8b05ac79b56c182e23cdab5fc59f21a1275e001801313ad21860fb84c10d0619cc7988f4105e60a1c1628861019603a4783845d2d863cecb6096bead8701f4257912aad83110c0fb84c104561802b5fc4c103ee19cc7a082c510c2032c0748f070d063cc414382f310b614ec97248618ce63d043418f31050e0bcc1868f3300f608dc8d3895d10c22304b5f84af1e763cdc42d853b02d64b9478356bf83ee130422684430c021814b5ec73509ad5ae628f8134a5cb4b9479456b783d23caab59c1e302aa3cb2b55c44b2d5314ecaeec7d11e7d3e260ac8f368cd719c4335485390a63e225cac3c51729560e9d38d64ab0334eca97c3c519e551b69ff8c7f280f0f4466a53ff87920f1463645338a6614ac3b952b1ab022fc4955c3d118094a769dc929d078a26a41e4946ca53b)))) (q (q (ReplayFast.packedGroup 6 0x130479f81011e5212b40f7838301e258d425d8f3b00fa39f2003c02d0f9a112cb1a838310723cfc2978f3d01523c1c42e813708b63cd441690c7072244f43fe8f3100ca001c13b485d805a1f3422588391e7e14bc79e9635026e20b4863913d08b61ff4436885d1e6120e61c1802d0f9a112c278851f02023ca4b1a80f11c7a07bc25891c300f238ac7958f31020e5aa23e6c44d0f9a431c3fe88611e0e20e479883911e6a21b624996292d590e46b7a83909073218478387cd218e1ff4416913d089a58d442e88391e6a029c1c848618f9a20bc46096c508ca11a47968f3d154e3cd41c88fa52db120e6226963510720a247a084631d4920e641c806690bb0a149a78839800e09ba09bc1011e5203c428f81368f9b040479480f103da04ca25cc28913ae25221c8c1011e520174b1a84b9060e0c147988f3303da01ec1c88383233912e60808f292c6a03c401280151c7a032cb7580cd01da3c1c79681e1026639f4863807900061ff47958065020e042422e912a863f01ec0808f292c6a03c40f6831f1e6a12e479887cd2dea39f23e6c30700564a9225cc58d02023ca41bc8237063e3cd40f6807b00ba58d4012839110da467415487131e860c247d28f070ce63d04b679148863f040479481ed00f60174b1a84b91e760c7c7988379072212bc8ce458d8982130cb80431f9c7a0c7c7958585820e0424b5444b9863e3cac08481071c7a1f3418f8f2b02023ca40f6807b00ba58d4078823706f20e44436888f233a0aa493083d70d720c74b5f88af1e7e21742f290c7026d0e468ea874a863f040479481ed05360174078817f097206542c1886f1e6208dc18f8f3b21a21ae41c8858d050e477441c431f81e2040479481ed09720654b1a807b0b0621bc79883790b0a3cfc02e831f0e963d0c42e8861255e3b04796486fac6a040479481ed00ba0a6c437924111da1a0c7a1867d0cf247847a08f3b0e5e1b1438b486f8d0620e67a184b72b8a3cea25cc1011e5207b403d805d2c6a20dc72484b92dea3cc225cc839054e457c41a91d5046e0de449e826f063a22d2080c10125f63d0a080c86f020a040c71e84b91e6a0c141838f331e62040442c91a71f123c1c144912ba18a3d02080c1011e5621bc25c8f35060a3ccc1d883071e6208dcb5b80c92c6a03c401691a922c60aa40ca86b90d8a160c9848f3a897304140818e3d09721f36b548f30897321bc05d801f09720a1414387cd1e0d12e624996b710de040479580792c6a44ac79f84b9246e3c1cb628f2d00be124c90b87ef017649dc79789350e5e5bec09d5237ad6e017c0808f2b00f258d490b913d2cd248da895c4b300be124cb5b81011e5601e4b1a92170fde44ac78396c51e5a1cc449a512bad6e040479580792c6a21bc064802d0a76112c226912aad6f0404b5b46d58daa5af2b67c015050e0a2479a96eb1e0d5af698496b38b7e1692437c86f25f704140818e3d1d2d21be1c18f4325f63cc402f81012d661d843c7886f09663d0c79581e900f258d40158e49106e21343e88f3f2d7a12f499e86e30df20abab5ec1e901e2009400a80cb0c0618042c186050456065479683c5042121be0808f2b03d24bec798805f00f258d4078802d00560adc7998237076221bc49e82a91e6e0ae436281591e763c1c2598e4925ea20dc14281951e6a160c98483a12ae55ace7a181011e5607a497d8f3100be01e408281032c6a03c4016802b1c7a1dcc32082b71e6608dc1d8886f05521b1479d84b31c9220dc0ca8583216a5772437c0792c6a03c443791a9106e4a040ca84b70b06434479d52fbad9e4beab54c67d0d0a1dcab1ad6d506065bca97dc02b04f9143e40088c112750f0e0f2927e85c31c1c118802f004238f432292fb06ea0d7ca1e879104f214e43438f310f9e0c0413b8f0722ca1fdc1c195a707863ce4797865f08c610ec225885b0a1e032405e84a70e7e0b8297dc02b002a3a3eb548148846b1914383802f0056008400a8e3d07064bec79481491d1e11243c78443248a42ec88895611e663cbc79887cf1e0e58d411a52fb89660e0c32287071c7a01740f692fb1e620c1c12286790d0a46047998f4100f60bf43969217115a23b445b87170d8a3cec8f084ed2d9a134297dc1ed070608c4013801506024bec03d807d1e663cec182823f09763cbcb758f07050209c4b1ad1650fee0f0a97dc30100ba12cc1c1823125f558660f6805d070658d4b2887f7239645d409980112c3159461c1806508ba5ab2b1ac1ed00ba0e0c001800502664614b0cc6831e8656ee25983032339558e79b94ad83da5acc794534f850a56ea927c3db2c312a9e79c8613249e11ac3398f071e8600ec3988aa6a49f113430983832d7a3d028a5c4af099d3e96261801506125bac00e82c50f9e3d02475c2f301ba0784119827110b2217489e88a511d6452c79f84b11f4a183c97a807d1e663cec36b885b21a2147c2c185e8a297130c297935d089619cc79c83f1082e3d0273ac0d700c902ae17e9562815302a420096d681531304b628f2d0896147c297853b1e7a3ca40548f310d0619e47a18f41058a0a0c25980aa8507005417782f7229502ae0f0805d0706184c39684592ad21352054c4c1089614ec794851f1cea0e0c0548f410ce602ac7a140a9ad8a3cb40548282a2975bac79a42838982112c28f853b1e52) (q (ReplayFast.packedGroup 6 0xa047a08f2f1e6e057479e845b0c2639d4ad3855500663ce427c80ad8cbe3852055c069002a03340548f071c4e14d479e4015adce3cf4003801502925b841ba8069019a02a4783845b015a3d0c0558f3501da3cb40be83811e620bfc0f1867309723d020ffc5490a9e34d2056c0ad02ab02ac79a40ad81523c1c79e845b000e00540a48069019a02dc71e80ed1e5a05f4309838506fe28fc20287f705c200c40198064815702a4034831302aa03ba034c26f00d2130422f406984de08d405680ab03fe3cc417980a91e0e0a14003801502920dd403487f722ca09d2034c0ad01523c1c05581ff1e620a14249806900d63ce4226827187f2112a056c26f03da07c4056426f84e202ac0ff8f3105e602a47838285092600541468f3301060a0c79c803b08a601a414e87f70ffe01f400991650fde3cec13784bb01960c347a183c9238d0a0e1468f33010609c405581ff1e620bcc0548f07050a124c02d801507f20a0c8ce807d1e7612ec065830d2d565b344eb4283851a3ccc04180ab002a0a0c2c680cb08960c34b55428d84e202ac0ff8f3105e602a4783828509264bd2141c0a91e0e02ac0ff8f31089a1f32034c03b08a601a2138c0ab03fe3cc417980a91e0e0a142498391000e0054b7081490a7620b20ffc67904e207fc1878f4301561cc418980a91e0e3d043a3829108ba2ef2138c1ff000e0054221827b02923ca40f6830a846b07b479441ff802a19e47a082c5019602a47838f4108ba02ac39a829106261a0c2208747177902ae79a82351e8202ac33c8f3081573cd400a80ab03fe12cc2578f431e760c2404280ca83ff3cdc79a82351e8207fc7a183a104e107fe0ff8f3305f20e0c0548f0700b6558c03d919d23aa1d2c1ba8007002a0de47478f28815707fc799823705f202a478383831e6a016c06484ad098212ec2618f3f1e763d0c0f886c500f6206490b889522be1c5c055872905720d1a0ffc0a91e0e0a3479b82811e5e0e0c79a82351e82016c00a912303fe0a0c9a284c10976130c39483df1e723cfc79d8f431e5a114c03e830107850a361c18f35002a0aa4891828d095a130425d84c31e5e3cfc79d8f43046601f418081f112b90aa679b83831e6a08d47a080a91e0e016c00a8f3300f60be48d391d5227a115c15480cb095a130490b845f83e23cfa154cf33010a0aa479d44579e6601ec1c180a91e0e016c1848f43295a56ea154c66d0ce61b8c7a186c513190a3679a82351e8202a47838015224607fc9a284bb0e523ce479d82878076114c70e41ff860a07fa141c305257d09c639d9512846b0b140548f07002a09c411a82891e624a8c7a184c12bb908d61388f4301523c1c00a82351e620a0c8918f33070601ec8d391d522ca1fdc03580a91e0e115c22f8f391e7a4d74259921b1e7d08d61388f43058a005495184ad000e11141438033218609e411a428781523c1c22e872d070647ac0344283860202a47838383098212ec79f8f3b08ba07c4b614271858a00540d2c3091de102b6b768f28815309c479980ad1e863e9479a84711e821a0c79882870cfe069416296c51e5a001c71e8f891e525bc479b82831e5e23ac79e861301510a0e025823f00620d8c2024271815a3d0c7d28f3508e23d043418f31050e0bcc0d284932d8a3cb47c48f2903c220e497a41a5815a3d0c7d28f35098611c47a082c52d8a3cb400a80cb05de0c3c1868f311e660a1c11b827123aa220c0c5c735126902b605680bd0976110444484a2815b11c47a082c5000e38f4056818b1e6a0a1c1468f311e5e3cdc025823d0062100c1b196a8831711c47a082c505065b14796801501d6448c9518f331e6201ec11b8f8900be3ca40f1837904ee0e0c8ea95ba815b11c47a082c5002a02b4798818b1e6a03ac951418bad8a3cb40f183db096611c47a0872f06261c1c3a38991131e44b2056d5dd2d8a3cb40f184711e820b1414196c51e5a02b479a84930e5e24d402f84711e820b14003888311024754768827124723cec1188f2f0802012c01840ad88e23d041628283002a03ac8918f33015a0de4b6e40ada34e216470c80eb015a469c42c91a9046e0f14154871307064bd2056c007002a069479591190b06167c79d84b72d921202054c0ad2d8a3cb40f082f300be11c47a087350926116493f8f3f01521194553960f117d02b617984711e8202b4009818b1e7a1164b6888bb23aa09c20c5c07d1e7602b4179849308d2062a238d6e3096611c479a96db07063e24794846b0cf23cc4436807d1e76062e42d851f031521b6235886d070612cc7c48f2900ba11c479a96db2d8a3cb40f087310c1e1fc2238cf371d4e3ce407596c51e5a11ac03981711e7a184c22780a90cf2189c238486d81523cfa238cbb908e23cc2430c4bf06125baa42ecf3707030dd41c096191e51019e01c80cd1cea019c796828b01da3cd23e6c28509262a021c8cf2903da4b9218fc63b0ccd04060f196f6800f001c0808f290722217478387cd000e0dd40808f2900ba00ac3418679246a58047a18f411e6a3ccc3978493052207b418f924107821fbcb05485d800e0dd40808f2900565b1479681e106f23cc442e827d08860c2a42ec101005a007c0548073017a112c86484f12d8214f241cc071015220b62588f3e8f9b001c0808f292dea0e461bc8f30826f1cd48f54007800e) (ReplayFast.packedGroup 6 0x58a296bc76d25ad44562b69114a43f0a1490f4e1d8fba38723d6c39f0f594ec638290eea1f70b7487d433181d60cc2430c08510c14e962e494daa72316ecb404e918dfa3a429c5c7b12c0d4dee0679614a6e700d4b19534f897e4dca87bc6fd21ed3be62de8ef89503070c5404e6d8dea39b29a2c6f32c714c3603b960ca5f713949d8513583f244d297bc7bf1fb94bd6374950ca5cb1de49e052e18dfe563247fc6e911fd4b6e3c493a4a5af13cca3f52d18b7e4fda72cc7b31cb14afe37995889d17171474552a58b7e4dea94ac5b125290d7e1af943ca1ef1f5487b4d7b9af617646c352a390b6129a93fc4bb10b614acb5490c52ac1115e2cf8456a1ff015487f527b81a25a9a16fc1e72c4902ae16f80aa84df1714137862ea3530abc4a291a90192558293bc30d0dae3bba930c5c50e0210a4250525d8fb65042895c7d92255496e0938390a26315d489852438b1e11dc78651038aee440a91cc6fb0d621d3286bd0d725f1204611f962e89c7136c3bf854f0b6a1e6ca188929124e231446696bb25961494271804303c2044406f881f102148de356895aa46b1c1c98c521b869e2482821c7792085485e2b890f2a42b16cc0c4948ca3eb47d43cc50e18b8e43827e8c4dd1fa2164408594baa413216c2c451fb8dde47be3ba9390a3d70ef448f51dd8fb6171431551d1886650a28e6c6ad289538963d984e728423892212c7dd0849471e3779474a3871b9ca78425784fe08cc165803f04ad46a632082b4a34f1ba43788c24a3270e5caf68123220d460e3bb87791ae50ade3208645056d459631d821322bf10a48aa5149acc61d328a1c0572d4944f635786fb0cc544b61cc8e84a2570e8c885c36b0eca1eaa873d2150a09407e47188dd127e23bc0da8614a0070d64a504ffd8b6e2b5a7d2c11f02f90c7e37a831e9f370d444904f8984a248727b9c4ed21093da61288e849eb7441c7a1d38b1d093d061e28c089e7f010420a960901213cf62b59262843b08743434f3b8a924be279cc1fd0c013cde3ee88be9e6b136c3bf927a9e6707841064f31885251ea797cf9b028e47ea796cf2d15a60ed45684f2d87760edc57e4f2b877e0ef46104f29877e0ee460b4f07880a112a779c02b005e41b421d4ef180a63912768d5c3239a39d2760ce2d2286387a752c0f510393a3e25a91ee9d0f03fc9ea4e798be2189a71ec7db074208b49684e2b86b2389eac594de9c3b1bfc96b4c799dfe098c1c04bb987723bcc8854aa781f6067a540c0fb03e6067a1c3c2630f920e1c8c1837094a313d42799090947f1f6c45f49d7aa7e556c3b9498d98ce31e24aec6e1092e0baa4a4c6f725b5251601782af056a0c34997493d8a9e224249ac649050523b6015801f04d123ae1dc8edc8d771ba435d48bf8f62464a457c69921d20ca492e47ad8afe1e343d648958fba1bfc19e874c91071a64874925b05291c6e38e871a910354fc1b8486f886a4c9a436c6f70e323f7442ec7c7095520e6afe95d286df0d641cb812306dd20b609483708f9b0e5c742472f8062045c483471786b24c322c6d02507623f52296c3590c725284a3c45138b8618ba25cc22b0c59124e1de83b5160912062dc8b2688e3021425e9208815302a47b98f5b05763da222fcdd11bd9115e0fd94ae884b0cf41f443918ac2439a1c3c4250872144ca9a438586ba046c8ab4383884e58b21c0c7030ccd0dfe38395bc86f3207c089430b8d6e55f2170c6ab2b610aa620595a0853b102c8a8428daa2e0fba144c3bb1cad0a0e2468e7085030984096837084eb5a342dc85b71b7909be3e284a084db1de4a8342358e0a549a10ec76f0ec20e2a0aec4b103e222b20aac3471e060d0a055c0e7247e17349218f03068d02a6054901f0586400a054c2cb057e3ff2034c7c703b5019e06f8e788073128c38290d10b7e12aa00ac48700271bdc75c4007ac6a004c05880071e5201a406680bd017602dc0548f0709663d0cb7a8f3125c25b3c8ee4013800e3ca403480cd01523c1c02d81ed00263cd401c8f3106f24b841448e871e820054797403980263cd403380a91e0e488c797803900d2001c79481ed019a016cb008f332dca472cb28401380ce02a4783801305160a140aa8f2f047a3cc2009c069019a02a478380071e5207b400992e11e61004e03380a91e0e004c01c8f2f047a01a4031c0bb04f9004e0038f2903da02a4783805b00d203348b88067000e3ca403480bb00f6000c0098f3301563cbc11f815500c61fdc8b292f712363cc20aac069017602a4783828504fa3cc2031c069019a02a40318f068157019c0038f2901523c1c14580ab1e620de44b940ab928a019e0338f3101522174783406786ea001c79481ed00d203340548f0700b64b847438289050a3cbc7a08f35002b087403480071e5203340548f0700f600447998133268a431c79c87fd2b4d001e00a8145002a001c798878f00cd001e034815501da3cb400a853b1e7e079425885351e7a184c0548f0708b64d2c00380cd00b6110c5dc8c8d14a209b4456406780d2005405d8e3d0a724602003c155002a38f40558f310f1e001c79e852d222248d405596de800f005403480a91e0e05540558f310f1e1fdc06680b7000e38f422d80672b4e3cbc79c9223047a0e1c8e840ab91a21fdc034815501da3cb400a851f019a02a478380ab0512))) (q (q (ReplayFast.packedGroup 6 0x3e7c28c815b02da14bc7d48fed209607bc1ed8e4c8a333e7c81e9137208e13fc5b88c1a87db40f482790311f3e475c823437d8232091c22586832ab60c94b00867d0d0a26e4888427d8ad6429a123c0c9017a4a220acc14f02ca05643b88370848b21fc9fb417182e253e46cc8d970d3a2f9a0b8c1711b3e58ac5f64171a69236643478bbe82b3056493a960106fa5aa20acc165023205c428c824500420c940b5867d0d0a1a0c0a7867928f605643e087c50f925aa43d381db06fa0cc413e82e507da0314064844b1d56091cabd91e11d224ac405496332771091e17287c50f4e13c437e8f591e9a2b8c5698f4b15a9056608c8171064a056433e86830dba091c42d90d112861664255502987a22b3a278d3b5079234aa123c3250232128a122c073016e02f42258245005613c403183612ab65aa2122c11900e602f405b83250062091c1229029206a1eccb5450358cfa1a0c8f080892d5140a6122844b0cfa1a0c4dcc4ed23c2128a08cc679029e013423283f9023201cc05e816502e240a4225411987f2119402689b9023209e403980b71eab04f40184119829e19e4026846507f226e47d08119089605340ad80c70292040cb0985170f865aa208cc4650662013433c814f0892046275ad04b0fa2413a4dcc4651d6a0cc40268679029e5b4c08cc3f91f421a14341844b09ca158481481192c7a44440188f6f010601fc162918f05ca02a47aa89b8a0534b7c7d0d17f08753ad6026846500e60fe43c8804d016e0d841c6414f847a012c0a780631d6a5ab27a5d6c1206e1a6c34b8acc9d6b012c0a7823d2d56018a441c07700fa3d2a187c08120ee5a34553414f829e04bcb56804b061e08f408b827d018210fc0184681a9d2189a187c68107421a04989830f11060e949dc48af863a0ca462f45858eee1de46e1430f8d0219e402593c5031a11a41c195eb047a161421f84430d061194382830f02d6053c128826b0e8e571400984a309424df403f85bf00620e5c078827d0bf20bbc1e488ae96fb0ef444248af8efa04bc7d0879520522df445782f9276e40d25becb7d2c123ad2814c0e120520be41949608a05340a481a84b11cf9571611e868300961a0433e868506c6053c09780852d1a5714b569600a48f12bc267924701255b0e03d807700fa3d8a2c2c44101021612b60c32906462ae2b17c6ff26d557ae2e284650cfa1a1411e86830d020d8c0b5804b0c5e1f144ce818d214601fc16e968d23c209baaa3c56d16ff170c28e4883829e04bcb56430f829e04bcb56830e8fdb418c28d430f847a19e4128826b00c2488c13e830f08861d1ca338b7f11061fb294ed4952a8d1a0611e804b06da0d6413e80c11f55053e11e804b0d0205340ac836d02060d6413e814f2bda031422381488d0308f402596ad04fa0304340816b02be0db47d5c43f2a7d1a0611e84652d5a488cb28804b04fa030422195eb0192031434084690d0a19f421f953f2ab65a34b17860302ee18b41d2929d1f555ade03f808509451a06187891b0d025a5ab56c7912d2d3eb6a3a85189f573eb43e88faaad57053448356a789c234dab52c1a726cd5a5e1cb835907195a4e042958b23255a363d9968cabd7418caf5568d8ee613d627a84f300615a062a78bc8ab17101cac54585887e556c21f8585006159a638290a2acc715142a78bceaca30e841f3502980f601f48144b7b97da2dec1918bb2a9eb358ca7a8d6aac8712cc39884d48d9718bc0fb862485771e64494913923ea0aec3655639845603ba17cd06b1c0e379c2a08dc8854b37fc2ec8dde846f08dc17c82a4ac6b1be432482ad0db9451e8a381349f4307b40f481e31f4148ce3ba9232aa0b038422896f8a15b42b4a82535f81064d7a51dc079147549e629082de8523036414892791d7558cea7c946c80c7018c039562f8092593ab14c4ed0a7958961df8c08a75f12cc9d74e81818a02e40fa8e812299586691f83729c6f044440f8e36a4cf499c0e95615a94216fca08953eac1b106c9685267a4ce44d2b05c07b05e24672b04cb89171e153c5c154ef8f921f14a7742658e061ac413295910861581e0fd84bd223600b498555fd8eca1dbc343532b894e4cac250424f855a093aaeec48d002556c62ba8382ab4f15d48cc55a18eee1bb4aea558d83f6453aac4c6ed23d5544ea898928ab0b1c647ee4d87965216cc6c355638a9e4bbaa9ac0e9027522ce35392e68d7b0bf435e88b284e7035413955279632153c589426584ca1982a8fc2ab0dbd50e637491ee9a5b50e4349869d1a5950e6a1c8baca03b2bf42d98cd09f971c9475c42659dfe09943344eb59f960ec480e40ad80b202b2442d51f1d690cb606e832d110a0842a8fc3c507a22ba2a8bc4e5235909ce2578272aa272314977550d91160ecaa83c0d1012553c6a6f83c52d313fa639a872d1fd1537eb4985b90b6a2c62a6dcdb70dd236e29d6d3ad1ab552ee2f5925c998b33043748cc4a95f358c3748d66a95b1b643b942ff85fe0bec80351a389da468c758894296571a2c34b8ce507722caaa50c107034552361ad94828a4713842f08522a90715d42b0844b018651d422580c30ee251fe437953ea8eb04640928030987704f461d527b83be49eaa25c6ef2905502e2a1940aa87b077ca8f540f8f06503aa08c4892d2d4fde3759584a7ab01ecb2153c181b2) (ReplayFast.packedGroup 6 0xedc72b4d7ba72606c46bd878107a2089c2e387dd19ca4c7c6038b93282e42f26bdd393044e171c0d887dd191e1df498f8bf31702505c45f8c909adf35ec2e985e11af930ae0509282965f1ecc73049018fc2423a3c2d6012af9172e05085ca836306c46cc9392851b1f7c8cf41b1aab205c4146890103621e145978d8903620a344808785165e15141e8853f276a32242dd8b28965f14fc66e954d0a8a16ec66f8b298bd6468a3c2c7851ade36243ce892907a2324c93a8aea8f0b339466e8ce915fe1bb42dc92cc851b05c40d885c1051a14fc9c98221023e0e840ed832502f90a3614681b112024e4c6b7878507a2324a3c2cd890dda4b342da83d10f66323411387df2ba2384c648428d920206c46728cdd19d2520c5978c630f0a1bb43d988910b6a338c1469392920324045948ceb07722cc2594c9011652240461581b107a225c43dd87b919ca33746748aff2d560efc3ce8c07125224bc3829161081643646738c2f8e124f82480c90119d60edc61783b51a6630b6110944c920305c40d88901076a30b48c183d107425b028c1c53f2a122cac6954d978742421a616cd6f185a36261e88c86985b1e7449488f9076e1eec3dc916108160f445f980a1175e2c44648490199ca33744808b2f8a7e1514aa68cdf1657088c2f58626920333a43dd87b90f3a24a447c916108164364673923d1622301a146c2270fbe57447098ce6836355640b881b1051a120459583d127260a340d8965712012cae6728ce90dda47ba480c48112021e041e88ce52cea33a20d8c28d03622ca6a418b2b07722cba0d8c28d272606c4b5583b916464e247df8b2883630a3461583d1051a30ac3c08797125223149c98cdd15fe3384977810b03620e841b694a10d6e3f52615cc6307722baa146c171051a5562478c7070536477a146d243272623c41d0828c9203324c6478c2d1b2d23c68c193bd0f021e5c47883d119ba33a44808ce091e324a446e88c51ae636242d884dd25de4c8c966810b081623c461553bda306324c6478c2d27790a3629f8221023e54940be817710ae44d414656c1a10e4ed2921d2432ab1555e128810b2289490e9c992211252555c921965707a25aae7df954cacaf3efc9da5243acae0f4446e88c50f761ee466e8ce919c2458426e92ef0816042c2e688f1180e48f467387b10dee3b5467185d3248523c62e688f0acaf237446287bb0f72321c6318c8b22c20edc26e92ef0b9a102c5f9810b11e1555e6728d6f87a2323a240c4811ade2c8a6cbc6ed259930b664385b1191530ae6168c2b1b2d2c965928b229adf16e42d98d6e8e4b1c8c39280caa727555c9c956338b8e088c75b81d5064a44d40ba5245a48a0ad2314c7770c5158ae2db92329dc306247705613872e53daafac29f283d57ae64685af1915571647b8905283d290e0938a42ab1f049c50a54f7824e441a437c86f0061425e57585b31915332e28d911109d613a4130909692e325c4a7b8ccaaab757d41b6826104b61dc49d295eca13f02ec84f45cb8b9645a428b84eb2a59550e073834aa6b34d6466583bb180d3d361b18f4ca907520c6754b25966215145924c198efe48ca588c29d1c5d25564aa8b11077e3062616c6f10dda30b29fbc31d27ed53e61db8edca9ef0ed41dc8b10a96f0a7c8e354aba7622fcaa26c11f238942f645f8ce6a16b0d64783501faa9a33aa478c0a11d5e076423b944c8ba34cac0518023216912062d88480835b174480f92ef11e2230c0d690bca03f06c480f9476848b0914974548399ca1a2c67454498e0a028417553e18fe61bb4b2b8736a76f0a7c48849018b624ef2122c24512014e5e01594aaa6b30edc1da8c18869355fc07383489c2716fc709437f85360dfa9a4c6f721dd4b860939168a227108488944858252550a19fc0a120ee0cdc19f85cd238a07641238235090e1214970802b2b1d3e760768f9ca6271f6c3a152df84f253da944c4db208516ae13187030b5546de3ef91b6a4eb1bb47c951e18e021b1a8ebc7d1202544468888370a31f04ac77b8771260145fe37e8f02a2b70ee47c945bd8b7a456a89bc7c70e9144463b8851aa2071be43e550d78a92435a878c781246541de050870505d93c4e2dc8f129fa316c47e849538256254c980504f8b7256ba81cc5c326b140d637494b69e271514965428b85163c4a7acc12713a5399e1038e669c9b0edc1dc8ae49b3339347ac90f106ba1dc46cc8127228a0e842e4851b00b200c4a118e9e9c9b3d64878835d0ee23664093914504c239327acce3121e2366401494829c6343c43b881271c613d3602c8e9e9e971b6c370830d2c3d39369d280309b330d6c8784c3f90b64222618c78d22052dc62e5851c969b18fc11e8662866330c461f8545186905668c694b280c705641988062939f012403946838ace273a198c6790d061d1c1988ad5829e3a124dccb4d0bc22d0a4a1c72d0e6a40e233ed1e90b8a16222ccc6c520591466a248e0b27c2383a123c081272d018e031814f048e112c05e83ed86de01ca1bec58105cb35c48234247ab9a018a054cf7b03663fb2031c32502b21a0c0a781190cf251ec198960105ca091c225827d02e202a4031837d07ce0a8c0af851d07d90df60b683e680c70cc412383250cf2053cb00811928f60564225827d02e202a4172837d00c600cc02490311ef6)) (q (ReplayFast.packedGroup 6 0x5c4c44a8fef0fbe2de45cf83b729f216c45ed870121dd53e6b89827b0d2e1a7444a8b8d0f021a24b8b85511db93fbe34b869d2e263fbc34488952e261a7434b97170aa209ec5bc8b8d173e1e04a7c57198d1251ec162836b06e6015c95957178dca418497355218b9e5482b8acd5d19760f0468a571384f65c3eb878e7b0d3a4e4ab88c5b90b6a2b1ab87c895058a1bec34487dd0e861c7c1d096faae1b0e84af6540d8b725032765c4f503363b2a55cc3b9076e2ae2b85c54b0aa23692b84c3b507763042b82d7051a5b0f246964b8187922e02b82c27b17161a7464756fb8fba5bec1f4570384f62e043488b8a912b09ec3ca81b10d3a1a4444a83d117155c06223953eadf70fac10c8338adf3058c0b483eaadef108cb4f56f58132129ab79c10507195bc613c838aaddb087c0ed56e788665a7a52bc5b714ad5b968318514adc7102cad756e18e063b52b40d68117c15b5e31e96d6acc7031405c83469fdf2f842da8bc89fbf41ac34c8efdacc63bf2315cba30d3234c213dc27b0c720b1434487012d3e4b9c21196da87cb0f94315451ba8ea146a7bfcf7f1fbe06ac7f7545b885a516a0a0c39b02820e22b6fcced0a9233c20ffc1ff1a8a151469c53efa7de2cdab6ecd990b015b6e12f9192adb31764ace52a5a54a1802b6bc63f28e95b561dd83bd15bd5b0661183b719a95aae1fd94749e5b3cb4b2b83b9077e3012b3cc02f004609a2a19d4331bd159d61ca95d32bb257ae1f595ff2887052c1c44b938f2257aa44ad6751725144e2b8822d0a251cbea218d9084f71e4413d86890e5e2254af5c359072a574caff838aab5b0e54212524986b24922a52c0b9294935fe1de8b0284f709ec1cb83590f220e2c13c843f1afd5396ad6894aa83b102c965483390660e2a92ac42b013e128a85ac7c709413d0ea728db69dfb2f042a48bc49b47368c96e4ad58776303a1c7cf4306d909ee1ac827b024e495213dd5eb04f60e3c56a872f0f221c7c85a4ad5abd609ec56a838f8f6617e41c74ad586b21e4456a8279080a35fe162919295ab0d643c882c50d121a1c202864523250e3e3ca85811afe1eccb608efc84f70e3c13d85cf0e0e1cbc839853f2b9509ee39787db06b257ac3c886892d5609eca0e885b01123c1a1c7c3590f220e3c1cb836d0b1705441c6438f8e5e0d643c882c50d12162cb3c871f0e42032c1cb814104360e3c56a817aacf359e439756d387f2514ab67c5c92d92145c28a842128e95b262e484e920c651d421a851cad8b22240ba541d8fb65072b60cd6f0d3a1a449f18bde8c871a1c2608642abd317646204ef189423bc42534d7fabd25b043498d739afe15146b956c1976e15145da56798fb61a24b3c56ababfa1a1c3b38f070192507605e941caceb1a445cd5657877a3cb2af5c447058a1c5c13c9192a69712140ed458b8fb64d2c2c58624abd31a743488551178d572e3ed82c50d12572aae8d0e50c5d572e37e925d229232529f0c6fd0e851cbeae693e10f2a05c492187950e5e52ae34594ab29e9556607d81a2a84f131418480caa7c31e540b893e10e5e1a4c3458be117a6509c5e49517824e56c2a13d4270e5d52ae349868b29070f145cf54278a921dfc2db86930d161dd43cd904f12521934aea8b9ea7c31cbc349868b26c22b2a9dec3952bd14eae2ec84e2a4eb106c250472f8e5e49d29b8c7df07d549d69b89274a713042c4835371a7121cbe397879502e2490e3ef822d1d15460e2dd862ea2c31e441c54f018b7216c45a7421d8f220c2410e472fa6c21cba52bc5d90eea295a715c4f51c55295eae5873311e91cbe8b08a5723063c0462a92752ba6096c16288390f2a05c421f872e9e03295c85e91831a360ee42db92432bb2042c9bb8f010a7e38c46e05183a17a16dc34c918317360ee49b895cd17a136262ec854920e5295e6c491611b32295c9374ee1878a2c6a52bc3590f621e443208a570ee6139c7704d89a77a36248b093ab0d3257640858b77178e2e6c1db86ef1e014eae6e0854f1e0a5764494810b118a558c9d5915d1be536269de91610f620b141ac95d31072576485e825b0f2219046c4968d1dc14ef693a93898d324c7e5d69283878a2e6a93acd1b24870f146b14ee1a4861a645cd8bd11dc22f62921cd1b1bbe3b846f9523dad1616e45ab51a386b2241c1cb919f92820daa8c1c6990dce2f928b0cdff0d322f7a85ecb610d322b2280fcdc10d322f1a575cc7515d6321c709c3bd1f253626743942689df13bca714d7b881609448c74c6384c200c2603d55903634e4c6cc81b095ff1574a8b41b198c606c49c98aff07a2301a672c7b30b763b52603c53f1af6407a57fcc6307a206c4646939318c62bfc782893111e624a446e88c50fba339466e85b91916301c37f8e3d19c643bc670929522f206a49774c8b877e395a57fc3d115fd318e0d89393191a323c6cc877d15d6318c3ee8c870b7236249da8c8b11d61bc4a554d8995d6321c2dc877d18c61f746c488eb0dd21bc46488bf30b8a1ec49794d898a7e35ee1168c958fb617143174c8da726366464a4c8b991a3c1449389471252322caf596411afa1c1c9ca8bf2992b32541e881b1272632543c08ce504421f7498f8c071726505c67385cd117d0b9e37482e6992b35ec9c981b1191e318c6438c95191a3c142da89291afa2fcc110931e9afb) (ReplayFast.packedGroup 6 0x1dbc14043078ee22ae210ec307043906c63ca81b0ac6f0384b2145238f06148a779c0271de510263b68408a5bf16ecb1b420f81be083a836d68520d91a4695c8690a1c31f7c87045138fbe144a4e5c3d92cad1a0e3d889ca8c8b191496f45f38be61a0aa08c5bf28215a1631e96f6910701e444145858eea16129d2c4e927494f662da93d8830301e40c0527f880249fa8d4c87b235145c602d9170a3b3016c8ec493d8b6a24f2ab4c05d2ad14ebe17b93aead071724b424ef380423bca36ac0dd2dd1019e0f280668813102436a56378f8a5a0ab12c54b2d3553f62df964c841f07941074387a5520e1a63cd2a918f139ce7398128998b331437686e7197d3abea2494fd1d5d4fbe9f7854f0a922cca7d9cfb3077258927d9cb01076e2b5a570cae1077e0edc5854ae198260ee45704d7f9f6635fcad949cd8f7658dc3aa89ccae3b5c7460d83b719995c761dd83b518113cae57483bf17e12c667958b18ad4f30741df8b14ab2718ccac9568198c20ee4574562396320ee466955b39f66333aac9c4db2b6640d2612d593184a0edc66b559387760ed460952fb98360efc5894217842e075294fd221185e24ba4a9c89121e2416220ec41d25811fa6272929f25f60474a7142a98552254a27dc7750c66480427d87e8a9eb32ec2da8c9ea95f1ecc94884ed29c551fe6dc85b7167550be1288369285e19626d0cb330b663682a20c5b324654c062d785b7169d326664c85b90b622bc264ccc990b662bb297ccb1b0b6e35628c7caf50b6632ba85ecb1b0b663542835cc9d0b6a32da647cacf0b6e2fea55cc35b28ea51fa555cd351f262c524edcbf51f262b3a217d6a71a691076217841d28ea418c555495792ae16dc4ed462b95722af41df8b6c8baf5c74a2085d72e5a323c2ebc62b04f641ac85e918f260241ac85e86930bae51043ca94f5076a2e7a8c7c6930bae5104b1183b9173d42f683594410bae18ac13d8d1b076a0ee46b1930116c141ae34c868b0bae5104315827b20d64c04b40506b8d321a2c85e83b91735419e5ab83bf189d407e80f8b09077e304280fc3b707722b7a66acc37077e2ce2546ca8d16120ef466a4efb9a8e5aec69d4a8d876a0ee458d45d78c564f1454685d7191f1a64345827b17152a8e384940e951b2a34a8b862a951b5c742eb9441191e2a34647971d0bae1a2ca208aa3203e1a6434585b517bd323eb8e85d70d321a2c7df968095475c743c085d70d321a2cb3e8be48baf51048c7971d0bae2a8ca20862b20d6323c37287b718aa5ce4a5880a11b8252bc8338efb09b6110c97c4c8f8f0252c483594af191e4de2980c11f0742526411091451dba110c02580512b25175e551862b2e3a545c2eb4aa3954651048c7d71d2e592a8e3ca971d154651041e494f4954718ac2bd8e310742421c55146918256463c98082670d215cc65568eed15494be65e986931bbd485627085e124292a8e31593c504f62a8c7df92f90d321a2cb84cb8b2d030f245d652f995463efc97c53799b821a4c5e452f9a8821e54a7a83c92e592a8e31593c515453b761628faa970b1dd448f892b25f23b743c08b8495475cd4a20827b0bae1a643458bdf17ca407c5c5854f2e61175eb9a94412e5a1e04a578edd154651042eb9378a95f41acb40854f0d263702835d7091bfd2a8ea208e090d262faa2ebc62b08865104b96973917ce37fc80f8c550c561134162906b1bbe419c494893112662314479889f237a042c2eb94af0742176e8a2836d04c23eaa2ebcaa3154a37fc104959d07ba176c2eb83c7064e4ad2b9cd4410d261ba45f557378af6258ab11d62316c15cd6a20862b2e564f14345923cae672bb42a28aeeae631e04b3e572f996e16dc57a572d84f633043498b8c951b1a643458a8d203d5caeb958b3d0b6e36eab95c5b50b722d6ab94cdc10a8a377ab93c77f0f02329ab84c69317c157f60be80f902f550ce13d8c9f0d1632728c0c7710eca4604afe53e3a7c650cab77c54f0a92369ab6ac3a10849099613282632daa045c1b8434184520d04b7756c1ae125b029fdcd590b6a34ea7a1d3fb1e855b563b7835b06ba4556218915496f35b545bc8b1aae4b313c3758dfcae4746841b65721a47e128ab8fc3b719a55c769e2862a82530dac1b981292a7d5c6e2428370ae331214a9f836cae2f4eac6675713ae260eec1da8beeae2731841db8bf0ae232ba42dc8c76a81b503464d85b715d9510631593c528815c16b828bfd0dd22ffab82c6eb0de232fab81d1a728263582a20d70304f639ec349946ca84b5094a205703874218ac3ee8fdd0e3e0b14b7d56e78fba0fa2b24c1232a7d5316a628c370dd636fa91ed68b247a36daa0dc56d233125feb88897f1789496ea0d919921a134b601695ec991f16d476e4b818e0e590244ac5c324b51a4612f90628c5718ac3448b810d222254696827b191e1a4cb8154f98e0a3972348c6890d222e0431546918d222254b824391a8ea0e425c0c6392dcd2de61df8c22912b3664315c689112a5924b89862b16f235dc34c8bb496f318ac34e97130d2e2f22315d71316f253e413d862b17020f246494b818d3209ec5c0862aa9f32254a7c826704be0e8431c82c50d125bdcaf654f987425c6444a4b79ae2609ec34e869716f22ec45c683c1173d3fbe7f783b5077630527f7cc27076e33625bcc6970d3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e6449486330dd2420c12884350eea10e47cd8921069e0dac0b0862d0b9e535c66c44398bae1e6449784db0d2234fa21ac57b0c661dd4996842f12420d3c1b58161192910bea79842e870f05d40378571024e170c28b851d1eb21e0420584e9024e175c9008a39217a10d4b6483872e062de4919438784b622020ffc633227d05d60ff905b00de1e042eb87750f2e24a44988175070e537c21c964312aa48cc375973d15a6306c4d3d04f081650a24aad2fb1632502c4aa443980de1e040ff905b02ea0e1ca6f84391afe5574b3e8d4a92a7102c63c443982ea098c037878103fe175c82d838729be1e5421c89532cfa2c7c69f904f081644c24a9c26329be416c3cb8929118a254c8ab876f237e50741c04953a9be416c3cb8929118a042cb5d91be887355740ba4387824e269c1c385d70872254a4d3d4350b7b10cc2de4387870e1bac4d384f98866432c9d29541264d10e67968387870e4aa41318ab922ae508c21c953e82eb175c3c081ff20b6485c3cb892911f205d46938d47280234d20bac06f242e537c2eb878103fe416c3cb8927119a05d44a986e920da4eb20bac78120b6537c0ba87971252231477d94df09f1485e3c081ff00de44462eb812725c6416c8889216a5c750d42de840b24024be290bc5d712a61ba4a365111824e2a343dc863324024fe420582510b9244420ffd3c503fd46ee1318703116509969548264a2cf3cb491946918e0a30ba0ffc06f0f02175c3ba87991252249c466951703fe537c34888f50dd24eb46a3906da81234ea348cd7f0f02545c0ff94df02ea1e6449488c50d223bee6ac8efb036a176486b4691a9be07fc3c084f98f3224a449387752b2646fa0bac799124e24a43ba8b151636564c589406f8d22171c11187810bae1e5403784f902ea047c94381d513a6084c8e294bd2e7a48cc2d891670333084c0cc8c8d20da197c8dd506d8e020dc49718fd1884654fa646d685212241b24e9c11f0b8e088c0ea92610c5a16462cf81fb233505d62c885c704461e0408f81db010e274ca8482130f2e05d469f89292e7a306c43b949f2e720b4a4e9cba50446047c2e39127282634fcb518c1a89f31e042eb8c8d09f2274ca848797125223e40d8940128d9274e348806f191a047c2e3822303aa05fc3c085d7224e15ec3cc892911f2471431694ef2e06173c1368fd11a8e15144e94fd19c5e4ba4a54840b0b3e1282646c06f0d22171c11187810bae047c0ea817f11c232340ba8b712a121e5c666973912520d44a864b718b8e088c2b88b7128d25b12646c223238a4454ba949cd983653745d2417584464712037c6910b8e088c3c085d70f764a1c3cc8929118a01bc2c889cd278a5424109811f03b60754470832502ea32347e88d4b183a5a8c5d34fd18b8e07543ca82131252237446287bb2596102c89891bb285a17847e851bb8e0206649689090a2cf307c5d496a31aa944c638092e328f532362e3838522ae026c63c87710ed60d6c2058f6f259e140c30d951529e52736a8d85918b8e088c0908571226207545b888e1087251a4aa2406f8f02175c3cc892911ba23e434887bb04461644037811f22ce542464691c5139a5b028b3c6910b8e088c2eb87810f3201bc4938947224e18b42e791670a8a51846a551678b9e1e042eb87991252249c3dd877513a6564c6bdc3d1199d274e8dd8d6280df175c34887bb0f021e6449488f911ba164489c8d3b00de5424b7b971c80df1e043cc892911f24ba412892870b8e088c2bd811f03aa23840ba806f1f560dc22c8c5c70446485c090857113a613640ea8b7102fe102c7178d512a421642348d1672eaa35ec2eb87810d2207fc9ac97570b6a24f4b3e93d90426352a9ecc6e509b6530c109973ca6b35d546bd85d70f021a44bab870104263fbc05093d909b6349c2658d4a9fdf3fbc2659358aeaf349410984cb1a7d5c7eb8f8c20aeab4f146bd542d99a20edc60f5413a552098c1c291570ede0d6c21883809af71a446bd85d70f0207fc3cb89290eea34e46a28d5909b618cc7cd8cd29af7175c3c0869103fe35eca168d3b1a8e24f426d86e52826530e05093d8a85b175c3cb892922721ba4b7b893d183642045b74d7b8bae07fc3cb892712521dd43dd8d7b2d825c74ac98ccf076e30726bdc7b90f2e24a489c942d01421c1469d8d4709b64f62348c6912962416a348c6910bae51b43c08d7a991b1e54646469188661a426bdd4c31af64802ba9c781183634eca0b8ba49b972d0c2d98dcaaea31ac4798532d8f6616ec99655318e02108c96842a9855254c2840c6eb21015d3ea0687db2e7d5d36ba48af8ae972e0c7098abaae832e24ba08abaae930ca48e15735aa7e0daab8ad6a315a52eae54c8ee312d52dbe5d58ba516de2e441db893c9fdf34fc7f797149f3b41dc7ce94489d5f1e5c49488f91c5e102c97482510c661ba489c8eaf184d4f7617593dd05d94fee9fd9734ae8f06041d95745a2a23dbc11a574395a6095455f57418b6e4b32b9fd3b119315cf637586e7184d5cee3f093b0ae2b175c61397150dd624f2b9ccccd053e306ab9ac5d72d8248cab7bc6e928595ba626c9470a85b530c319942d2daf09442058eaea8c7037ca3156a7ad4e2aaab4dc3bd076a2b9ab2bc3bd07762b3ab21cc1d162a3514375967aa197432c94c96d726052ae64fb8c790702) (q (ReplayFast.packedGroup 6 0x5fc9148bef03122fe2285c4f90f2a17c4131810b023e045c0918c7912f6102c21493b50f3a4b3449486e7118a142ca3c8c9e8a4f24f43aa806f0bae149ca1c892096b331f42a78c768a4f1d5403785d7259a1ba4588410f841206ec08781bc821b5aec0868e7d0a4d2c469ff8c7e927b1d5403785d714b2049cad890590f3a4b3449886e92e0a23cc63f8cb7194e05bcb6c8af48eab01bc2eb9713127a1d5463e83b518d51d56588897b0e0a530c3aa8d7b18fe0ed46364b1198ee0ed4632493d94b205bc49e4ab9a78a4ed24e6d45d246525eeb4d968092a7595c795493d80de5a6ca33951722212486a0a8c9c910351fc2da85b916b113e694c84f88f03160480844f9824e13e23a0c5b911091b0e041807f25591a462eb91ee8be7173ca0c406f879201bc1e88cd68687047c2f8410f821e024a0b4c08300fe0baa0b2c3251e2101be1e4806f14b205940b485f32e7a3cb43c085d72466546c2dc83428be7175c3c0806f14b205940b484c729be3cb455c416982d201bc2e6811f0d22159c11181d5165658cc73c9261261217cc01691188d2305940b485cd023e3a4c58c85d12e7a01bc1288a590f02175c5b78799125221dc34886c3127a308466994b71ab91b0e0378a5902ca05a42e8878115aa4f147f74691983634fcb8e9739238d17469e2821282d305940378a5902d23cb4b8187810bae1e649198927280e546c2dc84fb06a22bf2263c5c50ace1bf42e8416982ca01bc2e6811f02d2088c0ea8b2b0be6476c88c88ed294505a60b2970300de29643c085d702d22dbca6e92b082d35c0c9fd416580de296428f87810bae2c440b292a904c617c40858123022e3bfc63c840b084654fc1b5842902c205a43488e79192a18142e287990f1e52bc49489d7118a136426394710a12154424044c7a37e131a348c7810f2a537c695879712522314348951a8be3098c38283710be21dbc94946918216048c08b89530a1517c613192a906e222043b7939a86a716e44e6422b9d565c8a0b2c06f02ca175c115946d0f021e644978867125244e447c8a590e0a1a442e282b90eea18cc6bb969124024ba40d8840b0826103c12884a10be611dc76d829b0d860c4c2f889211f360d4c4bd82fc8be3094404f807f0e0a13746b9957b2c1a2454440422b8ace3254947925d1cc2086c11585f11da6032c39091fe82cb175c037870514b205945b88b1114b2537c7458d630dce1d02745c7810f2a1e644978b1114b2537c38287e1276235cc26e89710a9e30bc6ae4d73985e35525b8c5d70d231e043cc8691125d05962eb806f162205924b8c7750f2e25c4494416594b2537c3c085d70eea1e644948b7102ca501a3a0c7810f3224a43ba8a8d11e905963c0879912522964a6f87750dd24804b4888f5081605942a7962282cb2964a6f86e911ea05944b884dd0e8125c6319921b20691d0658b95d519a1059647c92e904a244e438285bf27624a44a0889710ad212ac250809f08ee2204a9f8edb06d60a6c0b286c30e8211d25b8ca591a761ba48df88f49623173408f8e931622098c58c4b11870a43d408f8b110f021e541c290f505723a2c75386e71ae65cec5b84d738f3224a489c88f91ae53a9e6ae8d630a9e3aba745cd3b1af70a749004b118f020cfc131825b04c2028458894e12e89131e3c08799124e251c5898a25144634fc69286e70e125204263923323ea0f541e985b301c253026bbd201081659a2348c6911a7535ce31992012dae4ba25b8c7051ab22dc46a845d1992a52ec92e822b0ba2120a588c6fd0f3224a45888d591aa234ec5b8c4dd29852c4647c8b108a0f159c2834b2b8ace2caa52aca5504252b56b8f83b515a9274e111811f1d6e075447089d32cc12c963748ec6870b088ca26409b84c60e1404d888107f231e258fc2dd09452c6638094a30ede0d741ad8667084610dc0184ab9a4661bac95842fd9dda52cc76d82fd28f92aae2e181270446540c5b8406f879201ba2e5cde90b662d5a0b7d2b9024e4e941839211238a05bc2e54a3999ba152c67649558f2a2ccc2a58b248d8b36a42a58d768a0f088c64a44b99e3a3c843628f14870f0c9475382ec82eb5c2c6b9406f8f0201bc0ba8387097225542eb87991252141cb9e8a3915563cb47c94aab9a7e306cb518ba494732c7cb8a8abe939b16c458b4507a78a54243c082630e06141c31c8667081654742dc904f1a9635fcb3e45078e06098c95495090f021e6449488c5162a2c4c26d86390cce4e6c211840b0a0e22024aac5710b86049c8714501a5325114b64964489731e044aa8175070e0994a8485d70f2e24a403794290816546c6bd88c51e260d0e1e88afc84cb1bec3ed857b0d6209949b5850124fa0d0c91884b9230653a24aac3870df605d42b88127269a1da47c645018df61f6c2bd86b126d649f48a695872ae64394b758e54870f0e1ca3644398b8a1f6c2bd8e8b0942497421ac4bd07590e1e31986e9070e01bc3c085d70f3248048418929086a2734b5384390a02459a21cc8c52d7616e4ba144358f02175c3cc892f24020e1c0ba84350e0a10e40d896910d2330bc69f44398816216c74844358f0218cc2eb86e9210609443cc8929070e05d40378775086a0dc41a78921085e4cb421c8690886b1e042eb86e90f3224a41c3806f086a1a46ad98aaa886b1e040ba83870bae) (ReplayFast.packedGroup 6 0x2c6602b805906e52c46895816706e52bbe577845d08a23c6a577cf1f08a640f2576cde10bc237d24a1c94320aa1cc481b445f9ba2117a555d47506d923fe7df88fe934f16e42d88b5492b70e8408748ff8742256c6b88581134e23fc6c28d930e12176482490452b36131430048ff934e1b9c13a8d7115562d746de8ddb09b61c2447f8e01021e314c5f183bf0d360c847c993529557132c4d3c5811ae23b9c13a8d9f1c0e2da46f38dc90bb21e0ca058aab1c1a269c087893f077e317a555c41121bd256e96487d90742256cb7c83e906e648fc352885b0946016470a445f9bb2178422f495799820f4468d4895912a255c5778d991556276c6e38de50a822bb2555caab15df276cae68aea9557276c5558de495db490c7024aaba78a276c1d0937515da2aac5b34aed8216441c575cd2115730f446634aab9b32371c26d8d210b720ee482149db874247324abc8951b32255c4ed8dc7270a3efc70249db9b3243b47df89cd939a36046ba85411b2127364e6939d0a86375a4e6d37f1b71255e49e8fbf1b3a255c70749a7821e31724cccfbf0b01255e2658e04927b24f42bb8e30927b1f641d0893d21520dec3b296f906d924f696490ed0fb20e842be88810d4a24f46c88d811aea366c6ca86ed12a6042ca478ce707a232424a9c4db1dbe410a49ec6a50afa220434490ed0fb20e84490837304a224f47018b651bc62fac7048dc51a3e104486a88c9118623f446d83572b6e316c9d88df6927b132c6eb8db91bfa1bb420893cd21a924863ec96f891d7062490c48998ef2248c47e84110ca21d5c93648959ad222541d291cc912b22543eb83a50afa4b1a44acd2f1ace132c6ad48919b6616cc59e47eda6064a6421985c90e02508c25580510fda511405180bd2612436a3aac5c50fb6497474886cb23351d063ed925d0dfa325435591488a17142c69d46558b8646b43ed95ef0d96445a285c5451a8d13ee56285b115810d9658985b31a6d0d3e47c91391c5e5244a5943059e0236bc2d98b3884cb36942dc8b4484272d840c48df283332b1c2d98bd682df50441b04161a0ee512418294fa821b1dfc2a488908137094432a406f813601bcaa98c80813701bc086834f0136159c0b085ad04262ca464c416180de0664086809b069e05bc2eb821309f605844a988ea82c3159c95485f1021e042c08b812306ca05844bd8c791cf247bc205963d0dce538c64f82652dd113ee086816f0e02084c03781990bae10a43be90a309f6254c4e644fb8be2027c08b8c7884cb327c2a88c928427043404d8567023e2cacb1993c502dd0666086816f01362954263809b021a05bc2b38c950be20584087409b813605bc1a7806f09f6175c1098199278a5c443aa8c9f17ea22542854199ae221edc2f8811702461df463c8799085224a4575974b033216e42a8974c8333327c44a97488137084c27d85ad02de043403785d70f2a088c08f89d303b60754943853f0af6026c13285b1297a06645fc8cb32936470a132c5d709f616b40b7810d13a614fc111811f03b64a1c04d8213069e01bc63b8c9f0a162fd2109c4fb069e05bc086806f0bae1f6c132892104265c443a087b70f76325c5fa8aed17062254632877f063a1e5c14f8899125206e49aa492184265cfa44acc970a96321a27dc895069e05bc086806f0bae24844a984fb11d751748f744fb8bae01bc086816f069e2254490826511d613ec3758acf134e2fda27dc953127a13ec644493d92a64b92475cc9717ea2bb46328c870efe1bac2a588ea924324842f8877d022e048c4bd879918f248cc494840b0dce231457c8c9f1e2632a2490c7db0b8a17c4087816129d922560b7810d00de175c11185c7023e274c0ed92870a7e15ec109809b28ba5c4c96647558b725cccba68aba8a170c8c8e144fb8aa24b321a7c4f902df01bc086816f0a160d3c27d8c9d0b722bd227dc06f021a05bc285834f2e221edc3dd85d70efa1e6449484fb13b6505cba544fb8f3224bc3dd87052e9e13ec2dc8b252d1e2be227dcc2f193d0d3ea36816f021a01bc28585d70c66047c3db877d0f32420c493825106e20d3c27d852798ee0f14632450b8b5a15c47ac8895024e1474205850b231e56c484b9625194616cc577450b912a4454555416f80de05bc58885d7287105be086806f12f60e14b89410d82de04342d6806f0bae1e5427c940d023e17c47498b190ba20944a7a850b10f224ac55c879c8a17142c2da8c7d17f64edc635450b97ea31dc9db8c6482ff2bcc2d98cac82df04343dd806f0bae05bc285817f20d64bd4037817f16b2175c3ca8bf518ca582412a831d0489142e2eb806f021a05bc285906b0a4e16d45fd90811711149e5fa90811705142e2eb806f0f3a24a4086816f0f6e1eec285972f191e4204ba0450b824e4e9443b88f925720c1c77b825125d231fc5c58bfd27ee31b20b7c16f02fe5034835877d1af505fe52c81272b6241620b7c5ad0f3a05fc494812702de23e4b9789571c5e102c665417f8f3a24a489c88f90f6e5034835863327f25b5c717410f8be24aa4131929b06d6048c7e8410d80de1e5429384f9157201bc2eb85270a165c4c27c879d259a24a4493893112661baca2e883d118a2334479889f17ea2fc44cc899b17f617445678b6b041256741ee85cf096207c40708317115a200c086810f17ee))) (q (ReplayFast.packedGroup 6 0x4baa1a3c4c306120e84146853502e603b410c834701963f5c393466596324aca2d5d15704c61dbcb2343398b56116419c465d8f621904277464984be18e4277d10909de00c22d5c339089e116c792435583622efa146c28d023e0e841aa828d06e6215caed4355851a0d542d5828d1b2e5b722d5c28d094b0e841108fa486730ce42288bf4851b3664146448f8e324d143c28f52888b2b2c3ba8bdb2bae2e7a203d6010cea56f21bed23f23ed0deea9f8aaa85cb17e41bd428d851a0b943ee82f387421cfa172c28d05ca0e841be8b710cca0e8419283d9165254d40258857029e04ec3ef80b7294a16046b882f302e239b412f83eb87f257b2179d05328de3e0481b90191fe20794258807705e6017c2cc437d851a199435b83fb05c90a36146837d088a0a341be83eb022e048c1d082e50de6123c1148219084a101c38d80272cfe09a2247d20d0519101e2038083191a4d0a1bec3a105ca0a341be95d3243a45141ae835b024659ccaf6848f0452086438d932e891f1f74379936507de1cecabc840686fb0df41d087dd241a08a410c9671127a015408b83e907421bcc19e873b080e020c11f9343224657b4247908886fb0e84379837d243a4514895876f06b6058c38f93650e7655e436e437d87421f74906822904320df40b192c686fb1bccaec90f92ce61dbc38d86dd240e4ce2146c28d05ca0e8425285ab26a205c4341837c8b570a3441884a5851a4514490912a87f7216c3399088851b0e84146437b9ade411219ac0ed2b310a3619a96b1051a59c41728219127a015408b837b0b56097c73683fb1c8642241efc30d055d0dee14683352d6205c4629428d8742129419a96b105ca57f41bd828d1ae20f7c0b88bf686f71294afe833505ca0dec1efd67f19190dee0be80552bfa0dec5ac818d04d200bc32483de86f7481c02a86f9080e0d9c3d8837b1d2d129619a96b105ca1a0c2c044078dba1b7c04287fa87bf1e44a2a43358742197419a96710d6e099c131825f05ca59fc10c95ed127a0d9c4a287b11c8656f4203866a866b197419a83a30fb20fa219ac2e501da481c1ef83350d6d0f7e13184a4866b03b41ef8219066a058c96444a59cd656f219ad0f90ede0cd4735885b0dc50cd637c84a50dba021439183348e3f0e8c3ec83ee8cbb59441d082e50f62481c32e91910d6e390c12f82632d262d6232ec3a1232226621bdc6410df23f5c4a084070dc10ce6828845d1e450a2e1d196a106f50a161458f191e1e0a14800428ba0160a2c7fc42e585ca0e8419c8b7107421f7459443398cba0b9419c844587420dac1ad83eb0246574cb3995ed088a5bea19cc2e50cba0ce41f5c3a10fba0db43b2933307d50ce632e83a105ca1f74409821902960fa492687dd07420fa41c4967306721c7c9f04813874239fc172465d87420b943ee865d0e7f2ca45b8465d87420b943ee83e90742204c17295d32ce60dcc091836b06b657b43b5873f1e06489c32e817b0432111419c465d8742204c1b5876b05ca19747308580927b441c5c148138742204cb7382e4902719741d082e50fba204c1f5d1071f7e0fac2c082191705225602a90bb0ee643fc31e826890270b9419e80551026216cb9048138cbe31722ccc0d122a50b0e7fb8f5d0586401a25cc599050a12e22ccd01b0b3240ca32ec6a905cb0b941d0865d051a215c0758685939e0dca32ec2e50cca204c4e685810cba0e845b8866510ae04ec5c480bb017a383c39389428cbb0e841728b7105ca199435b832507422ca432e865f10b919961d08b108a33542c6f28dc70a863672172c93d10260e8463688951f7e1a14ae9921d228a2d643b78123011620c4172851925661992418cb6b0d6d1a1663683a1127a204c5958b6516b208645c1836700aa045c63c825f0c72273441884050d0a19fcb4f83f92186558263cc93d18da0e845b28b5916562254409851918a52d96aec8117102622541ac8839165624f44e6883107421e445b2825f08092d9628c9046965724f444a8c6d07421adc5958b5904322d945c1d5a302f12d9649e88950d6e099c12f8813139a20c45b24b2b87422e0c59583e6912b204c1ec8795112931b61d0893d10264b247df895b0d6e14641be4999a6e2160249ec93d13313176a6c843a927b14fc409893c98b70ee490a4b6586ce045c5b24bf588a63c9a5f5c6771e0d2e261d085d70f2a215c146837c9027204c1d08b71102623fe42b95352ca1204e47f881317110b96116816305c92e261d085d70f2a3efc1be4813902623fc3ca961b16d70e845b5481391fe2fd45c48c5b0bae204c8f083a117d5316e5fa826704c60e8432f865d18b608a40518c5d054612aa62ecc5d171223fc3ca8c5b045a35c4418822904322fd4133825f04c60e841a380c12bda00b40a4817906ce2d9262ecb8318b72e245fa826307422d647df8c5a96b32d641f34c5b97ea23fc3ca8b892ca22cae6b888310cbe2caa629c22d0b0235c45fbc3a1208d2fd67df83a1171223fcb0d8beb8bae1e541724b8991fe1e544cc4b83abb2052cb5642b185b20ac25b8c3730092057c0398b6f81d659425b5c36b06b60dcc74281232262043c211808b2bd92d9633b8405880a430c7834b5982f63a0472a4b2ba47e097cb4984a287f7573c1fd825f08752c463ec8b11165354d494b415982b24ba2592c0d70421) (q (ReplayFast.packedGroup 6 0x1904aaf4cd795e60ee46354ccb9b322f22660c29b2e8d1d069478740817f007c05f4cad8dea3f2a63cc7db18f12ca63d98b28881312fc20440518c8e0142274c4e922250c3e3b8830e94af1e0c52b42bb8dd60aea1f2c7df07c9085e2e3821699473a4cb764c9da3fa587a1e1c0df078502fe05f8eca9933049caad4c978102585264ad3fd2c81324e01c9145243a048c76e4999933248ca32ad1970ca9324617b94fe991f01c4b1c4c89810202142d34c798b7659da51cca390a8a36b25fbc7b31f6a139caaf4b5986522d620a3c14707192ed606a9246934f1c1cadc472fa7be1cba2b0c4e50ac23eb2281c14502ed11b6683932319e1101e5da854b17810cb617a83db06590ff6180933e87031f6cabf95d0863f11b42c0424f8a064aa4127876f0702108c4d3424f87fa2fdc1b584070a060dac127831e97ef5d4401c4407872e01ba127c423072e4d4431d83712552101c1278c6687fb140c95483fd07021dbc31e863f0ce3319c1b843fd8a06256c28187cd00de4d4431d840725521e5463c8bf70f62045c02b96472552093c6338f6f07fa19c48444c798be2140e2819361023e54941d08c7f06e201bc3b5835c98eb1dbc31e863f2e35149e5c383d1172d140e3e685028a2f1f6c7f245038e02140c01c842907424a2a281c06f063e10a420590cb18f2322429385030aa2555463a4503a442149c493894712522314991806f0a2e140c26c912103413226865806f063e102c2148c79097232242a89392991312e49108927128e24a4462932300de145c1e883c90a06334426c9120990f15449914c7facfe022c0374c798d124d442eb4b7b8de61c64355931292bb0ab44ae48af915e2dea636c68f16d12efe05c946a846f46ac11b48af915e35ac4578bbe98cf045c091803098b31bbc629c32105a1301eae292e897ef4f144d3842322612fd668b8cf90a8234125ead4d31bf52f0e5e58dc30d1e37225dfc32118512ee65d08d230d1e34725c4cd1507722d6a5a1ccfd07722d0a5c1c6ef0dda2dda1fdc6a707f51fb69f98dc286f70a041b5825b06f516f62de87ec96e34fb46dc4b6f84be2d9227dc4fb0b6616e45e14b6b9dfa2f8c5ea854117952d9677f915496b30c8c5b64b2b96ba2cfc2a08b4a965316fc8bf4b118d1239b42eb45cba602172a56bcd41077a2cfa44cc68d11310ed61da8b210772336a555d3750dd24e1a1aec3710dee17343b887650ede0d741aa8f4b013a1234a9649c19b5636d4adb8dbc935316cc5dc49a78e021dbca9f84370ccd1c7e18993f48dbb1ddc70843b5877a0ed458745338e361b72096c7fb0a6600c208ec11d025a00c41fe871e8d8b1b142a285511b0526663a98366912322442dc85b116a5250e4a185b90b6630ca4c6c58f20ba13746d2497592ea1bb43788c1492eb30443778d1a928b5b7c2a2854f19f9250e56b85b115b524f666985b51999248649086ef0de2358a490cc270dda308a47fc4b30bba41ca44ac9a92361215e89b84a090631bf4b4148138b82476a3c2c3c52d111cfe2058885097214c482793b88e773a5c75c466b910a16cc0d083c907a24072025c04b18be1bb462c46658cd6199238fc12d2dc91b8e2d885b916811b7ea9e8e548db719047e592050dc1169627a85a48cd70edc1dd8cda8ccb305c1da8c288c931ecc95b4533928a0142298c98d07a2319c6674517910a16e425c4365934e36d42d98b3e86a70d4c1b244b9aa3a0f141e48c6487bf1bdc73883df0db512964e0829f1435111e2bb85170f8e1eaa20ec6f721450fbe831841c86ab54fc4a2835486cf1ddc7c343558ede0144a9f4347a82216fc92c803085e729bc5368a9d0a8229ea034d44307cd01462458e7080971bbc3788e0c80730e8401c804b064a0884179811f00d1012e01c804b11fe00e417987c506e64a2c0af8b6f1111012e01c804b05e61f1402888572a6a0f9a028c32506e60bb4024909c809700e48f4805100962ca46cc87c50f8e3174255405196e200e60289361007101460288c2d00710a36094825b04c25c62028c08b00720e840288e7300460a341a3970106d90d1e08f803880a300e4a4c8347011600e41d0828d0442047ca9284a502e60fbc03485310f8e01440ea953f2a761224a994347868e55bc01c4347807252641aa828d068e43b4603434786ce3d34911876f051a43b414686b7068d0d56ab580398742085401c43398f861f04b1e84aa80730a3487680388433271c32e4039807257341464039874200e43ee821907d10cd67268f29161d08a625c8974843300e419e808b07420a3422496fa807300e41aa83a1051a111c19a837306da1dc43b7835d06b61994a9f909104c2014435b8c07088e112425183390a6a14bc0b982192b9208a4b5e87252352477a1aac08300fe022c95d866a866b0a3401c8d9907420cd402a83670c920ffc1b38055088e250435b818d04d226f412183550a660ce219ac28d088e1b8a01ccd9907420a3419a803906e60db4911923f0ede0d7433284a30802424435b8c07068f597c1a383388073366401c8335803a01fc042808b09464aa41ff40399b320e84146878f088e1b8c91f805506ce0cd412d82630cba391401c433586ce015491f878f0dbe23b462e933b29c6128c29984ed0a7243440bd86f706691b8e1d0964906d51b7e1b39095022e2252335c08b0e0a) (ReplayFast.packedGroup 6 0x5fe475801b00de0e0447f89cb00364884494893111e60f240bf8e5705f923fe00d8f2d003650d491091ef12621bc447992ab05f90e067a993450c821c6437b87b10b8a1f6c95f8749055e0e041ad927e91d7006c037848d268922c68cc856d195121ce6388c690dda1df4a2044df8fa25672266c48d0b7e496437b84ed10e649ac84281fb094e02644bc871b2a3d103ea2c853085fb2fec5678bf317e22fe42a985d32b39006e325801b0d161a4c17e8d7b2e590bf600d8d770bad02fe32086f70b7e27d4246941100260a0c1568031017e5bd43924253a43a59248a240b58b8a109c81c856d2582551c31796cb22ee128a04dc707069d01162e28a3e8037366405a809b2daa48844978705185e0ae417e8039244224a447c92e90efa480402291391dda1ba43bb92432e5623d4aea8b8914222e7c67b8c9f0a9e094c207858311fe006c4b842fd816a026cb6a9221125e1c146178af907a22c3200dc4df003622c417e409b813602d44ff8fbf2daa13346cc8039244224a44628881157623ac1e8877d1a3e2e74376922d088634042ec91bd036a50c2475c8eb077233d255dcd132b42380a266cfbf2442249c4a3864b19722aec26683b918dd2aee5949395170232c24ffc09b15ee0f4458548eb8eee220470b8dc4899b32e466285b723dd02d604d9221124e251c49487770c96133462a88eb0072113455d89ff1f7e2b8438480b52bae590460740b5a9ae488438484b10efa07c4a4982f501c224a489c8eed24021ddc56395fb0b6e02d4aea899f10312b86910892915c6575460a4ac78efa4804910892922721c24a6b94932bf603842588ac391424bb24ffcabb013627fa55dc03911d6192c04d84cd18aa488449488f90efa1ddc1df8c8b2cf63e4c2d98abb0c664ba4a0b82bb17922f6ca0d8be095774884494864b0136133462a88eb077e3e4c3bb967b191600e47df8deb2b4e36e24ffcc1307a22ffa15dc77d057523ae04d88ea85771c2415d48eb8efa2b0c81488eb07a22bda475c77d07a2505c55d44cd8136488449487770c961f7401c8b2915e623ac2668ac72baa0f44b8244cda442249c4a389290efa5a1c2668c8b181e2804b2048eb81362bcc59480390fba1bf4910892911f21df43bb86c713fe0ee447595d72baa3e4c2938ae112861956213865495c3505c1ab8db108161952475c6e90de223ac62449ff8b8a1bf4910892913fe2b84500834e95e72ca404d922112521df45618fbf158e35f48144ac787a205fa561cb0b15a2505c55e4a018e0e3f724ffd22112521df426685b31cae47bc3748c12899b303468594170a4d026e910892911f2026c3dc8d0313fe026c56383b90f721a0c01c84cd158635dc37b9221124e251c49488dd0f2a192c5009641134e1c1c27084dd2cba5804b2f8d9919d9280637b89c707721a0c3dd879514021c1c99796352cba5804b2f85f919f6176486b8201036a0e846338f90940300e46c4844319f527fe320809b158e0ee43dc8683007213345618d77089a1eec37b9221125223743ca864b1a0e345466b8a0113fe178c3838eb92cba11dcb00965f27ce2d0a2f1d31928ae0f4c0f885e315b3038484d4ac781361ee4910892911f2340c563809b0f721a0c01c84cd158635dc37b9221124e251c49488dd0c962b643ca9641134e1c1c2708eb92cba11dcb0090572cbe0eac5814ad995e20f445824ac78d062bcc1e88b069587488449488f9091a16fc92c941113ea54fc561876d0c62593491d865295870a0c6b382ad09e927d604f842b175d13366bb80390d06026c37b9221124e251c49488dd07b22b1c26683bf07722b0c3208c0d1b3227d2561c683181d133622687b90dee488449389471252237447c8b490c8213344d389f50eae13842af86531586095456c44cd8c8248844978867125221dc47c877d0f2a192c5a98adb158a56ac1ab832104aa1c1c841829323be133431a826b0536597c1688b4127563cfa5a4cadd076e2c1a563cd770d06026c3dc9221125223e456383bf0772303c6818d67129213b43838d8918152b1e341848d244224a447c8ac71a06359c4a484ed0e0e36245a48ad92b562b0a563cadd158e2d6cad587070025340e318876f1f12194a4fac9a709ba3eca4f2c3b91819269eb2089a713e9026e34180390136340c0bf83d12d0d05fe0bf85b713c9340e6548cbba81a0f44b4c4ca9891a1bdc273855f084e3be4afc81fb2549026e6bb868323de1bb404d83911b020f4464fd221125223744628d9918031df46868b0d19ee174c6544391a3de1bb4910892911ba23143be8c0119662be465d83910ba6327c654d43128ee06a4ab1409ba3de1bb46548d8123de1bb41e89221125223e404d8d67129213b43838d891a0536061e88d149953488449488f91976026c6b3894909da1c1c6c48ca8813712343b686310ede53f486c83710816026a0ccc1990b6e50da628cc510b5e16cc5ad4c519bda16dc5a94c45988a16bc2d98adc988b31142db8ada95c731442db8ae29af70f445cf49e58b5e2bc21c8c5c92442249c4a3892911ba32cc4f28af919765904383932f2c6a0e4465495b718e1300691089291cae47bc3768c009aef1f74ac280389ae7558c94a81a922f1359e4a490850e0e54aa170c71905c1321e2088c868cab15b432a4d5d84f647ba6add5130f3934ae12a82d499cf)))) (q (q (ReplayFast.packedGroup 6 0x532c4a04cab874a53da281c56b0a052e763c48b9c923718e4352878928aa39a448d4ca984c6093a651c0391a620f146744c7580725bfa634cc7518d1327e378868f292d322e3c486a92665321e2eb938299071b9c2eb949298eb0f1466f4c71873219043d88791220e58d4338912d00aa593a637d2e918db09443e64c698072349a630c77121f12dde5bb8d63175a0c846114b2ba7de2caa42ec0d700d509fe3e2885c84af08cc12b827f2cd931761c8806e989309ec4cc4b818a6e43123a2c23f055e481cab8871d0de61d124f4c54927d505fe4f48cc902fe4ee24f4c72913d22bec6398c491702300a624c72913d22bec5fdc48d046927fe9e2803893d333246248cbd18ba1bdc0d38bfb13fe4214320933d13961e3c4f494111606007c4eb49ff89ce13b46508cab0a8245744ff4c5d8b6e312465e4c018dde0efc60088f191e241fa624c683277130c67218cad240930061df8afc97030f146428039171e0edc3d98b8119921bbc1908bfb18024f14661868f292e091448b8cc70c8221dc141829b238d30064f4825117fe330c63a870127412ffe12a8b8e97f71c1c38495dd198d0e0e2b6838297472fc4a759336934f24a449388dd128e269a4b0c03912c22e8a5f9c77109ce3bc227ec4fd08312fc6257893a97b7031405c834a976f1f5c83d4baf81da0d2a5cfc0b91d552ade0938ab6894b12945594b49a20e015412f8b4920052e7635287a896ef2ddc18e90fc96ef2ddc1918be697133fa47fa87311fcd1fd65c487f527e214125c4d23d1b4a2ce46e08cf31b6e0ee40864b818b9a45fa5becbb3078a2e825b8c2631d092b865709106968718fc5a192c096b712f42ff4b53813e4f725a4c63d028d11ce2398172828f1e4c1b08147006118fe381863f04ba199a5a1c76d2732418a58fc3250945084e1098d1a821b04343959450961b5bcc3b940b58b8a15b481c80b50d962aec3014b0b8b8e0484219963e960716fc246969495ff18ec4a44afd8dde49c4a4b4af9884610dc1b04af7884a57fa579d22507112ba656683b917411c6e379871b0e852b9e6368acc95c7454411a840b08ee522a570c78d0faa1eac0a8969695bb44042bfc57f007117ce2f98c350b722b72567cf5b0e2d15de2bb8c310f8e1efc273919722d243cc1af96ab2c991ad63ea86b50f512b1e31891de95771bdc05e8487265529363c192d294231c2496948998dda22624ffd4e5281d27ae2e484a0939742144a482832bf252940fd935e92f711dc7384971835249922f9c5b51ff916be2db85af0a922d020e0c5c50dee128420e8477010e42342f981c0880f101c2a28551176d24065d790fb050523fe39291de8a671bcc29948eb8e0a014424582dd215d21ce3d88ce690df106c436c05109162c7a3f4c7b31c550e4e3c8836107260e3413c8f548e7f1ec488146718f621be4ac58eb88cd71ec4ac593448bdb027c21596688bc7046cba244dfa6fa0e2a21dc709069d108600e80290876565a1c2c7b309ce50441af947510dd0d762e480510842122c16e84a8867f1714aca939101950cde00d835d01420e142e6839100de1ec411a8085090e122c2f183370e7a58d426f8485067d178e11a848b090e021405085cd20ee0ba415584df84b61214651448f8c82123a1aec39100de0e1437b801b0b9a1ec43258a4d023e0d7426f93431ea5137e2e6809d273d0e1600d85e3070a137a2f1c01b072201bc26f85ed04463edc31394bf0bc61734325811f06aa0754a5181fb11da44622f6c4df0af6192c1c8806f0ae23edc2b3801b04461bdc2f694bf06aa3174a5145ed90b63c322f1c6f7091a17b42f790af012e3f2c06544df872201bc37b87b100361e54480440f891600c20ebc0a10dee17347ce944920ee47140eb82ab055a03ec1a58a891d4612aa1f7d6ef16e10e4600d864b06150e0623386868617047c1d082212a4a52fc8e28e9e860f4f9488c42fda77e08d20d8c189252905fe3ee934880371e54325801b02fe52ac00d806f0c8205fc3ca86f70f624884494892711ba251c0d882fd0fc219ac3e594f90b5a0e041838b7d237e588c44283b919a213744d34307a44224a446e88c507210bf600d82fd12f60f2400d82fd12f605fc83287bb0f7219ac0d886052442249c4a3806f0dee271c3d887950c960f4466889eb13da137c25c830b0e0e103c3f48aff08420c1a185c6410dee271c99780132cba58d4183960105020fbc18544dfa44224a446e88c5190e13742f187070fa2534400942fd83621df400d817f05fa0f441e48cd919a22e4426f8afc8cd706c400d817f0c963cb417e83d112ea19ac8f742fd803606c4910892902fe0bf20d8c01b00de19043ca8d6709ce13b40d844df8dda16cc9164391a1e21bb46c083d118010e060bf801b00de25ec1c842fd85fa006c4bd817f110a0f1443942fd8eee31ec6418c6115d21bb4aeb41b18e7e43620bfc17f00361a4c73d417f803601bc37b87b10c9623ac0bf8e61138e1c649a28f53265e58d423b82ab07020bf40d843818d561d1c8c092070ce10bf600d82fd07921df49108927128e54a449888f3112a154c26f83c515cd0bf6910892911ba231400d838107a2334c6688c8720be0bf21c0cc7b15d231f4630818920ad0bf62988a59097105fe3ca801b00de1bdc0bf87190c82110c35587472afe49cc43688310e7d) (q (ReplayFast.packedGroup 6 0x38c0748f5d1fc6184c29b900d0fe2069c0d981ab1f2a3ee421b8aa71023403c2c184af15864cda3f8c0e31eba14dc80680ef202203a47f1861305ee03349b68809101a213446084cf016238b229bc0eb2012003c17b80bd1d7e0fe4232844b170214dc80a8e970e6a1d1c651467f954e3ee22cdc497201d0a1e1ed86d507ce287a077c00f017a3afc9ae900d0fe240540778f5d01c6039c0728f11137a40247f18ebb0e6a583c3ff40ef9d7e02f400787f1202a4d7429782f7019a03bc80480eb1e2220442cd8287202d166e2598cde850f021c00782f7019a3afc74b8287201e12bc267860529490a1e2cd96cb083a2efa077c00f26ba40340438ebf017a1fc480a852f05ee0c4c39a867f08d23c4407789bd026e187485582870966403c80b859b1d2d19fe7838ca30cfe1d1a3f8c52f08ce2faa007c0bd017202ec75f90130962003c307860b1fc640440748ecd01da3c447ae9009026e119c5f5852b218904de17b80cd202a04dc3f8481582963e9a408c8bb0ed70bdc674431f8fee4dea007d013001e12c417b876b1176472c17a900901ce03ac18f8f5c8fe3487c9b9476b85ee0334267400fa02612c40078f5d01c6039c072900908a23c447f182f7019a1d7e02d88bb116e472c033800300c9114617b96372da2405c1b0c6732029003e80984b105ee033403b800f1f4e01740f7909a801f01dc80984b1019a003c7f180e91e22016c0ae845080e33c4402d807709620bdc0668bd8801f01dc80984b105ee02ec1b0851f08a22284033805b0002003c78880eb201201c48078bb508fe0ae416582bf0d723fdc777900680e3016c788807110b5114617b80cd25d90d8680981e500ee12c417b80cd2136080417b805b1e2201c45258a4f0a6a189a17bc0bd1d7e1134228901108b6113c22c8f11201a405407580e301d20fe433990091eba3f8c22590170e62184c17b876b20260d840f290c50ebe14e402e8fa68ed71144808845b1e2203ac8048459202a113c8068673202e0bdc259844d01d23f8c30980e31eba01dc39880cd1c723e9c02e81e10fe1194621b900e86c31144808844f201a116c788804d07f202dc1b080e91fc6184c075862707ce2252228c0bd0ca2405422e84511e22403407580e301d23b249ae90091eba3f8c29a90130e6a183c0f28fa700ba0bd43afc4b100ee03343f846518ce6405c328875e8ed306cc73795a88ecf1f4480b475fa3ae405a328c4b3089a03349ae9653201a403c229807d1e2205b407580e302b63f8c8048f5d1f4e194417b805d03c24a12381c15b1f4d194698781671f2918269a19006886f069c0d58fb901f64c821a1c18501a60ae415f8ff724ee401a18fd37b1e210a163bb86ed1271036645b884701b2184c1088329268d05be18f83d1063e05bc142408d8faa023218fc343086e0f141a1816f063d0dce352837282df27fc0b745f3891a30c20b7c30b02dd10de63285b518d5091619082550d1e0912096c12d047e24d2210c60928c10e761d1923700710e1e27a953700610d0e9b0816e863f31dc2da8c7c85fb0a743284285879224f213ac27506120bf213ad07710220ba20b7c16f19750876848824e82df4f2c3d985ad02de1bf478194f082df0d0c10e827504f65cac9e587b702de48f4ae982510efa480c841840b0c6218cc480888082df25fc3c8821d04ea09ecb9593cb0b5a1c04b5793c50c720e7418983210be64e6c0b7968d1cb218fc12e82792b220c7c6b8838705090d0e1a1897e873b4f2c3db949328ae2204383848d1d710d0ea6f821d04ea09ecb9593cb0f6e0ca43f094932692220210ed72b12fe10841ce94df06520d0c91e868f0f1a4f2c2d683990f5240c43e2821d2a86129c4fe848d110110861cc86ad08424f2c2d6925900725cac4bf85f306420d0c91e82550f1a4f2c3d983451ffe59e4476948f21fe3d6ca9144218b5a4f2c38283430d5a10841fed41123450dce380878d0f664bf49e28639086e2be43b9968d169a4b5a1a1c5ad27961ecc38091b329e10bae3b382eb04c6591a175c7c30e060bac1a1865f05ba12aa1a1c7b105d64df41a187b30ed61d9c3af87690e060ae41b9842908460e1c40a88251052017c5f28817105600fc97f891310a207ac1fe42eb8ece1c0c13182eb23922f9624b808897b305749764bbba78e446a5c5c6b300711c7e10483bd113e21141ee871f27752b8e2e1963e92a3139c5814069a6fa57641ca95d3056201a24a6cbdf17ce2f445718951175a2b8c2658bbb129a24ac4ed8bd895c72a8ca078be50e0e1ec437c96351d722e6c1e89693171525464a6892b17a22f7c4a88ac915c62f6679d8be892a32544479894b107a17641de85b72b3a08242a08547178e2eec38295b1084e1724085940495c72f7c5e885cd0e0a0284951870529622f1c2a08cfb19ee2f9caf38ae317b133ee2e695e3263d33de2ec80a10e0a2f94b418aa3178e252c4a884db0a8216d446288f327a533b63c18709289d0dce33387c10ee505aea9a815f02d60dca674d1cb26f5339e3db87b914af295c0864cdf8e5a134266cc84922c6212c8c280f705be064428f8cd78b0617e2662c3f91cd932e60d58f7a98c3012c9694339817a0ce2223c12718c2111a658c7d720dd32b6377949684334d4473680590dea097cb808218959f0e942b592630f7e523c8968359159e) (ReplayFast.packedGroup 6 0x4424a8c87891ae21e0207fc0ff01fa3afc86242498492015c17883fe8493015c1fc83ff0106030c162967f200e112c80a86a50072043c38b806f094905563fe80d700b6173403c80031d7e3fdc77982490ce6402480b815509660bbc72442f187f254fc84942af911205ea147c51f0a42112c260901281cf599440088c10ffa235c2aa8bf10a3e039a143c003139d083e0a68f1083db0b7c5408fb88207052c7f141018c26182c7f19013098242aa077c4a30b1247a2076c3f301cf216c80740e588a6038e0b38f1081a759941f992c30ff102c60af8fe2815f0bfc147407181aa27c4048403f82ae3e9a007c4b30962405cacf9012800700fc7ae80e31e22039c8048003202601c47f181e50c1e0bdc066808f200e003c15c82dd1e2e0cb2047c05b03ca183c258807b05e24f54b0583c3109a472c108832910b9003e01f8f5d01c63c4402d80e72012000c80980711fc6079430784b1001e1d943b880cd017632747dc8079249d00fe001901300e23f8c0f2860f09620bdc06684cf117a2134106808f1f2a01c47f1803f0172069c0d5867e811f000c80980711fc6183c25882f7019a00f40d994c9012101c600780bd017202ec76680ed1eba402403882b9057e401c12582ae80e301c440380b9017602f47668f5d01d23c4401a80cd012501c605c80bb017a3b347ae80e90ed63c4201fc003001e1dc42c196b3001e00fc0d38b9e807f000c80984b105ee033401f8f5d01a63f8c07480ed1e224024038860b202202bc0ab8fa7011e58840588fb8811f00d402d8077106a20dc8e588091c924dcc18a808e816303b480480e91e220bdc058892c815f000c0f8901280e3034c7f180e9007e3d74001901301ca02bc03840e58006404c258803f1eba034c7f180e901da402417a810081a7000c80981e50c1e033410680032026183c25882f7019a025eb0b884e807f000c80984b105ee033407180e701ca3c448048fe300b6183c1f383db05ea083c423828702ba18b4519400385ee034c7f181e3007e40340818f112cca00ec3fc91b500064db41058f5d01ce0f6c8044003800653a40f68f5d01a63f8c04b8fb903523e54027800f007e40340818f112cca1fdc45080b70b064cdc80784012a7d025e01f900d02063c44b3287f71142025c00780b9020e067c9b380ee83db00fc80680d302063c44b3287f71142025c7f1800f017206ac0f68fb9201e041c0cf82418b064cda081c09701a63f8c00780b901c63d741208102812f069c01f900d063e3c4473b80971eb90c7e0d38103807e40340698fe303c6033407580e320123d749b68809109a394201fc03f26ba404201fc1031e22038c7ae800f01a63f8c05c803f034e09060d58eab1f7100fe0818f1104820fe401f424181a63f8c0f18e2d109246d40818f1101c63d740668090807f038c7ae800f0eca1dc405b8ebf007e00f47fb8f9501fa5692081c0d300c2040c9ae817a83db06cc3f84103801e000c05c810306b20522069c0b7017a02ec905900901723b347ae80e91e220bdc9bd87f9236a003c05d818501a60ae415f8ff7200e090415741378c964b52077c583063d02c600787650ee202ec15c82bf026d000e007851f000640340588f112cca1fdc3fe880122ea228442688c10a5e14ec8088fa705be3ee4b3381ed020e3e540778fe308a32a042c1859f063f4cdc80740ef8c264dbc5f881a726ce403a058c003201a147c00780cd0172038c0748f5d1fc614bc29d90111f4e184c0f087691f2a02c44038809230a213416f8f331f72069c75540b1a6da069c0d593411f71000e28f8003016602c425984af202e403c339935d0a7640447d3838901de0bdc07580e908ca0f9c9c940efa02a003c3b2877105ee033405e80b9017602dc78880ef1fc63b349058f5d201226f401a8735228e57cc07b82b9057e3ee409bcc9d200d03be788861301de1fdc3fe9175109a249416f936f01e25a947dc40ef9e220bdc9bd885d1eba039c4de4003817a02ec05b80031eba03bc7f180e92416402417a810103da14ec7d341019e22016c03b82f7019a22b418f40ef840203bc78880eb07ce04042979010820303bc78880eb20120f6c17a81e300063d7417b861300ee16645188c8f143903be0f180031eba01dc28f82f7019a016c01a852f2022184c0778e750fee1ff48ba88ad109a0f1c93d936f02723ee40d38eb11f4d000e17b80cd01c6039c0728f1120123f8c1ed81e30a5e4044402800301df184c9788e74801f003c7ae8137201a03bc257859a81df003c7ae80ef202214dc78880e51fc6039c80482f7020239d442e80038006036602d81e30daa0362080c00f1eba03bc80880e51fc6184c0739009019a1ff44268100826f03bc80885371e22003c7ae80e51fc6184c07390092cca1ff4400884d1182114405883db1649003e09b900d016e02f400780bb0ca23f8c90590090a6e3c44077901105ee4dec0c287f710020ae416582bf114223047fb900714163bbc80b86b90dae5bf48074137816e02f400780bb0ca23f8c90590090a6e3c44077901105ee4dec0c2880105720b2c15f88c11fee401c505805926863bbc80b865f0dae04dc257900e8ca314dc788803501de404400782f70c2639d43fc8801236a230417b80cd01724c3c04884cf1f2a12bc32847f1886e3e5229bc0ef2022003c17b80cd0172))) (q (q (ReplayFast.packedGroup 6 0x224c1e7818e81cb00d422e80b2816302c404b80d9201a000c0b382010c4e119471c82ae81b3036406780d101623c4206cc0d92022059c0d38e771e21036606c8fa701ca083c7dc80970c0a11549bd87fd109a49ec08140e583863f8c02081a7012e18140488809109a078c10640d98082069c04b860501b2147c290901301ca070c7f18e4f1e6503967dc80f703ce130404b8041034e181404888031012025442681911e66160c1d68fe281b301040d391ed034e025c30290c7109a0b7c7998fb903863f8a059d37b019e38d2053c2ef0195025e076901101b2184c7f1814b027240340728097058a090204bcfa701ca04e480680d901da40443098fe3014e025c80984c102f6147c9e740a7889a02cc05384b3095e13240079017201e40242318465202a26f478893c10ff21ffc8da87ef06860cbc2fe8f5c81b3025c8098139201a03b4072800301b2052c7d38231096612bc80b900f08c611940428471202a003c80489bd0e6a2f843d7871d0bae2f8a118c09720260364118851f09824f3a118c0d902f7025c80981f702724034072800308c6119426090151e220b1406d80cb05de48bc7508fb881b304e480680e508ca3f8c06f8097202604e480680ed202203942268f11023e03647ae937b03da05ec40081fd118210dc117d14b201d036606f8497201e01f425784cf1176472c03596271fee48fc06c900883db037c01a8e64812f03b480880e5089a182c25881ed034e08bc7d3814d1e22036c1188fe3012e570a118c815045f07b40d384b101da40443058139201a039422681ef0a420b6c788822f22ea08c409a8fe3000a3b4216dc139201a119407241ed896203b4808860b0272403407281ed1fc6052c7d38231031608be290844d045e09062319014846314840f7917511ce49e42f48fb90b062a02117c0db0962182c3fb88b711a201ac26a86990ab107b60768139201a03940f6820108ca05ea0f6c0df096203b4808860b01ca11340a68f11099e058e0f280df117622f43af91cb109a4dec0359627164a3d7418b8ff7247e402209cc0ed2022039422681632026182c25881ed1fc604e47d3814d1e22082e28796648273079406f84b10c16148426788bb2ad246141e9813883db058c80984b101da4044305814b1f4e14840f681ef1f722a042c185e902be23a478891cb2cc907b60b1901301da40440a58fa724f2431c3fe96650317057c788416382c63f8c0af818a83a33b1416f418b81da058c7f1814b1f4e3c44b3287f722ea22842288fb905be147c143416382c63e9c0fe84c10a7618020b1c0ed2022184c06f80e5089a062c0b18fb901f607ec9b38811033d058e072844303a203b4808861324f63d7406f886b031603940b18f11025e1134093820b1176135c394846b202a3f7c1c481ed239a32f2105c18b03a203b4808861324f63d7406f886b02c63c440729185112611ac0f6d01508160f041ed9009247e3fdca3d864f1a2107460c580e502c63c4407690110c26037c2268849109e46d446084cf09ae12cc257872908d6405c80790150e6a40244308bdb2cc60ae474e8f5d247e324a0c5c1e101da40440d38e2d109246d49b68f5d039233647dc4163825e03b4100806180c205ea076c0e5089a14fc2b4816302ce05447f18f111f4e1184233900d202a59943fb87ff11421fbc0e89013026e3ee40769009137a062a0e8d6651002230430784b1127504de260845703f6403c12085fa81db59943fc88a50fee45d4162803b03c2016c06f8ebd1d7e01e407b82df11261e1c0768067115a12cc2579017201e3a642008377026e1f9c118803100aa105c7fb413787ea0fdc3ae40edacca1fdc8ba88930076000c1e382ff2c3a069c0d58f5d05b6511a055c9ef093e02aa072c1ed05ee0c7c0f681511f4e04dc2b58c6905e2403428f80ed024e07b428f812302ce3c44178900d0076035c03287f9114a1fdc45080e50a7e05bc085841509b6141446188cd10b6403c0e88fb9192e082c6b784b52635082e28f853f1d7e404cada88710ef63a5c862864283a322848ba88931d1e1e1cada40e583da059c788813705e240340d380e51cee3d72072c0e5034e3afc0e481d11f72465403c81df1946059c06f80031e22016c01d966504161fdc3fe83d9109a083426488ad05de0c6c1a59008826f07b4178900d024e16040b181671fc63c4406b803b026e1ca418f8065100223042978937202504de178900d03da049c0b38f110076058c7f180d702a23e9c2c0851f063e01943fb9175124a005c09b822e863f07b417880e5201908be35b8171202907b609381ed202235c401c871709e107b6178900d000607b411789cf050f17e42c18f112cca1fdc4509337201e12f49e7953d0c0108be0f6879520220bc480680030a3e498c3ec844f050e3c44b3287f70ffa45d446b85590c2614ec7f18fa703ee0b7c11781c31f7107b63ca800320260c7c3c581ed139e3c420f6d0132022182c80890130a3e0bc4806803b08aa0cb47f18559029623447d3962922ea07b2196c60d11b239d218fd01105e24034196831f1fc50cb60af814b1e223e9c22a852118d10c7e178900d10b6403c1f984b5063e3c4401d845501ae01946b787f70b06228423e431f85e240340a68fa70a42113c63443158faa2e7217bc1631fc50bc602b81271d7e0ffc12480fd0c72) (ReplayFast.packedGroup 6 0x46d407ed30f1fc503e6788844d10b6147c01a8f95006e3ee424b80ed1eba03547d381af03a20242078c44d2ca6116c80840dd81e606cc01e8e232b5102c606e8e50809f000c02796c7009e0fe405880ef8896130480994530ecd039e71d806481633c4406d80351f2a00dc3028003089a118c2308065202a433c3fb87fd10020b148ba884d118202c407184ad0966032c80b87250e42175c1849015201226f439a8bec81c70b1400184d52da21cb480481a5202d02c68088605006a3e5404790130c4e571c0fa8fa6811f00d47ca81fd03ee07ec7d38fe31f7206a4799404f8c0a00d47ca900d009e023c0ee80e31e22599406d87fd109a02c425890130c3a07ec7f18fb903520832058c0b11e21038e0ee900d0c0a00d47ca846910b6403c03e84af02da3f8c0ad80df260a3e9c7ae805d0cfa069c7998e211092213c70c88c12dfa134c35c870d0e52566c80b408f809e4034302808f0c3a404c258820b01b305b4788408f809e40343028fe301b2023c78840d988d2216c381900d201e12bc03e80df0c0a00d47ca800300ba07849828f5d00fe19f40d38f331c42212442782ef1c32230406596fd09a6130c3869016811f015c807857b10b5015eb32925117e1013e01a8f95201a010c80884ff089e013c7d380f3011e3f8c31381e109823b040d48fb903f6015a047c21b006a3e540278fa701e64034808808f012f3c44b3287f922820452047c22301b211ac047809681b3013c7d3900d2022113c01a8f9509fe216c6b68521202618640774097845a088c100900d2022113c01a8f9509fe010c3028ebd08d6405486780970bae156c5e58d4115ae234c45295cb178637243258733258a13f470d4097a02a000c73680970fb61c6a04bc00317864de43968725202d013e027815300c34034808844f006a3e5427f86051e225994073880108ea23043399017096624ea027d00d2022113c01a8f9509fe010c31384c103fa013c2e381d500af180c2c1859f23ca403a027c6271fc64034808844f006a3e5427f817d009e2c8c2359015219e2b0459f86930bae39b459c404f806a3e540d48fb90b8a57040774035800600d40278057201a01847d380f9029a3c4406c80e31eba12c4257807f288e404c807814b0a7610048d186de80c3045c09780f11f72079c07e80611e2201247f18057201a00d404b8605000601cc235901501be03fc7ae80410356394a07fc2c5009201cca2385c501de100476e919e80c3013c03040fd806a025c0018ebf01fe404c30f815f1e22036407e8f5c81ff03c47dc804f202249e486387fd0316015cb32900c81fb41eca2340f180ae4034078901301fa057c78884b101c503f6078804f0c4e025a078c08100ba015c8068035000613040fd9367154e032c807858305de01f40788fe303c212bc06f94b481e3015c80680970c0a057c5d18f1080d700ec73a405780d6015c788408f858a4052035c06b1eba023c06cc04f2022116c9bd880111821ff442687f9236a033c01a80970c0a133c25884b3095e404c80b900f26ce02141a18fb9201249ec0078fe280d7013c80880350006511c24b900f095e015c78880db08b6036445d88b923963864b13806500d63fdc004923f05ba11fc4de86730451015e02b80031041023e1fc804f2022025c302800301e203e407d8fa71f72017403c81e7011e3d74055828f026a20bc46080d901cb222478840d9809e404404b860501b6116c06c40ab892e403c2578ebf089a11942318f11202a036c06c88bb116e472c456806b05de02aca88408f81f23e9c07d8fb903ce01e402e802507f2013c80880031d7e023c226846508c63c4480a80cf26f603943fb81ab22ea3f8c93c901303ee130474c80cb202e0bbc72f408f81f23e9c07d8fb903ce03c40279011012e18141478135230a431c42587fd24f63f8c0af8f1108b64dea027c0971d7e013c081808f201a015c288824907fe03f42e28701254618e4884408f8206059c78880e3096212bc8099653201d013e04b8003006a1714a23804f0ada15742889208809f025c00180350b8a511c0b38f111d7e013c80680e30962404c30d90a0809f023c02783f908c2092407f8fa0811f025c00180350b8a511c0b38f111d7e48fc16e813905c6402480390130c4603842588fe301c6023c806845d0a2202b480a41398c2e186c17141038af6025a071c0970163181410540358162403401a8f5d039a3f8c0e48fb903be025c30281a701be083442788c11092458c4238ebf1cc2038c808826f089e133c2599017269e401c43483b10d72064c2c190d081c702c480680351eba07347f181c91f72077c04b8605034e037c106884b2396599407140b1800602c407bd6c71e2102c601a8f5d039a3f8c0e48fb903be025c30281a701be083442788c10162036624b822e81630fe401a8f5d039a3f8c0e48fb903be025c30281a701be0834426804f00fe113407b845d08b61f1480a90110a2202b407f8c2b02aa00c201ac1a701b240340588f11006a3f8c0818fb9010207b4226845b07f240447399142820700d404380970b8e4f5a07bc5c70c5e4d7471440358162036480681a703863ee401a881481db3c4422d8535202100d607b81e71e22033c02d807701ca405401a917501da04d4257851f201e118c42d40359e2200d40678e6281db079c8ba8095115a)) (q (ReplayFast.packedGroup 6 0x12c451d830305fe0f3c80b86d7032a160c984400f810a00f403080670976216c233901502ae3e9c023900d1e2259943ff89030fde472c22980db00b614fc17785750af605bc0079009137a1cd419982910d421a7c1dd827b0c9a2e12007c0c50006003c8918a53200d00fe01a8f9501e600fa033c16d00790186023900d007a01343fb966501b1013601e91750a5e03f48094047807a125c7ae80f1022900f60568f5d00ce01840d3804d007a3ee4023901303d600d47ca80f52022387c40d91752b8e3e9c760810280c302b47ae804d008e404c01e8fb9202200d47ca84972c5a4034227860b09fe01842aa855b0a3e14843ca804f1f4e2cac0a981a91fc5018601a8f9501ea234c468914122ea387cae381a9012d0136023804d2025011e01a80ad1eba125c806804702f214ec0308286812f040c7d34047815a3d74023809f014200d47ca9011092e403427f8043089e58b424d803d1f7203d404b8ff7014e387c591882308d622ac80a864f0831029e8069011089e01e401a8f9503523f8c0fb81531f4e01740f380a70f9e19cc80493af202d029e01a8f9503523f8c7fb9011201a13fcb168003202a19a4754864f1b8633cc2eb818921b236ba04bc0ad1eba011c05080351f2a404424b900d089e58b424c803d1f72000c75f923f05c6270c80490150e6a025c0d48fe308e207dc30f8ea9213e109417c84431945025e80480ad1eba405439a8047014200d47ca9011092e403427f962d0006029c59e8fe32c5e109484f8470808f00d47ca9011015a3d7424b900d09fe010c227803d1f7203d400180470146069c70f8823115610643258e9f006a02b47ae8497201a000c7ca803d1f7203d402380a3034e404470f8043089e13fc41188ab082a0fc40428128808f00d47ca9011008e025a053c0351f2a404401e8fb901ea077c760403d807a404c2cf81fb014e069c8a740a7a02202b47ae803d2026167c24b900d006a3e5427f8043014e3e9cac681c51fc6184ca3140a7807a404c2cf9134807b02b47ae9011006a3e5430580cf01c207147f181e501be083442591852b8e3e9c0fc803d00cf125c806403d81be182c0f2820d1096207c423808508ee00d47ca80031c3e002c008803d014e019a070c0cf015a3d7402680472022182c2e780351f2a125c24c900d2c5a13fc59b912f0c4a1f5c92e8b13167e2cf456083290d3240243e79014819f02b47ae804d008e404430584b1010a00d47ca81a7092e403402184ff089e033c26788bb114e235420a84190ab60fc400d87912a91033e0568f5d034e00d407096192011013678880db009902b601a8f95015a3f8c00bc1b3002d02b607b80ad20263c448088035019e3ee400b81a72b8205e2067c0cf006a3e540d78ea50272039480640f781ce12ec0439011006a3e5400b81af1f7207cc0a98fa701ee404cb5f859f083a17fa07bc0d50962148407f40ed880212ec42d90c901da4d9cb14819e81db100425d90c910b60214015801f0212041c29e865d2d7d039e00196c6815b3c44067804c80e3130420093090d7200d47ca885b089a180c04781fb03ee211c4278fb91fc623040d48869200e4bfc26784b3202d013680880351f2a3c4401b845b0c1612c4073403d8976403a00bc0351f2a01c400b80f701ea3ee4040803d00b2013478880f9201202b480a89bd08ba1cd48f38acb177a0ae474f841f1ce502b607c9009009a3c4400b803d00b200d47ca80f701ea3ee40798fa70cbe02b449682b9057e1822056cf1100b2020475f845b01da0fe4056901111c2143461d40f9809a00d47ca80f701e63e9c00b807102220ae407c844d01da0fe4a32844a81f3013409c8f10809b005c001803d00b2208201ec071010e000c7fb803d05720b0c165950f201100f601a8f95007a005c07c804d01ee03cc7d3800300e6054c2378fe32022184c0f18eac81f301c407c81119e2200d47ca80f701e63e9c07a8fb9010e24b422d901102ae499c75840f98572021c00180f92a1e0b0a081c1531fc503de01a8f9501aa00f471b4017806a3e5401e900d1cee4db47888807103e005c22780f6802f40349b68807103e39dc78880351f2a00f400b80f7a022044401a8f9501e61c0a00bd36d100e207c06a84ff1c3e005c79f407181aa00d47ca803d02064044038900d089e13fc9b68f3f100e005c1bc40718206404439480351f2a00f400180f7201e12bc038845b08b23c4480a804d230d03de072800301ee04e601a8f95007a02ca081c0d5006a3e5401e81030272147c0b68fe302b63e9c71995a88273040c39480d5006a3e5401e846910b6403c25780911006203445088c109a604e40b6935d1fc6183c80941398c0a11a442d900f201a4cdc2c185f92026183c09ac16d1fc5040e01a8f95007a3c4408180b2822b118442d41039e2239dc806872901aa3afc226845d01ca4d7480a8e5b202647c4403880d230a2304269860501fa19dc33686a907f21604286948d0ee503f601a8f950a3e14d4b378fa681f33c447fb90091e2e5402078c4610a3e00d47ca80e52ca614d48098fa703de559c41390c7236a1ff49bd8f1102da03f2072c44d000603e407880e481f3113400190130206222407c4103889a216c28f84bb0006125c7ae80d5096203fc7d3888901d903fe03b80351f2a000c07981ef23a6559c1778827048e) (ReplayFast.packedGroup 6 0x9469c8c9b009a36ec4958fb100af0e746de4053804a0e7469c404d804a34e40b78bc5009a36dc378825500a636f41c880471891014e0128d39074600e43c486b4809f00e4ae983951072002c5b7404d804a27fc69c4047876e33c2021c63b22bd00fe0b791ee806f35746de40358bae3062012c3c519e1005e3788929125e24cc47c887710ce227c1ab82d70532495c01d81b90165003e1d0800b805a009401595ec8007002c7888017089a00d47ca80370086403406d806510022304007900f095e118c80a803f2022000c7f184cf09a2182c80981f70099010e01f9011002e113401a8f9500163c4401b800f201e13fc069403f802e113401a8f9500163c4401b80031fc6003c807807d08ce118480a900d01b6599402b83f325aa1fdc400864f114223047fb96fd266e57c4a8286b90b061a3c80482b1110e404c2ea80ae802f002c7888017201a114c0219013007e005c806800b1e22011c07e90c70ffa5992023c03f006a005c7ca900d202213fc0058179027e4374007900f0086404c25a83f31e2200dc0018fe3082a228c45588a1100211f4747937b0b063ee49928f5c808700fc00580350a7614bc0bc403f801e403c00b900d00163c44b3280570fee1fe430288a1009e4cdc2e99012802f0fe400b851f01dd005e01f800b1e22036c007900f002e19cc80b84b7006a3e5401b80432022116c03288011182133c30590130a7605e2021c00b1e22036c007900f00b601f49ae853520263e9c07e81ef230a56ea01fc0170ce6405c1fc800b1e22000c7f1800f201e112c63484c108b6404c808803f02ae3e9c0f7830323c5005e80a80351f2a002c788803700063f8c007900f095e036c22e806518d2200446080171f4e07d471c853501c6404c3059010802f002c788901508ba00d47ca803701b601943fb9175025e559c0f7901326ba05e2005c0e700164044007900f006a3e54806804307e6113c27f841523ca228c45485831142235cb7e86b9002e11ac80a85d70ab6155c302851f0201005e0078b1e801704d4001c0171eba019c001805b02c9000e005860f01be003c80784b503ca01f401a8f95000646747109185034e06a47dc80171eba01c4806849d01be003c807800b096a07942e7807d006a3e547588fa701e6474cae3851f20223b240638e9a8007005c7ae8071201a014c033807f00063e9c02383f90986514c3c7867b0a72275a001c2ef0016183c06f81e50006023480480950e520c0c80b808f230a212c8b68210811f00d47ca8071201a019c0474095806a3e54079800b0c1e037c007900f096a079426988bb117a46144268133078e0842046c0351f2a01c480680670016183c06f800f201e12d40f2807d1922405c04684d311764614047d5a90a3e5b4a046c73506c101c603380171eba002c307800f201e015c0b240678016183c06f800f201e12d401a8f95089a019c806804307e6015c2678f11117611a445395bf2021019e00b8f5d0016183c0f2800f201e01f42328f1100b602aa023c303202d002e007900f095e011c809820100e2023480b81e3008e4044809800f201e01f401a8f950006002c788803701ae39d404a87fd05fe21349af8613011d002e0469017008e404c10080350006037c00580a705fe02b49af400b808e40448098201006a3e5402e800b1f4e019c80684ff012d02b60fe8176814f404c0469017098a078c0239011001e403c03e80351f2a000c4568847002e3d7403f80a703523ee40fd80cb061240241ed870a814f078c007900f00fa22b44238e2c812b016c04a408d808e404c10080710606078c007900f00fa00d47ca808d1e22016c01b80d7012b45bc73a408d811a40340239013040200d4033c46500cd023618181e3008e4044007900f00fa00d47ca84ff00d63c44046805d00163e9c7208f5d012a025e007900f07e600d47ca8043082a228c45488a1030e11f40898583034e06a49e18fb8811b003c807807d008e40440f1830300d63c4401a8f95011a02547ae80d12cd64a0204ac44d06490236023901101be003c807807d03c60c0c1f980351f2a13fc021919d114e1052035c05b08aa035c8b7806a80e3404401a844d089e4034033ce3902ed011e0239012802f00d400b8f94809f386466b9336809b0b1400187350e5a4024a139016808f0804007900f00fa00d47ca935d0a5e403402183f301be12bc023844d08d2119c788901500ae599496a86050fee20043278095114223047fb847f026e57c4a8286b91f721a3c80482b101ea077c407917123b20a848034047806a14bc9ae84c10896100c0239707009d011e29784c10896008c01a800300e63ce40b9403d8d520232007c0351f2a003c7f1803d002e3d7201ec00f1fc6019c80981e5001e3f8c03390130c1e12c402380df0936126401e8ebf012e069c10883d900e2013445b84d30e52159c2b587ea80e3003c7f180672026183c25880df007a5b3442d84cf08d2058c7884067801e3f8c06f803d006a3e54b29852f00ce11342348fb91e2250f42c1916b00e1025e0078fe301be404c023860f0419019e297859080c31b5c1d74047808e403401e884b108e472c02696651e2211a442d400f808e403401e8085000601840338f1100b6036cb3287f7012a00fc25d840110b6119c80a81571f4e003c0658471048e07748098fb924a6))))) (q (q (q (ReplayFast.packedGroup 6 0x4dc5f085490efa03943cb408d811a069c5e4813717c206cc5e985d907b2138a046c1b317a62f2409b816f171a2f842a489931322263c565801b07922f9c5d883a1049e097c01c82672bda107c588808c8367264c0d98bb100720e84ae6839117ce093c12f8267087a57b20d9c3c92b9a2e320b2c77702c9058e9b081628163078c05841ad8f662eea0d5c6b9190506a61cf8502834b1dfc4f44195885a2d0a0c9cfb50aed06462e28aba831f1c141ae418b9c7e14ca0abc3bb02ad061e2d88e8882ff16c4a39417da55231fa00ac723002905ee20084bb261643120bcc5b1035905ce37e843882cb1ba40ff41638b8e274a0afc6932101055e3778ef482ab099c5b7413f8dfa215a09cc507098d04de7df8135a9062ec2099c3c9176104a62be960481cb093c12f8267132624a4380843301ca27ac245848920c2111208ac7d52761044e1d2910a82234d8419b410f8a9231a2086c2510e3d040e13d922081cf1e2407341018fae4cc207fc1f109620bd456c40fd8d46123a07bd6bb008d03c63ea86a9123903be3cc8929125e21dc3f9891106fe512a072c4330b92418c28d40e18dde24fa047c4270abe4b042b6808f04fe139ca2391770d01005e24686f70db5002e0708b99002e334c0728d17001634441c886932bb2042c6cc804702de0b042218cfc81c757641ca87dd15ee2bca005c0e51a2e093c12f826701c6303c00b8cd31732038450186a70742002c2188b6f1cda3454b518d1281cb005c1ce8cd281c7038465482631a2e1acc7984017930a2e641ec80e101c6345c13d9221125224cc43b889f002e34441278ca904a2303c56a831d24ae03948f782d702de06e4a2d8b0681cb038437786eb1a2a010c6894017a6c22c1c1de8b9901c6345c13d9221125223e43e6825125d2344c3d8839706b203842268a03002e303c88389410216049c3239495008e05bc1608cfc802f24a418e80171cad038e0708399239903860708d1719c6039468a869701e205bc0718039049e098c6078ad523f5039607880e11a2e55340b7804701c6280ca14840b1e0a56bc4948cfd118a11b401c87b30a5a2252070c0e301c21abcb2c80e481c334545cc80fd181e0c8407b80e30f121a9407780e1068a0e7c81840fd81c603e61d2810e81ef338c34d8b9881eb0e94a9240f189f2038e0718d1101e2345c3c89361160e0e5c5cc803919a6338c34a92211252280c07a958f1932303c7129687051103d601c8cd3077a2e646718695244224a4462877d008e05bcaa684112d22413c144889908da344c07a8cfc81e300e4078889481eb303c2668d1481e31e340738ce31a22011c0b783990072334c5019361160e0ef45678cfd0a862b8444c8d1481cf0e9422340e590be1beca14846107f2039407340e18f120384077c57f21d5039e48d92e681cb1abc741878b0df6280c31c92fd01961124211852b13ad038e01c80e1930a334a06cc039112902ae0558c0281a718cc36e40cf885a2c42065d5770cc5031e7ea8cb91fd902d6a8483c5147102be1d28314808b2954a3c80af23ba011437d87db0a2e120c91f86a30e9902be35180ae81671bac8f740af8fb61bec05a874324fa1d34310861d015e031c872822707ca48fc05994ce818f0bac96740b58df61f6c92e861922921d343a1808501121cf2059c089097e58f2057c0af227a1abc3ed8761266102be127822d0f9a4ee2056c63d0ccd02ae5ff8cc2814f00e42e1856d223a3b52051c17f1969025e3c185d909b615043bc847b251224fc96981e301be233c2598303155e149204ac777217e24fc314825111963de2047c56d233202d2046c79d126223cca2893a928160f4c1ea8e6680e313744d3406789ea359a032c5d72401015e2de84330e0217242b8812509d21404029c4ab01464fa44f5404f8f1a521a01bc6ed00a6019401b8ca70dce1bb465f830b0d062bd46738cb6806f00dc37686e70f6e09ec0278ddd27120b02027c6e5009e01943d886c70dda015c033808d14e601c2046c72b20e501c62e793e3210a13cc8d1406780ca09ec3768057006e1edc9c48f34806f019402987950dce1bb439487b70dca1ee46df8da528661ec4363810d006d019602786e70dda1ca43db86e50d8651b413d89070f9a4d848d1810b022e048c12d80651b7e0b046ee4065821609ec02786ed0e521edc4758f43068e1fd2029c6ed06ea014ca36405782ea490c7a140538616013c37687290f6e00e4921894d0d32014c02b8ce707a233fa02bc03924860e843ca8037152e3754160810b0bb5014e37687b70f722d140868b56809f1bb4377872918aa013c56f805300721a0c6278ce708863102029c6ef0e521bb461183c512e9013e9b0830b17fa0f24611404da39a441c0298ae10f1a2dc402687ab0f8a1b0c567804e80a71efc10a81672209013e742825b04c2441c08b83590f1a1012026d10706b21e342c5404780a600da01fcb8b051500de01b8db71b7a009419b40379b7a00dc6548c34804b00fc0128d38807f00fc67883b9166e0d64a4c403f9b7a09ec0b791ef007e36ec5308047009e536a023c037186a0cf43ee87b125e60e54151403f806e30d46de803f0dda32a46db403f84f600fa01bc16f009a36ec377804719e20edc01b8047004a2b7469c4047808e01346dd86ef02de019448f80251a721dd402b4065978a) (q (ReplayFast.packedGroup 6 0x1b9c6ef4035816a02cc7df80ff0a8a0194059853f006a05d42858dbf178e04dc0ff403580de0e5c09080ff0a8a1dfc2eb87950f3224a403793610166015c28c8a671a7a2cec14483bd187200d40ea91a30dca371428b816281ff02cc02b879501fe01bc9b0810f024a146453a8d49168e040c1de89291cae07546218de323464cb40b1c41b02e5049608780ff03de01ba090c6330dd23da4643410f81fe01bc9b080650166015c2eb81750a1637745398bd1168a04dc1de972923de1f6c3758c41276205cc20d91a281ff3efc0594065821e15142a58065278a35d2032c10f278a03fc373877f0a8a01940928954821f03fc032810f1b4e1b9c59980b30efa0484092c03900ae175ca8483bd246504869218d35026e2f02087c551278a31a207fc0b3008a4f14362406580ca02ca029c5c909d216f42198701024a465c02940b3816a02cc3ca85d707de29bc6b88b6b01fe01bc62e8f431952093c1338331001e5a8c0aa82f881ff4d843e6810327de094449483bf11f20cc49748ca91e8502ce02b85d7016632a405a83ef28723d0a059c0b500ae175c1f780b3066102d60938d99120e01ba02bc53f021e015c870936100dd019629f816280af043c29f85d7016a015c09080ff0a8a1dfc0f68065081603fc3bf8799125223e497486330b5a1d5444882bb08761c144a141ed9b6216cc59d412180ae02d4087853f02421dfc2a581ed03ea0194205812716fd07d60fa8b2c83db152c2d981ed1b1607d6093838283db006c2eb877f0f3224a447c8a4325d1048605a812100ae18cc00d87b72b1e09446434057816a14fc02b80ff03ea07b45a241f581fe16cc0f68dcc81ff1b8c6d0405780ae02d4087853f0a8a152c0fa81f90b661eec0f68c7515062a1432a80ff1be507d60fa8b27169e2adc59a41f583ea07e624093c5060907d62eb81ed18ea109c0b98b610bc253520f6c4e925325914275821c80af02d408781210a8a152c0f685b316be015c59d41ed9b164f146f84121968e16cc6e740b58a7e1e540f680b525c2146205ac1ed021e16b429f81210efa019420591970a7e258c05a412183da043c01c8121080e54240ba8137008a1b120f6c10f1eb207b40fa854503f2113408787bb0a7e4f145328b3914c603fc0ffc7412e5107f6921806e83f34f146df41f583da151408785ad0a7e006c0f789631a7a0f1467a41ef820624a447c85d718dd07b6226810f0f7614fc2eb9199278a09940f792f503da1d046d441ef968e16e46d341ed8f764bd45998a5d14b603fa087c10f03da05bc090c53f25c1043e0b7853f2bca043ca58816e821f07b40b785ad0a7e1cbc090851d03de154c08741ef8efa102c032816f0866363a0f6c1ed0a7e16bc6e5854b1b0e175c98c8deb02de1c2492d8c5083db181c0f6800b02de07bc0b783d1078a32949de8d4483df152ca588d6e83db181c0b787bb0a7e37ac4dc8dcb0b66152c53f8a7d1ade03fc92d845e83cf25846518321293903861db80e083470e74352964a83270ee42db85d90f06079c0c980e703461b9c38481f50eee4b4a0d1c1ef0327064c0d181e70772078c3948aab03da252c5518e0b03d637e20f7c1930346079c2db81ef0dda37c40c4872b23e507be1ce83c51ac2354c0f5c77718b5064e0d183b903c616dc0d385d90f0618142df941124b207ac3bb86ed25a60f441e2870903de07e41ce8193190107e627387b3198e35a41c2839b06be007c1c996ce83df16dc1dc81eb0eee17643c186ed25a61c241e881a303c607bc55880971b8d07be2db83b9034607ac376877707a217643c183c525a61c241ce8a3d012e34f20f5c1a303ce0ee40f185b70bb21e0c0f581ef03ea0f141ce8d6083eb16dc2ec87830dce1c249698779073a56020f7c7291c162aac2c28a1083d7079c26595a718e9068e1e281a303d61ab43c486f7138e19040f38729077216dc0d381ef091a02fcaee828321b21c1c14d8461281e1e9c988894b0fb2021c43b81d51242308c5bb82d283df068c0f58641077216dc0f781892b6e47cc47288db0e0e22348ef829b07661d44395893883df1ab43d683d113b631ea0f5c3b90b6e17643c1851f002a07ac3bb86ed25a61c1c997844a83d7079c2658c7483471bdc3d881e70a3e181432081eb034616fc24689cb0ec62fca0d1c3b903c6176428f86050bf20f440d187770dda316c2658d8c83d70ee40f186410f62079c39485b7034e17643c1851f0c0a07ac2fc83d1078a068c3bb86ed050a316c46d8a8f1aae025c6cc89c08347069c6fa9583198606243c8839b1fa6068ca508b0c83db0ee40f185b711ba0754adb8df483d71bdc4e395dd116202fc383858518c1079e9e284cb078a17643c1851f03ce252c3e98aa30e0e00e461f8d2e83cf2374adb83b903c60f1401c95391a5228841b9939283c716dc52b41df8f1232c20eec3bb0de221dc4b3833a83ab1ddc70b41d192e245ca0e6cc31049d070e13d87988373096c17641b384c644b207fc6e70d72175c3be8709035658ac07f9318826f0ca40d5404d8732013209acd3f0dda2e9434786f90f6218140b7879523de1f8484791be82671d8c8bd408d811a35ec5c6408d811a2fb456e813481cb139485d811c811b04d40468103125223140d98bd3026e2f84aec810b237a332a046c1b317a62e34099808d00720e445f380cf28b6) (ReplayFast.packedGroup 6 0x71c0308197878a07fa030c19700c24b643c6918900ea01e403b948f02360e641ac912d1e923acc84890fa832f018496c807900f607140cb81c793da0f444e441c580c24b641e281f500f201ec0cbc39f1f79058603e807b216e12344db415780fa01ec37586cf0e9e1ef2064c1c9291d018606480610392055ca47809c80c301840ab82110139055e1e492a6813b27241e289c480c303240b091fd00c202742d0878924890186064816100c221ec36c8157032e0714abe4197a3fa1b4c0e587cb00c21b643d187a5032d055e0b0806102ae03c403b8f8503b61cc41a28f70838b1e249d141578fa2055a0cbc1c5039205dc4a4913482af1b64369816100c203248fe820d02ae072c0e281cf0f960d24307819703b5055e064815702c2083403080770c1615ac7c1415782c21b4c10681d900c247f403b860b0c1e3e0c7ab81c703e61f2c8c593350f461e7c0ab924b2af23dd20ecc161041a1b64369806123fa072c0e281cf0f960d240ab860f032f2e2430587a31fe5055e2ec8a76819305840cb806102c2065c43d815705660ad4064802f049a48ac96d4157832e058403c80770da61b640ab8f4f1fc2073c1a48fcd0e62076a0e7c7d50e924afc9394157832e1b643698161039e083403c80770c1e055c0ed8749257e49cc8728f44839f1f5410681db02af183c0e781570ba6252451641cf9292174c4d7415780ee01ec0ab4197832e01ec03c8fc723120584a5c83451f761cc44dd8a41063a02320cbc07900f63f0c0b084bf0812065c3ea81d9041a1c9c3058309039d07663ea87c5261a01e403d820d0692182c0e7cfbb1f821e8c7e2873503b5065e986918900f201ec106860f1f5e126c0e74161846a05840cb84bf03f60764243809c832f0584050819703f64c34107807700f6391c03a82e9043652e45ed421ba2323b4c07d8baf2389083e062830906220c1a0fdc0a103f6083a0cbc78902c24bfc0cb81d923b64cd404e87b1295907660fd80a100f201dc7a787d11ea1065e0b092ff014201d49e396350b9a4cbc0cb848503b1065e3d894b9265e58d4050807503e6065c994803100aa075a0fdc21b03f607dc615421b82c202845ad90b300fa01dc725888323b616743b985ff00ee01f403d8f6301920ada108c07700f60e7c7af420f80ee01ec7b587d11ecd05863d985c12d3a028410781610e0a1234544420f8b8201d461581d911063e74244820e82c301d43d985c12d3a09d4a70899704221684244828d0f42058485d8c62842301f403b8f7d04221c240ed4211941a0f1451e420f86d20a32106ca3304170f1400541db94820f1450940a5814a28b40d6c3c513f5029646d807900fa415a003c0070fae4e2c0088996813b4f1c9ed9118802301f403b807b0f6646240508e47035a392a003c7d700fa01dc03d8007231247f47238ecf23f2581c71440078fae069c8be811f221e1bdc2be80a5000e126c192849f013a082c7d1826e800f171c0d3807703b6001c0b58010814b55c415a835b06e10046b618495014a004403b807b1e123d9440e8f6084170294008807900fa3f6c7858f8b103a3f620ffc9ed03eb0f244e2415782ae533498a40a783ea0e9c05341ada7b606b20fcd3632311029e0fa807d00f607fc558821103f22aa40228ab5014e29ac105890d216d029e0fa81f91552084405341f9842207fc55881f912da3bb4487888d041e26fc1068a18841f3bb4487887f0dd2083c4ca42118f921f0437281ff156207e44b681f500fa01dc03d899504222aa4b708045137e2ad41df90b70642434a108c9950dca07fc55881f912da3bb4487887f041e1c144df420f80ee01ec1df8d2a841b07e44b681f50fbe01e403b807b07720ecc1a889e719ca0e5474295d92ab20fa491f82d91e8d082e0fa87df00f201f447182251fca2a3a0ffc68303e907e60fa9087072a279c1e88a1883eb0e7450c807d00f207d40fc839d151e3664535822511be231c1e889e72bb2573408591bd14f107e61ce8a9a83eb0e740fa896d00724f1418541f5953601d40d385b7007207d44df81f9017e2ac20fcc95b155201f403d911f077228620fac1f50dde2ca455a41f5877e16dc03c807700f6366453587790f7a211443f81bf2aae0b520f7d5d31072576412d85e283bb5a5c0a8c151220d05d67cb80c082e70cdcb09807082c709ec19b410f8d261a2c046407182e601c408782b902c60eec1db800b2e2e5c720b1c163066d05ce1c895d32bb20944085827b00e205bc08786f10efa040c8f7908312520edc3ab88c5128a14149b08b0080e30ae4325833700e20d640afd5d3072a57fc8864071821e0cdc0b183bb02e60edc1ac827b0de22e4412a93f90c623964378827b021e058c1dd8173076e2e4412a93f90c62057c3ce82b915aa3094b8e8cd10dee01c20b9d3612a4d058e13d816f02431bc48f7410f834e006c378810f077e09ec128812123dd043e0d3801b04f60efc37882b90c9626640b1816f1b32043a0b1c01b04f60efc37889990243563c0b7410f877e1bc400d827b133259e4910816f0de224a449988f9113e194c3188121024a043ca1a412583ba495a090c16f0332043ea108bf681ff1bf43a440c38f621cea060c083010a030406192a0816b021420740b3858a01fc04180810b1a277c4d1406599fe0f146a340538a022c2c02940578dd2))) (q (ReplayFast.packedGroup 6 0x20e465495d32bb2097c07d4161800e24a4070827b11ba222c43b807900fa01dc03d8039107232a4ae995d904a2097c07d89bb076e0ecc16a875b0f6e1bac2ca8aad0be62a2a07dc0750fba2d9435880fb0e8a3f12070c00719522374445887700f201f40708a13008a002c82b8b2913f503860038039049e094407083d11335038603c807700f60edc1d982cd06a20c4c4f180a78fba48e204ec067014e001c1c8811b000e32a4494913900fa01ec85b8007072224a443b80e1153e26dc3778007049e262c128809c81c301e490c8007072203844da935b049e24a446e807900fa17cc4d78225135639743ef90571361055e57f8283061a4812070c92910ee01dc03d86ef02ae09440704157800e0e44127811b93ba0f4450340a780ce24a447c80a70dda046c008c011000e09ec03a807900fa01dc41c839506b2574caec825b04a2194c31887910ee6051c7e78f7703920c3a008c7b1002207e20a3c7912a32562c018411b8c9601e403b807b10720e54ae995d926863d7c7de891503924492053c9292272237443b800700ea01e403e80a7072a32a4ae98251023603244db87b1169207344d6859702c226ba08dc07700f61bbc070c09d05aa0edc4bb40a790ee01dc03d95d3130e094462c80c9153e1ec4aec810b2ba60d641ca883900ea26d49ad825b014e29c494e8647028d029e46e88c500f201f42cb8a8519ca2a548de8d9914c9027603b807b18a5019e003807700f6019c52081c7013a2694377897d0642040c494887705a2094412a80a6813b001c0e3827b00ce290403a809d12be03844f683b906b232a451b877d02061bb4919962b125216b42d985b9146623e439f8a2d144a4b7c4a884e706f650bc4fb40e1838e019c5208a3d0193001c03e807b2702040a04ec9ed000e071c13d8067148201d403c807d00f60d646548a370efa040c37689291116237404e83b30f760324128825b04c2420c31887570f221654b468a2c8193019c520807d00f6001c0e38103125244e485b81d7147902760338a41038e001c6548a37020624a447c86ed04f61d6417e4067813a011451b87db00ce257c2e38007117e01bc51e80a582063b94776409d800e28cc033895f00ea027412880e102ae28dc19b827b06b20dc477b882d0216046c0818a2502de0b043fd8927019202920abc2510227093c00340e1813a0944519806712be001c51e80e1125244e477680a7849e28da04ec06712be001c04e8a3d0bae029c2e88a3681c3001c2eb879d0a9e00d487a8a24814f4ba48c68eec813b001c04e8a37066e019c9b0895e813b019c8b2895e80cf25f4003807500f201f404e8a37049e32a4022825f04ce09444d28a33077e16dc05386eb147a18ec8af8a1f20d21a7449488dd20ae019c51640a7800e1dd403b807b20f902760d380070036029c636809c814f001c0d3801b020624a441e807900ee1ee43db9389037d027600381a70036040c494888b11f225f4349807900f6194c3ac89ed07720eca003c0a7000e071c0e580a7013a001c4d283bf032e01e403b9071073e28cc2db80e1037a06fc100810b035228a44f68193007a2902070c83b11b62104485883f118e21140e580a7000e065c8388a330b6e02744d283bf00f201f482b8157145a28f40898007014e065c6558a250ef221043f28843039641c451985b7073e02744d283bf00ee01ec50a89ed04a2038416a8a410de2469451b41138216029c003819720e228cc03a8cab06b2048c08b8a250ff646f4064ce591451001e04e800700c30f144d0400780c2001c1e4897280c3072c1de807900ee01ec18e806101920b4c3db81bd1086227492b406180c2094400381cb032e08240db81130782002a089c19700c2094408941b793b2044e3eb857d0225018618e81cb077a01dc03d82cd00c203263f2889b24ad0186003819700c20e941e4803d13c5018618e8197074a02740538729068a001c0e5807500f201f403b807b1dae3db48168fc920363ffc03090fb0b5a16cc0db80c91f32167ca98963b2121001e04e8197000e029c03c878d038a1ca4191834507320d647e48eb1071907160e28251225a065a0e2c1cb077a065c003807700f60714046831d059a21f4421907117550716a018196822b25642d989fa813b07140e580a7013a0ee41de89ec813b16dc04e8197014e01e403e8077022a28b482b88e5108a06fc085948f038d0456053809d1dc6029441d409d800e029c03a809d022a07644af81f5148216fc24689ed032628a4276926b1606041c015801f0cb907d604e8565032d07660ec83c5032e001c0fc85bf2d3a284a0ecc11503963b8c1e288450b6e0ef40cb8075039e0f2450383731389073e3bb938c822b027437c8197000e07e405381cf022a28ca0e7c09d0df2065c00381f9078a002c08ac7d71f1d027604e8197014e04540ed409d838a072c03e807b0b6e02747718841121642dc0d9c3c514190276053819700fa01ec4f68a3d0772447c1e8809d036628da0e5c007014e25641e2895e838b07140cb800703f2029c5db8a32838b065c00381f9078a2edc00541979432029c1e28a4680c30eec03b807b032d001e003806126c2279a030c0a7000e0f245234007814e001c03041978dde4d5a064c3c913a901860cb8399032e018403c807d00ee3ddc0648fce832f065c0e3406180c2) (q (ReplayFast.packedGroup 6 0x161ac839706d600cc014804f072e0d641b68117000a0b146468170800b0e5c1ac836d022e0154b0980230066328c014804f26c2258401c8eeb000a411c78f80590572096c054903106522884699933b253a5422054d23f030a3dea02cc34503ce40c2019c029009e0e5c1ac879106da015408b8033058a4cec02c8c8d031a59e438b945480b3008c9b0827b1662584c6bc85b9007234cc1de839706b20db408b8055058a042c12d826323461fa463a866b1b1a367426e86e92086572cae68d708067584c1cb8029009e3bac82395cd1cc235c2014c791072e0772011c7912d2e00cc01180290f220d641cb8145027a0854202805906dd00ce3c88359072e5bc2014c79106b2046441940238066008c1ac80290802022401684031c4d00ce1cb803280c313bc31c826880671e44054832500c202f4225833906b244ec019838a81632d2489640a995de08541ac90c50cf2548a052c0b92422204c7fd407d80f65cd412d95ec80f7098490740738fae15bc09991ac80e31aac0674063803e003a02ecb9d0f8a580a024c071298d010661981731b5d0086a4d9489183d007614090628013096c13c82ad24d100161928f7b003a02dc05d80b9017a033407580e9206201b40108167029a001415c82cb13be401411f8eef268633146334005800e3fb47d481e100ba411c3098f7b000a069c0638aa701da160c82084af0012212445c928110d60c6c85240099c3246d423e80092a0d00160f08ead1e660014020884b207a4614b5c8270804300740748fed01d640c405d83251ef63e7c01080a91d86202442680b0806714e4b544021a0623dec15c82cb13be4814802401d8042412c0398049003e2224192803300c6069c00e4063a07a3e7c82384ff1ef6018c0a98fa92b8e209c70c9141260e3f540f9819f01da160c82083f3096a11f2031cf9f208e3dec7f681e50c1a4c12019c07300923e7c01183251ef6056c0b68fa91fda00cc03d844a8067147c06e401d804201cc0248f9f027600cc011801d064a3dec03d844b00c6147c03e904702b605b47d480dd1fd901f68028f7b0006095c818904b0a7e01f47f6817703ca18340a18ead224655b203ec21f02a60c24856402180e6012409d801f064a01f4a92802080fb3e7c7bd81a7015206bc0fb819d1fa90086003807300923e7c444903d027640140198023003a0084260844b0a7614bc2b08fa9208e51ec031805d01e613fc70f8b3900062c8c40d8233081a1f8a03dc4c309823ad203ccb690e122d9a03bc56324b901d619088f115f9019e1f1934a80c304ec1f640118b6e08142ef8614800f001c03089290206019c4b983c90021019e00883c900ea001c030892900ce278c07280fb16f6274479d89d880eb001c03089292251018603e883d000e01d40308ca901c2029403b825b04c2418c0708067000e01d40c78873066d01de00389f700ee0dc41ac833680ef019c008807900ee042c095895912a20ef408a81be80c3018443b8011000e01dc03d824f04a202944d0954f12ed02961e2801080fb004403e83c513e501f605288dd00f201f411280cb018606b400840c380ce1be403a825b04c213d4afc80c9192e019c24680c2819701f403c88dd044a00440d6806700ea123406480cb05060ab4071877109ea048c1b840e3891a16fcafc969529fa041c1b840cb8eda1dbca7e837081932fec03340a591ba019c03c807d00c218ec0898251019208940528157135d02961288877002201dc03d83bb059a0c7405240c990ee004403b807b13560eec166831d130101860708877002201dc03089e1014b00441e2897680c30184008406780ce001c00883d900de0294064406780ce03260d9801080cf001c00883d900de019c484892b0205019e003801107b201bc064801107b2076c003801107b201bc03a807900fa01ec37e80e30c621d4c3ab81c31252237407085d123a20114a3c86a300ce07e40b780cb2d0a1c1c2ca955f0d9a1bac5288007195226ba071c07d00f61b44383806701c300441e28a0680cf1bf4003801107b201bc3c880750c7251e4351942901961a1c3228af92d1a019c1588746813b1b9c47a4067800e175c03e807b21a219e48154011800e004408d80670bae038407193d113b9019e04e801100ce001c07192210d12033e3ee9585091d027608d80cf0022019c003809d1549046e0038011019e046c046877d0f321a7458884291945046e00894290852039207dc44301cb001c3be810301c9033e0338007002203ec0e190e90f361e6400385d70d120e4403a8039130e086406789830a8a260207dc77d000d0396003970f0f31038e0088103000d03860088067000e027608183908023019c49488f9107a237489c809d01c20044594892911ba001c07195d301f5038e00380e301ca03ee1c8811a81cb01e403b807b072a57640348f5f1f7a0724aac40e3800e01e403e8f3701c6281c4fd839120ae20e41ca95d901ca002a071c00701c60e441e889dc81cb01e403d85c72ab210949a18fbc8023001c03a807900fa2a94b9883910f6200e41ac95d32bb20044545822520ae165c5348a9914ee15b42e1879301c900460038aa50722574c41c8075002200ac12d812c8023001c55283912bb2042cae9883900f201dc13480110f721edc0df81ef12d5038649480e102c2284c003827b0072) (ReplayFast.packedGroup 6 0x517c34840838236001400d80828237008404d801d0236343408e83d1196504766258d5d0de24f146f9411b8236008404d877d003a48b437686ef278a311a08dc021013600740468b730dde357429340218136046c046819909f6023c00280e500422e1a08dc0d5023604749e280e4823b046c9e280828237026c2e583051be6023c08d80e481ab1edc04d877d0036040c0028929023a05cca0b808f02865a22041c0050072046c0414085810a0392021c04300dd026e098809b00d204b437686e901aa171409a813d078a04aa09ec5c5147e0f146a941359a1628fc686409b826200746ae809b2c265a2204dc131003a35742d6812d020624a4002827b01aa04d437f8a3f0fb64bcc32a813d01364bda09ac131003a35742d6812d020624a413d80d50e0a04d4448929f028704f434183c506a504f600e8b511f2636c209ac0050e0a4bac09a412d8262001406a8ca9003a2a1c0968d5d0b5a0c1409ac4270ada14542c4806b21a104b66548d09025a04c2099c3c51aa104c6654813081ab32a406a81318036044a06acca90eea040c49480d51a122d3c2e595d5025b0f140348d5081ab584c0968103125200740b781d502de0074483810b041603541e28b0481ab040c499889f125220f4002844d0efa0f1410481bb277627e45cb8cef07ba50c40f480d5062e03b2096c00504f632a400e961302de47bc37480691aa628bc8d187cd00a2122c20d90fb094504ae37680691aa904766228943011f023c1c1411b8efa03ac00280390d2e00846578c7b049e32a412880ef17f10086075869700721df408a824f195209440108ba901de2dca010c039022a32a4010824f04a218ec07586970eea0f2458b8c1f180213e41a940858072001407e80839aaa0f24659403f87922bc200ec493003a0ee4668803f073a343a01fc01d077200fc684849319a2046c042801b2ba6020c68586f90231007608d8493007e1eec3dc8965158a2c5c5a7839d16aa1df400d869302060d64aec95d3107224a4085825104b623e484192e90c622d4432e87910f622d043b982c1003a2cd201fc493023632a4131811d07722c5c01f8b54823b334401f8d0e823702144f28ada810b0edc1df8b048107040c49488f90d72175c12892e91a1232a46064081872e1b9403486c3058a02140418081000a1aac81290410b1a1afc5074069aba6098c08d80691f2e4a32034c83900c64cecae9825b1072018c01883f10236098c56e83952bb20014ad687e9155601a4b0995cd2486047401b845f0bf23ba481181470d7a40fa08ecadd155609ec00296132b9a490c01b845f2631046e372811982ea574c12d87b12bb220e4ae986410f22051c92486e10296481cb28411586ea006ca364113995e0f44684404f9182013a084cf430fd9041e2e087050142122420d84a881f715ec3a040f382ce05b4192885281db177402c40eb800a00e49c940e58072001403740cf800a123a053c0a7019d038e43d931681c3171497540a38146331a06ec5b311e9033eac882630b56198c31e8c66819732242d240c38ba6002a053c6b10d5e029c65480052771029e01c833d014d015611b874a809b12e40268d410206249c4a3892f125209ec022877500521e4469f8a270e0a32a400283591a7630bc3768d3d0f62190409a80150ee6011c00485ed0cba5a3469a8d3728b21c1c338965d199a00c485882ab2bae042410b8b12809b00a402684b8805300a40618d3b183612e40228d3f174a0d14a4f868f0732001435690308053030c69d80451a7e306c37784b906ea288c6a0810304f624a4497892711f2219c3f988cd174a527c656825506ae1df4388870f0e0e420c92f82990c621d5c31a863704d6036c01d82772cbe21648ea8d3500aa00a42f381310a51030e06184b881931f5c1d28b9c808b03240228d3b191635045d2877d0196306ca0b8d3d019b1ec45bd86f3000a426400d40cb9916350406480451a761f6c065800518ba006c2e388be819703249968d370dfe322c6a080451a762e943499221124e251c35593130e0e51642218d348193322c0648d3b0186032469d8d410d4601bc9e2848e8193350419b80c901963a12064c337000a1aac0648645020624a447c83590f2205cc60d8ba50d26011c513825104c24ba469e93450c82110c23b968d1a6a069469b40cb9a820e5c19b40c9999a0cdc0818929227205bc38387191a7a1ba4a0f83a90d21031e2e282eb2dc1030e9e2800480d70d64004801c804711340114007800e01aa04bc007012d02c6003815c8153001cb184059800e4ad202ac0070fcd013e00388188067001c7244029800e4672002c39706b20dac0028055220d00163c88359009e053c10a8023000a08f4019866f0ee6418cb468359000a57340148689004600e41b6810b01520f1402c40a99a6634a4a848d5b1a4901666758ce119ba28e46ad4033807200ca027c35922c100a61ac878d071600a4742814f042a001433a825b06b20db402a8b710f1a008c01c804f0f8a1f1c86687d50f461b0c08e866f18e24a74b46814709be0b942fc8d6f209a2732027c78d06b20e343c681510f5500a6014878d06b20e3c1c54029804600e4014803394122882014c023007259640f383451db202c401c9659068a008c0f3835906d600143c6802306b2099c12f865b2d1a41c42fc8d6f205d)))) (q (q (ReplayFast.packedGroup 6 0xdd43258795002e574c41c83952bfe09a49a18003004e090c02a87911b32012438380612cbe40847df8330809309ec8128673204d00f612895d2807705cc7df801b803605cc19b93610075006e04783c5007a181400d810f002e03543258921009247ba01ec1110079023e00b844d0036043c06a864b182a25d44cf8c0516da2d643be922123ea47bc499870f0e22227c962861101be585c054401b81aa1ca4088801b007a040c302893302e6227c00b844d011e2b444cf8c0516da08243be951707ba302417a8327079a03b4a18408f822200f43028173011e0f14569408f822200f400b801b020624a446e87950eea16dcaea83c5234e545c02281b1001e4364205904f2b9a00fa01ec0ef0077033c00d8103125223e413d80dd011e00ec5698abf2caa0d5c8ae8b1c8077023c325811501aa03f400d81031266227c4978867125221dc47c827b0de2039412a835724ae0c7401e89e10ca60b3c149803b01ae024431b82fb101609da072c3c51579023e06e801b020624cc44f892901ca023c09282890b722e52047c01b01ba039404785b91e81023e0728017020624ac49480d50eea023c47a86e902020f146048c1518f203c460540e5802e040c49487950eea01342dc80e5180a5684aea8c27234e31e401f80f1adc64362072c27b01aa048206ec01b04f60354325800f01e216cc07280dd2e0647ba06ec5b3020624a406a8775051203743748101878a304a078c01b020624a406a80f10f0a395c07ec3c515a103c61a98e5715a503963d8800f0036035432580f11cc20392078c00f0b66006c081892912560a2404787b1078a398460a40ef82e6002c1e28c2081cb248402685b11ab9035619b93611e59033ea8b80168107573422180828137347406795cd0135033e9d38d6501ca330caec8395019e2bb400780391a3a4d845b1955903123f4c92185f8819f4e9c6b280d51bc20e8468e80cf16c64e9c6b280ef274e46dc6b240ef9c02064c5948e0c81ab0354072c3d11a390356ae68cc2819f0c2cac140cd8072041c14640cb8506003a064cb2f001d026e1e88cc2812b584c6e0408f8eee5622039c063068d01c612d921c8093545c0b7403f9a9a005c5d3803f183a01249e28d468093058c024938e807f32a46a38ba7066e040c4948c6d007d012612a803f91f201c49748d49011e352c37686590816025401f857901d601cc208804c807f23e46a586ed1a8a026c01f8c1d009205bc6be8cce81371bb43bb8b150b6e5754667409580e223e49748d49011e352c37686530eae19043d88d4d244202546a281730fc2307437c87cb134e333c2d6800f2b42192458a409580e223e49748d49011e352c19b864b012a545c47c92e91a921ec4320879106b21dcc37686590816171437b84a121b24e5cb494095800a020a047c0f11a9a03340788d4d145605cc19b8c1d0cd6468a038d13911f21ddc34486950d261a3c0758d4d1a9601c43c4857301e205bc6a486e90cae23d420590f70dfa1c1ca5984771e1a35fa00bc005002d021657d878716950186476818d26760e02014c5bf001d005e041802909f2005a014c0e501d61a2434e8697019e023200bc085011e020c127826702fa0394654803901d61df401485510f2e24a44628355242200e413383550052097c3d88061002e10bc1a990e6811f48844938947125223140418ca9049e05f40728363007203ac047800f010a00a42a893230816020c07286f50c761984127825f04ce1ec40be8ca900c20fea042c08301ca093c3be8251010a03bc1e283c9010632a45f7408f849e294489040858106039407e83c90b0d020e19b8043807251b2020c5ef0336032a007c00f008601048d740718f120402024c3a50551010e0208042801f27fc185800e80834d84007403f853a1962010c7072cb5007620880ea801f003c1d2800f239a0082007c00f009250ec01f8d57008237d43bb8bdd004200740388c4d0de2095449187e501060a6c687829f1bf23d4c3208bd500ea37ea041c2cf238e0c4c6fd87dd26d101c6007803f1aae01046fa802101061bb437480691bf601c46fc4083801e0124a1d8def007e355c00e8d991b6a020c6e9809707a2343a041c00f1a1e003cae683d119690126007803f1aae490c010403f801e0f14687403d84aa55d2010c00f004203ac020801d01ce0e9401f80490a861534041803d1b9a0b1c6f44083979a0b1c5eb403d874a03ac34a803d01d610441d281df02de37b4376809480930e94073804901d500fe1d280e701d600fc024c789007a32c46d984cb008d00fe01c8005009200fc58b404981d601241d28039003a16e404283c901063cf46a18789007a33446588d550326353a042c039000a0682041c7d511323552024c039000a0104a738cae80834f14020803901d6003c0248d551aae132c0648d4e80930014021c3c92579010600780af278a00860028039287d003e010800f000a010412786b120f25a14b6d4041801e040c4948005013600740208043009205cc72b808f01aa13ea024cc0d078a307a021c1331a1101060078103125223140028021013600741ca95d92ba620e4aff87dd02160df49a182691062090cae6924302820d040b7804103163574b5d80491b99003e00d81130042093c133817d0106055400780428107008439480848043026c00e80210106) (q (ReplayFast.packedGroup 6 0x1364081892911ba0154001800f272e4f8c2c7847707bd00be017800e804700040118fd70df2010400b402fa7c6163a011c001002201547eb86410f221ec43b984d90206249c4a3892911ba000c00b800900d600ec0b7800f27c6163c23b80130e0e4b7200cc641152202ec06282ab11fd004622180168003015400b95170006023c0008011004600bc00b924316f1004601180110002023c2eb804f006647bc027808f00020044011802f00060c142dc8b5f15be5a8c00c8b60806700bc2eb8003186e36fc8f796a3060a00646e0402f82de000c2eb901f23dd008e0088001011e000ca128c55298a008c017806f1652003c0409724805f0004008800306b202341e2815f2e05008e09c8c54803331e400b40118002023c02780030022407c00c8c55011a006c1e29702803300d42eb92cd00060c143d985ad003216e461b8dbf2d4637048bf952f008900663d9800316be2b7cb518b6122fe49ba008c0350002023c2eb800300de5c9c1ec879712522314008816f003247bca128c55298a2ca400780812bc10066001906719aa00641df80a11881006600193ab1689004600181fd008500369d887dd0045000604780030bae1e54910892b00022a845af800d002236fc00c8dfd0102003c9d887e100470e8403d807d005e018200cc00316be000c70480170b8a000c6df85b90eea5cdc0378d6123d6573401b40118006584ca8b8042801b0004001800d1bfa346400883c52b5a3582006c0030002346499683d1197e38f400687cc8003023c0008019002e175c9108927128e24a4382951701c207f41fe88dd0006003c18280332b9a008a019c00f19da178410991588047000c3ba8b4519fe015caeb40198dfe000400b8e610b8a145c893857b0106497421a8088801b003c2eb804f04a2005c3ed9221124e251c49788670006398400c8299062603fc383931928b2173c03b80648003023c00085d7244224a4005800d002e000c3ba8b572a2e05bcaea8069078a3562006c0032bbd0006000800d002301bc19e87dd0dfe175c9108927128e3254877800e801b000400695cd0e52175c01a95ad244224c447980030f2a004467f83c5007d004600885b7000617646c491332b3a1c543898207146a008c02c400d8002000c006804300de1f7419e9368801b023c001800d1612000c0348ee0801b000c04780010bae2c2400691ef2b5a2a32006c0032d16172c1e28e1d163500062eb9221124e251c3be82b9011e000c027809101320dd404a95f728c206ac3738aa3084204dc2ef832b06320004ae68b448003488449788671252000c3ba95d507ae223c95788550066017c02d8001001a096414a4095809e023c04880990bae000c3ca8b61012a0204007973b00062d842db922112521dd403495d51a350256048808f0006013c04a80998bae48844938947000601bc04c800f2c821c245b080811b32370204cc0030132255a050c5b70bb2435c0da96ba813301bc00185d72442249c4a3892922721df43ba95f728c206ac21085cf0bbe0cac04e87090dce0ae404c8477216e1b241d4823b140a4c7204cc7050b7e4bac98885a70b46027c64b807109e902462eb9221124e251c001804f152637fca3081ab06560c6425880b1116e0244021844d099d02469108927128e518402781ab0632000c549832b016222dc2588023099d019e2e095650e0a02844cb80cd020e0f840dc8066811f4d84185806e811b34643758c108103153c782893111e624a446e88c51ae5013e0678003009e01545648b9b00060f141858bac809f000c0d3804f0c560ee46548b9a809f000c02780551735013e027800301020234047854f00aa3c1449488dd03620f140078b291759023e001808e8103000c040808f80aa2f1a040c04f0c0a05bc001854f00aa262400b81e326ee0f145e88b83175a10f41d0807c80e73dcc007404f800601cc027970900e6013c00b806f0dea26742148016809f01cc00b80630102093c654826704be05f45b28431011a2c447df8b750dde36640b7804f23dd020600b800324862f7a039c0732bb2042c6cc810312522314ae68fbf179e05bc07b4073802e000c03993c5175901ce001928300ab4f1400b404f876e002a024c7b1239e21ca012c04f099d000e01280172a2e000c19b8103125223e413d93610f9a09449748049234625a45338a0f0102456a024c33704f6040c49488f900061f3412892e9120e042c9b08025002e545c382841b0092573496880351252231400792ef03da0152030d3b100e61f8202accf5167656846e24049802e106c483810b0f9a0e5c9b0951706b2040c493894712522314382960d001e012491f90d11d2204fc38390b9006a4bbc6d14049802e106ca6784a30f86562a012c003066e0094b5b87cd10da468a012c3372b9a005c20d842b00061ec40248e612a2e0cdc02a80250b7e12340139259070e02fa02aca6f2345009600b804900060cdc20d840b020624a4462800f2646009423b9345009100963ca87b11cc2005ca8b8025001e040c49488dd20be297c8d14049802e000c19b870501821f3443791a28083468c01ec5c5091649d201dc9f52d19009e1568934803f007c382848d09ea01048578099067d006e3ee96748007006c00187dd0722192cb3a400380360e44081892911f209ec001803d25d1000e01d801b0722) (ReplayFast.packedGroup 6 0x11dc38390b51fb901a61ba80dc8037041c053401380d2020c00086f100b2004c1e8804100b2006c1e2806481774e2406e40b587a200b2034c0132daa0374009808300021ba4006804b920e1f3408b812304b602d49a24013802602ec01f80130106012c034809481770f4402b407380e602ec014811500e65bd40724083a78a020a06bc3c500b1004e37280d70dda1b9c000800d020a04d400941058dda00044ff86ef0209004e13185f10026319a09ac63b0c7e09744ae4133841200ea098c7050052129a096c087005d034e069800c8257005436e41278ef202ba011c1870b2606240114113a6c20372076c00b2766013a057c5b12791003e0578113001d039607280ed12f1025604a83c500ad049649c88db276611dc9a240bf889a02fa075c69501d504862a380ea823b1534075411b8b0617fa007c5a9001d0456246800e8227124400741118912003a076c5f5001d03962fb800e817717ac00740af89e6003a04dc5bb001d0266276800e812f1ecc00740538a82014a038c35b00e1024637682c8805f16dc0174089815e068a042c6f902e901de300926b0bfd01ae2d981c080bf16d44a940538f6a05e2018c5b5012d00be1de93ba804b0eac83a401f99ca003a00ac01f00be005400787b31f6a139c035835f0a26037200ac05f003e15c400a80530002545c07580310b6600bc01d84e1004a00b41a880770d1a572c0464077801a00040188085003e017c0b2840b024e2b8a00ac01f2a2e0054018805f0ae213a4225406b8ae25b3a018ca59003d009e1e2803c804b584c00fc02500be007c00093c501ca1ecc01385b923c2001404c83c900ed009e02f801f00024f1407287b323c2001404d803c803f007c00680ed04aa009c04485b900d5009e072805f004e4cb4048402780be03943d986c1004e1c1400f800d0b5a1edc347870905920d3c48b4027807a16e4026401f81ca017c2d68fb70dee123405d9411003e027c988401f804e00c400c801e8177192c08880e5091a1bdc02f85ad03223394988932b01764a8487d87cd01b9044607286f70a2e017a076c0e500be03b4597809081db03943d9805f0d1e1c24974891911f2245c65680ed0b7200f4360808881db01ac360804c8123005c2dc808c804b02442dc802480bf05bca8b8039000a03b41e4805f0b6e00b2087c00501b9020e002808281370f2401640838072037202dce9118f24342006c05b001a0f1404140018002026a042c0010109028e00080a282130004aa84079800201e2055c0010155041e0008a48820b000439c410380022df2080c00115d103fe0008ae681fb00045e140f780022ee2078c00117e903be00083b481db0004a1540e580020d92025c0010095038e000866481c3000419a40df800222ba06ec0012771035e00096b481ab0004aa540cf800225ba066c0011539031e0008a7a818b000453640c18002291205fc0010ab102c60008de6815b000468240a98002336a050c0011abd02660008d40812b00046b5409180022b32047c00116b902360008b68811300045724083800235a2040c001190901de0008ca080df00045f1406b800230f2033c00118bd01960008c2880c30004703405f800232f202dc0011a4101660008c1680af00046914055800231ca027c00119f101160008a1a8087000450b40418002300a01fc001199100f60008b2080770004587403780022e8201ac001176500ce0008b8e805f00045a5402d80022bea012c0011795008e0008b3e802f00046e4400d800234840068dc700662ae2006c001004a00bc00b8e05005a008c5b380391a4200340078ab30abe06546f281eb013500ce0008025005e005c702802d1a420034007802316ce06241dc803915661de41368c5b0b9e37942b195d31072576412d8e871e5d005e0008023005e34843028016805f0004690802507a256b4663402d8002031c555400d800200b43d9802515661b0400640178002383c00b8038805b00040128ab300ce00e2012c00115d627fc5c94023800200e455983a1061610fc739401780022d9c702819308863792009c701084602b2008c25f232600b40aa96788007574caec87dd2bd5000600980550006005c02180010c821e5437b95170022008c0848f05125223740128e710db60f7c1258003243a51b2012c16f08ee123400793e31319008e0018055002e000437b87b10d8e51b2009c055002e000c02184430046000402a8003002e010c170895700aa000c00080170086008ca8b87b10d821e540848f05005e05bc49488dd009e1a64012800f131a11dc91a8012804b3f5c012402f80aa000c00080170086008c3d886c11fae4f8c012cbfb017d008e00b8055000651b200bc3590022000432087910f621dcc26c81031252237402a8003002e545c0118719268a2decaee847702de00ba011c0172a2e000437b8023002219043c887b10ee6040c4938947006600f401a8707004a4b7201ac64123be577427b810501c500962e780170066171430280552a2e000c22680010dee008c008804f004a377c2f0800f091a436498885a708563e8c316402583e2040c49787f304f6000cad580371366310439b85e506560bd4012403380aa000c01180110206249c4a380010c82013c01989490e0e4b7415295ab2bd2313a019c0172a2e05bc0008023002219043c887b10ee6))) (q (q (ReplayFast.packedGroup 6 0x2e405b800502ee05240158d2c801302e40b3836d1d5600e400280f31109001e000832504fa001c00487650f521f143e392a2801343e400040078002059c8534003874a000600180012a2e043a001cd990003001c01c93c5000e0004ae98359072a0024aff91608003002c004801501c2000c0078013002200040ea81cf122e21fc00b8041006602ac1228c9f238e1a3c1b3800d0e0e0a6c563401787a2002e00380171f7e002a00bc0270c0a002402c8003001e005c0068037057a00040228709009e1de40038039015a0424078801909b6484c01d812f0742018c110811f08e6323200bc007009e1de4001800f007200243948013006e016401780110002190412a807501c20056003830b002327fc003400f800e3efc0b74009800e00244ad85848013001c0388039001211dc007808524aa004400a82dd00a25c3200ac0070072002423b800f24aa01c4042801709450046003800f010a094c21f8038801f005403f800700e200440078029001211dc01c8589002f106cb864015801e002423b813080231c141308b52801f001c01c9243001a000c00887290026005c12882630002003c07b80ff0d1e03f40c483b900de174c136400f801211e4001870900220054382800707b2004c61792e9294e301c4a788f711f2040400789170e6e0cac00d802520ea00ec0218183116a0a9c920401b80160ee40474017800e01c4382803902d24f7404f8fab243a001a007c3d101865202004c003002200540038017001e0034384800907723a344ad80008013000c007800d0e12005c00387050012007c00880150072110c00cc013015a042400d8a4c801f001c3828009003e00a400886b9010a045408c80a307a2006408483a100c601f481f9611001d0066382801900e5006e005804f015a03c408491c1281e06d48dc4017800e1c14008803b002e046405a401780061ca4003800d00f20f4401695d304a2098c00080ff02b1002600880070072005c01d9243019e000c0038071011e0d342e9800d0f620f4401686412bb20e5441c81470012335c81f40178022001c7df80150026005c023804f0ba60ee48458022802f000c0038013002e0ee40058053015a006c1a6800c80370e8401c8085087a01f200bc013127202bc46d818901d9004661680068007005c001800700725b54ae9808b087e094a001c0170042006c00380392daa000c04584412df5000e00396d50006001c01c96d5004e57640858011000e1f7400980c5019a0bcc02f80c6804f001c2218038802f005c013808d0772015a013c007002e015c1db8c2d00cd00861d08006802f006c03080170026015c01380b107a2573401f401b9f7e001a004c8390011001e00d809501aa044c003803d078a00ea003c00701520084128804a8043044c07780a90026006c00a8031009200d40108319065600c437c8113002a1de400988f512961ef444686410096098c000868f06ce43043a9875907ee18dc2058413009a1b8423b8115031202ba026c0c105360b741d99669030257dc050402180621be408980150ef2004c47a89170f7a223448f8865006a0304025825104c60004347836721820a4c39b82990eb208e41fb841309660c0401080db1981012e1e887cd01010126054803500ca037c320804904a2095400086f51166043a024c7791272236c83f8049053613740c4897b0b29012683f829b0195001e05d83bd0ef2044c00a801b0026384c8f58863112e245c46380dd06b200140818329258a080c1cb95cd078a02b41e584db251214243c893c50716000407b826b01220a5c387800680630034018811301aa1de400d8013006a1c2400a80ef0152027449183d1122e020400280490e6e1a3c9e2800080930c4c06f8705009246ec00040498d1e0b9a018c0d5001a1de43848113002a03bc04e89170036004c1e483c500aa00140179485006d00261ac804900121972017d3c501ed009e1e880308037004c026801b00021614013804f0152010c089801501de00ec49c893f11b6210c465804b0816007420980bb057201a426e92ef0a7e00bc00587db1d22171492e806b0d9612f402d8e94805f00bc9d983cb079a09ca034c0690052002c09694ce8097004c49f88cb0f7a013c37f83c900aa4e240bf80690096002c08680d2804f03749b08027009a006c2c2808301ba03bc009801501aa316c0c4893f1196210c49c88db000a006c00082b909ba4e240d889a902fe06fc82180d10826024c40388d5017d020e026801b0106000200dc6ff0035020e04181152689020e02680830816037437f80292b2e128408891a281070374026806901064d84077408382de004c63680d280d3025c3ed809b25e5013602680dd01f60012026c04d01ae040c071804d02de004c0348779078a013a034c8f5112e0f1492b81130266002a026c04d000250a4214800500d20202026c035009a019407186fd0026095405480a7001a18cc041829f010e032400a812b01ca1aec00e87c71401032607180a7001a020c043806501520a7c01a8255009a1bf400985cd01ca16c4064816e81cb003488f80d308ee315a053c04d0ef2038c37e80130f62029c84c816f01424d140928114814f02a4071803d268a11dc08a8189024d020e3198065006a095402686fd002602a414f82d510f221d447d89050cae1b3cafa840b003a) (ReplayFast.packedGroup 3 0x4b2c46488fd06ae4ac403d83fe800f0744003400d8002002ca368009112a296425c811d003a15ac81d8b1907fd002e8e680008013077c00040078072001425c8531112a047497788c3119a148a001c00300020c9400380f5023e05ac09d80a503a5001e003813b0d09001e000800701ce0c9405c80e900da00242b58f3d0f8e08ac005800d00020b1c007400b800202e411582c7017a02dc03b811b0132002a007c00501b1002e200953f02f5002600080e9017a02e400494a51d2a026c09440098002002407480b901ce0c9400280390c4e002c8d08895001b001401c84b9110a04747bf860f1fd5002e074800900da)) (q (ReplayFast.packedGroup 2 0x2e74044805d01f21a9431c87c504be099c05983eb0cc1000e00080e7000239eca36800b01d612e400e800d0a62002444a812102de4b2c46488fd06ae4ac446288ef1186236c0018215001e40f481d87a30e0a423c4428121001242840038028801f39eca36800b01d612e400e800d0a62002444a812102de) (ReplayFast.packedGroup 0 0x83a500020e740008003239a0012001c0010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44385 : (runProg 6 (evenMask 217) (s44385,get4 s44385 0) p44385).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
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
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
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
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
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
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h31 h40 h63 h64 h76 h84 h90 h93 h94 h99 h102 h104 h115 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u35 := (R u99 Z1765 99)
  have u38 := (R u102 Z1924 102)
  have u51 := (R u115 Z2613 115)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s44385 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3359,Z7518,(R u1 Z3 1)⟩,⟨Z758,(R Z4395 u93 93),Z758,Z758⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5219,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R Z2452 u127 127),Z5841,(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3545,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z973,Z4624,Z973,Z973⟩,⟨Z1897,Z5439,Z1897,Z1897⟩,⟨(R u115 Z2657 115),Z6244,(R u115 Z2657 115),(R u115 Z2657 115)⟩⟩,⟨⟨(R u65 Z424 65),Z3783,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1148 7),(R Z4969 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2154,(R Z5555 u93 93),Z2154,Z2154⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6704,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨Z602,(R Z4151 u84 84),Z602,Z602⟩,⟨Z1375,(R Z5090 u84 84),Z1375,Z1375⟩,⟨Z2289,Z5676,Z2289,Z2289⟩,⟨(R u57 Z3022 57),Z7032,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3417,(R Z7648 u28 28),(R u65 Z22 65)⟩,⟨(R u76 Z796 76),Z4424,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u102 Z1743 102),Z5240,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2493,Z5960,Z2493,Z2493⟩⟩,⟨⟨(R u102 Z293 102),Z3620,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1034,Z4680,Z1034,Z1034⟩,⟨(R (R u102 Z1971 102) u104 104),Z5471,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R Z2691 u51 51),Z6336,(R Z2691 u51 51),(R Z2691 u51 51)⟩⟩,⟨⟨(R u76 Z479 76),Z3835,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1195,Z4989,Z1195,Z1195⟩,⟨Z2196,(R Z5582 u93 93),Z2196,Z2196⟩,⟨(R u115 Z2858 115),(R Z6847 u28 28),(R u115 Z2858 115),(R u115 Z2858 115)⟩⟩,⟨⟨(R Z649 u93 93),(R Z4199 u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R (R Z5113 u84 84) u93 93),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2339,Z5753,Z2339,Z2339⟩,⟨Z3104,Z7173,Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3455,(R Z7757 u28 28),(R u1 Z42 1)⟩,⟨(R u65 Z845 65),Z4459,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u115 (R u99 Z1797 99) 115),Z5279,(R u115 (R u99 Z1797 99) 115),(R u115 (R u99 Z1797 99) 115)⟩,⟨(R u121 (R u115 Z2544 115) 121),Z6040,(R u121 (R u115 Z2544 115) 121),(R u121 (R u115 Z2544 115) 121)⟩⟩,⟨⟨(R u71 Z325 71),Z3696,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1081,(R Z4911 u84 84),Z1081,Z1081⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5496,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨Z2731,Z6428,Z2731,Z2731⟩⟩,⟨⟨(R u76 Z525 76),Z3877,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1228,Z5021,Z1228,Z1228⟩,⟨Z2243,Z5615,Z2243,Z2243⟩,⟨Z2922,Z6899,Z2922,Z2922⟩⟩,⟨⟨Z678,Z4248,Z678,Z678⟩,⟨(R u31 Z1554 31),(R Z5148 u84 84),(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R u126 Z2384 126),Z5776,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u126 Z3197 126),Z7339,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩⟩,⟨⟨⟨Z141,Z3506,Z141,Z141⟩,⟨(R u90 Z907 90),Z4564,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u99 Z1846 99),(R Z5418 u93 93),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R Z2607 u122 122),Z6160,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z3738,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1115,Z4933,Z1115,Z1115⟩,⟨(R u57 Z2095 57),(R Z5524 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2770,Z6528,Z2770,Z2770⟩⟩,⟨⟨(R u76 Z584 76),Z4076,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u121 Z1277 121),Z5044,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2272 76),Z5639,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u121 Z2955 121),Z6974,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z710 7),Z4356,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1650,(R Z5175 u84 84),Z1650,Z1650⟩,⟨(R u63 Z2413 63),Z5805,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨(R Z3315 u127 127),Z7396,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3376,(R Z7578 u28 28),(R u1 Z7 1)⟩,⟨Z774,(R Z4400 u93 93),Z774,Z774⟩,⟨(R u65 Z1704 65),(R Z5225 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u40 Z2456 40),Z5857,(R u40 Z2456 40),(R u40 Z2456 40)⟩⟩,⟨⟨Z259,Z3589,Z259,Z259⟩,⟨Z980,Z4636,Z980,Z980⟩,⟨(R u102 Z1902 102),Z5445,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2666,(R Z6256 u28 28),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z431 65),Z3805,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1165 71),(R Z4973 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2161,(R Z5560 u93 93),Z2161,Z2161⟩,⟨(R u63 Z2827 63),Z6719,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z609,(R Z4168 u84 84),Z609,Z609⟩,⟨(R Z1388 u95 95),(R Z5095 u84 84),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2306,Z5681,Z2306,Z2306⟩,⟨(R u121 (R u115 Z3046 115) 121),(R Z7058 u28 28),(R u121 (R u115 Z3046 115) 121),(R u121 (R u115 Z3046 115) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3425,Z7674,(R u65 Z30 65)⟩,⟨(R u76 Z801 76),Z4435,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u102 Z1750 102),Z5245,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2503,Z5976,Z2503,Z2503⟩⟩,⟨⟨(R u7 Z308 7),Z3637,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1049,Z4687,Z1049,Z1049⟩,⟨(R u102 Z1975 102),Z5478,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u115 Z2697 115),Z6352,(R u115 Z2697 115),(R u115 Z2697 115)⟩⟩,⟨⟨(R u90 Z483 90),Z3859,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1200,Z4995,Z1200,Z1200⟩,⟨(R Z2215 u35 35),Z5590,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z2878,Z6884,Z2878,Z2878⟩⟩,⟨⟨Z653,Z4208,Z653,Z653⟩,⟨(R u31 Z1449 31),(R Z5119 u84 84),(R u31 Z1449 31),(R u31 Z1449 31)⟩,⟨Z2346,Z5758,Z2346,Z2346⟩,⟨(R Z3119 u122 122),(R Z7255 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3470,(R Z7765 u28 28),(R u65 Z63 65)⟩,⟨(R u65 Z853 65),Z4464,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u115 (R u99 Z1808 99) 115),Z5288,(R u115 (R u99 Z1808 99) 115),(R u115 (R u99 Z1808 99) 115)⟩,⟨(R u121 Z2551 121),Z6060,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z332 71),Z3712,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1087,(R Z4915 u84 84),Z1087,Z1087⟩,⟨(R u40 Z2038 40),Z5506,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R Z2740 u61 61),Z6448,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R Z545 u67 67),Z3881,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1232,Z5026,Z1232,Z1232⟩,⟨Z2248,Z5621,Z2248,Z2248⟩,⟨(R Z2928 u104 104),(R Z6922 u28 28),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z683,Z4319,Z683,Z683⟩,⟨(R u63 (R u31 Z1560 31) 63),(R Z5154 u84 84),(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z5786,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨(R u126 Z3207 126),(R Z7343 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3517,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z913 u84 84),Z4579,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u99 Z1853 99),(R Z5423 u93 93),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R Z2612 u122 122),Z6180,(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R u71 Z365 71),Z3753,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1126 u94 94),Z4953,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2117 121),(R Z5529 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 Z2777 62),(R Z6560 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u76 Z588 76),Z4108,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u90 Z1328 90),Z5054,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u76 Z2277 76),Z5648,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u121 Z2959 121),Z6980,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z4364,(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨(R (R Z1654 u94 94) u95 95),(R Z5181 u84 84),(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨Z2423,Z5817,Z2423,Z2423⟩,⟨Z3321,Z7443,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3384,(R Z7593 u28 28),(R u1 Z12 1)⟩,⟨(R Z783 u12 12),(R Z4409 u93 93),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1726,(R Z5229 u93 93),Z1726,Z1726⟩,⟨(R u40 Z2469 40),Z5874,(R u40 Z2469 40),(R u40 Z2469 40)⟩⟩,⟨⟨(R Z269 u38 38),Z3610,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z989,Z4644,Z989,Z989⟩,⟨Z1914,Z5450,Z1914,Z1914⟩,⟨Z2680,Z6284,Z2680,Z2680⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z3823,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R Z1177 u95 95),Z4979,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2177,(R Z5566 u93 93),Z2177,Z2177⟩,⟨(R u63 Z2834 63),(R Z6808 u28 28),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨Z621,(R Z4179 u84 84),Z621,Z621⟩,⟨(R Z1392 u95 95),(R (R Z5102 u84 84) u93 93),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2318 u61 61),Z5689,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u121 (R u115 Z3059 115) 121),(R Z7072 u28 28),(R u121 (R u115 Z3059 115) 121),(R u121 (R u115 Z3059 115) 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3441,(R Z7695 u28 28),(R (R u65 Z34 65) u67 67)⟩,⟨Z811,Z4441,Z811,Z811⟩,⟨Z1754,Z5268,Z1754,Z1754⟩,⟨Z2507,(R Z5992 u28 28),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z315 7),Z3665,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1072,Z4715,Z1072,Z1072⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5484,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨Z2704,Z6380,Z2704,Z2704⟩⟩,⟨⟨Z506,Z3863,Z506,Z506⟩,⟨Z1206,Z5000,Z1206,Z1206⟩,⟨Z2222,Z5595,Z2222,Z2222⟩,⟨(R u40 Z2888 40),Z6888,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨Z658,Z4227,Z658,Z658⟩,⟨(R u31 Z1461 31),(R Z5124 u84 84),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R u62 Z2354 62),Z5764,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7297 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3488,Z7813,(R u65 Z67 65)⟩,⟨Z864,Z4487,Z864,Z864⟩,⟨(R u40 Z1830 40),Z5295,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2581,Z6104,Z2581,Z2581⟩⟩,⟨⟨(R u7 Z336 7),Z3725,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1099,(R Z4923 u93 93),Z1099,Z1099⟩,⟨(R u40 (R Z2053 u38 38) 40),(R Z5513 u93 93),(R u40 (R Z2053 u38 38) 40),(R u40 (R Z2053 u38 38) 40)⟩,⟨(R Z2745 u61 61),Z6484,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u76 Z576 76),Z3885,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u57 Z1248 57),Z5032,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2256,Z5626,Z2256,Z2256⟩,⟨(R u57 Z2937 57),Z6931,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z696,Z4335,Z696,Z696⟩,⟨(R u63 (R u31 Z1566 31) 63),(R Z5159 u84 84),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨Z2402,Z5793,Z2402,Z2402⟩,⟨(R u63 (R u31 Z3231 31) 63),(R Z7358 u28 28),(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3524,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z940 u51 51),Z4599,(R Z940 u51 51),(R Z940 u51 51)⟩,⟨Z1860,(R Z5428 u93 93),Z1860,Z1860⟩,⟨(R u115 Z2644 115),(R Z6196 u28 28),(R u115 Z2644 115),(R u115 Z2644 115)⟩⟩,⟨⟨Z387,Z3760,Z387,Z387⟩,⟨(R u7 Z1132 7),Z4958,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2125 121),(R Z5544 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u62 Z2790 62),Z6620,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4124 u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5063 u84 84),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u76 Z2281 76),Z5665,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u121 Z2963 121),Z6989,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R Z4376 u93 93),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨Z1659,Z5209,Z1659,Z1659⟩,⟨Z2432,Z5824,Z2432,Z2432⟩,⟨Z3328,Z7484,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3390,Z7628,(R u1 Z17 1)⟩,⟨(R u76 Z790 76),(R Z4415 u93 93),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1738 u38 38),Z5235,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2484,Z5930,Z2484,Z2484⟩⟩,⟨⟨(R u102 Z289 102),Z3616,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z996 u28 28),Z4663,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u102 Z1959 102),Z5465,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2684,Z6300,Z2684,Z2684⟩⟩,⟨⟨(R u76 Z470 76),Z3828,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1189,Z4984,Z1189,Z1189⟩,⟨(R Z2186 u122 122),(R Z5573 u93 93),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u115 Z2852 115),Z6835,(R u115 Z2852 115),(R u115 Z2852 115)⟩⟩,⟨⟨Z632,Z4193,Z632,Z632⟩,⟨(R u90 Z1424 90),(R (R Z5108 u84 84) u93 93),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2323,Z5696,Z2323,Z2323⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7118 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3447,Z7729,(R u1 Z38 1)⟩,⟨(R u1 Z827 1),Z4448,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1758,Z5273,Z1758,Z1758⟩,⟨(R u121 (R u115 Z2535 115) 121),Z6024,(R u121 (R u115 Z2535 115) 121),(R u121 (R u115 Z2535 115) 121)⟩⟩,⟨⟨(R u71 Z320 71),Z3690,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1076,(R Z4904 u84 84),Z1076,Z1076⟩,⟨(R u7 Z1997 7),Z5490,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2719,Z6404,Z2719,Z2719⟩⟩,⟨⟨(R Z518 u12 12),Z3873,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1217,Z5015,Z1217,Z1217⟩,⟨(R u99 Z2230 99),Z5610,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z2909,Z6893,Z2909,Z2909⟩⟩,⟨⟨Z667,Z4240,Z667,Z667⟩,⟨(R u62 Z1510 62),(R Z5131 u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2367 62),Z5770,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u62 Z3192 62),(R Z7322 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3500,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z889 u26 26),Z4508,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u40 Z1835 40),Z5301,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2586,Z6124,Z2586,Z2586⟩⟩,⟨⟨(R u7 Z340 7),Z3732,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1103,Z4928,Z1103,Z1103⟩,⟨Z2083,(R Z5518 u93 93),Z2083,Z2083⟩,⟨Z2764,(R Z6496 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u76 Z580 76),(R Z4067 u93 93),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5038,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2267 u12 12),Z5632,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u57 Z2946 57),Z6955,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z703 u94 94),Z4343,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1606,(R Z5166 u84 84),Z1606,Z1606⟩,⟨(R u63 Z2407 63),Z5799,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨(R u126 Z3303 126),Z7371,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3530,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u115 Z958 115),Z4615,(R u115 Z958 115),(R u115 Z958 115)⟩,⟨Z1885,Z5434,Z1885,Z1885⟩,⟨(R u115 (R u99 Z2649 99) 115),Z6228,(R u115 (R u99 Z2649 99) 115),(R u115 (R u99 Z2649 99) 115)⟩⟩,⟨⟨(R u65 Z415 65),Z3776,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1141 7),Z4963,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2136,(R Z5549 u93 93),Z2136,Z2136⟩,⟨(R u126 Z2807 126),Z6668,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4136 u84 84) u93 93),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u31 Z1358 31),(R Z5070 u84 84),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2285,Z5670,Z2285,Z2285⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6997 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4389 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5214,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R Z2448 u127 127),Z5833,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3352,Z7497,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3372,Z7520,(R u1 Z4 1)⟩,⟨Z761,(R Z4396 u93 93),Z761,Z761⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5220,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R Z2453 u127 127),Z5847,(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3547,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z974,Z4625,Z974,Z974⟩,⟨(R u102 Z1898 102),Z5440,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u115 (R u99 Z2658 99) 115),Z6245,(R u115 (R u99 Z2658 99) 115),(R u115 (R u99 Z2658 99) 115)⟩⟩,⟨⟨(R u65 Z427 65),Z3799,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z4970 u93 93),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2157,(R Z5556 u93 93),Z2157,Z2157⟩,⟨(R u126 Z2816 126),Z6708,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z603,(R Z4155 u84 84),Z603,Z603⟩,⟨Z1376,(R Z5092 u84 84),Z1376,Z1376⟩,⟨Z2295,Z5677,Z2295,Z2295⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7033,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3420,(R Z7649 u28 28),(R u65 Z23 65)⟩,⟨(R u76 Z797 76),Z4429,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u102 Z1744 102),Z5241,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2499,Z5964,Z2499,Z2499⟩⟩,⟨⟨Z294,Z3632,Z294,Z294⟩,⟨Z1044,Z4681,Z1044,Z1044⟩,⟨(R (R u102 Z1972 102) u104 104),Z5473,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u115 Z2693 115),Z6340,(R u115 Z2693 115),(R u115 Z2693 115)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z3840,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1197,Z4992,Z1197,Z1197⟩,⟨(R Z2210 u35 35),(R Z5584 u93 93),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u115 Z2863 115),Z6859,(R u115 Z2863 115),(R u115 Z2863 115)⟩⟩,⟨⟨(R Z650 u93 93),(R Z4200 u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u90 Z1433 90),(R Z5115 u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2342,Z5754,Z2342,Z2342⟩,⟨Z3114,Z7176,Z3114,Z3114⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3456,(R Z7758 u28 28),(R u1 Z44 1)⟩,⟨(R u65 Z847 65),Z4460,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u115 (R u99 Z1799 99) 115),Z5281,(R u115 (R u99 Z1799 99) 115),(R u115 (R u99 Z1799 99) 115)⟩,⟨(R u121 (R u115 Z2547 115) 121),Z6044,(R u121 (R u115 Z2547 115) 121),(R u121 (R u115 Z2547 115) 121)⟩⟩,⟨⟨(R u71 Z326 71),Z3707,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1082,(R Z4912 u84 84),Z1082,Z1082⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5497,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨Z2732,Z6436,Z2732,Z2732⟩⟩,⟨⟨(R u76 Z526 76),Z3878,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R Z1229 u84 84),Z5022,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2244,Z5617,Z2244,Z2244⟩,⟨(R Z2925 u104 104),Z6900,(R Z2925 u104 104),(R Z2925 u104 104)⟩⟩,⟨⟨Z679,(R Z4313 u93 93),Z679,Z679⟩,⟨(R u31 Z1555 31),(R Z5149 u84 84),(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨(R u126 Z2386 126),Z5777,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u126 Z3198 126),Z7340,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3509,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u90 Z908 90),Z4565,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u99 Z1847 99),(R Z5419 u93 93),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R Z2608 u122 122),Z6168,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u71 Z361 71),Z3739,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1121,Z4934,Z1121,Z1121⟩,⟨(R u57 Z2099 57),(R Z5525 u93 93),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2771,Z6532,Z2771,Z2771⟩⟩,⟨⟨(R u76 Z585 76),Z4084,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u90 Z1316 90),Z5045,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2273,Z5640,Z2273,Z2273⟩,⟨(R u121 Z2956 121),Z6976,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z4359,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1651,(R Z5176 u84 84),Z1651,Z1651⟩,⟨(R u63 Z2415 63),Z5811,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3317,(R Z7413 u28 28),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3378,Z7584,(R u1 Z9 1)⟩,⟨(R Z779 u12 12),(R Z4405 u93 93),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1712,(R Z5226 u93 93),Z1712,Z1712⟩,⟨(R u40 Z2459 40),Z5858,(R u40 Z2459 40),(R u40 Z2459 40)⟩⟩,⟨⟨Z261,Z3591,Z261,Z261⟩,⟨Z982,Z4639,Z982,Z982⟩,⟨(R u102 Z1903 102),Z5446,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2677,Z6264,Z2677,Z2677⟩⟩,⟨⟨Z440,Z3806,Z440,Z440⟩,⟨(R u71 Z1167 71),(R Z4975 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2162,(R Z5562 u93 93),Z2162,Z2162⟩,⟨Z2828,Z6773,Z2828,Z2828⟩⟩,⟨⟨Z615,(R Z4175 u84 84),Z615,Z615⟩,⟨(R Z1389 u95 95),(R Z5096 u84 84),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2310,Z5683,Z2310,Z2310⟩,⟨(R u121 Z3047 121),Z7062,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3427,Z7676,(R u65 Z31 65)⟩,⟨(R u76 Z802 76),Z4436,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u102 Z1751 102),Z5252,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R Z2504 u104 104),Z5980,(R Z2504 u104 104),(R Z2504 u104 104)⟩⟩,⟨⟨(R u7 Z309 7),Z3641,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1053,Z4688,Z1053,Z1053⟩,⟨(R (R u102 Z1976 102) u104 104),Z5479,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u115 Z2698 115),Z6356,(R u115 Z2698 115),(R u115 Z2698 115)⟩⟩,⟨⟨(R u90 Z485 90),Z3860,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1201,Z4996,Z1201,Z1201⟩,⟨(R u99 Z2217 99),Z5591,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u40 Z2881 40),Z6885,(R u40 Z2881 40),(R u40 Z2881 40)⟩⟩,⟨⟨Z654,Z4215,Z654,Z654⟩,⟨(R u31 Z1450 31),(R Z5120 u84 84),(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨Z2347,Z5759,Z2347,Z2347⟩,⟨(R Z3120 u122 122),Z7287,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3471,(R Z7766 u28 28),(R u65 Z64 65)⟩,⟨(R u65 Z854 65),Z4477,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z5289,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2560,Z6080,Z2560,Z2560⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z3713,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1088,(R Z4918 u84 84),Z1088,Z1088⟩,⟨(R u40 Z2047 40),(R Z5509 u93 93),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R Z2741 u61 61),Z6452,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u76 Z573 76),Z3882,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1233 u84 84),Z5027,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2250,Z5622,Z2250,Z2250⟩,⟨(R Z2929 u104 104),Z6926,(R Z2929 u104 104),(R Z2929 u104 104)⟩⟩,⟨⟨Z687,Z4320,Z687,Z687⟩,⟨(R u63 (R u31 Z1562 31) 63),(R Z5155 u84 84),(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,⟨(R u126 Z2393 126),Z5789,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7349,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3519,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z917,Z4583,Z917,Z917⟩,⟨(R u99 Z1854 99),(R Z5424 u93 93),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u115 Z2640 115),Z6184,(R u115 Z2640 115),(R u115 Z2640 115)⟩⟩,⟨⟨(R u71 Z366 71),Z3754,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1127 u94 94),Z4954,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2119 121),(R Z5530 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z2781 62),(R Z6564 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u76 Z589 76),Z4111,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5058 u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u76 Z2278 76),Z5650,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u121 Z2960 121),Z6981,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4369 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1655 u94 94) u95 95),(R Z5187 u84 84),(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨Z2428,Z5819,Z2428,Z2428⟩,⟨Z3323,(R Z7449 u28 28),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3385,(R Z7594 u28 28),(R u1 Z13 1)⟩,⟨(R u76 Z785 76),(R Z4411 u93 93),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1732,(R Z5231 u93 93),Z1732,Z1732⟩,⟨(R u40 Z2472 40),Z5894,(R u40 Z2472 40),(R u40 Z2472 40)⟩⟩,⟨⟨(R Z270 u38 38),Z3611,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z992 u28 28),Z4649,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1923,Z5451,Z1923,Z1923⟩,⟨Z2681,Z6288,Z2681,Z2681⟩⟩,⟨⟨(R Z462 u12 12),Z3824,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1182,Z4981,Z1182,Z1182⟩,⟨Z2180,(R Z5568 u93 93),Z2180,Z2180⟩,⟨(R u63 Z2839 63),Z6814,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z623,(R Z4180 u84 84),Z623,Z623⟩,⟨(R Z1393 u95 95),(R (R Z5103 u84 84) u93 93),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2319 u61 61),Z5691,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u121 Z3060 121),Z7078,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨Z35,Z3443,(R Z7696 u28 28),Z35⟩,⟨(R u1 Z814 1),Z4443,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1755 102),Z5269,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u57 Z2512 57),Z6008,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z316 7),Z3668,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1073 u93 93),Z4716,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z5485,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨Z2706,Z6392,Z2706,Z2706⟩⟩,⟨⟨(R Z514 u12 12),Z3864,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1207,Z5012,Z1207,Z1207⟩,⟨(R u99 Z2223 99),Z5596,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u40 Z2890 40),Z6889,(R u40 Z2890 40),(R u40 Z2890 40)⟩⟩,⟨⟨Z663,Z4229,Z663,Z663⟩,⟨(R Z1472 u61 61),(R Z5125 u84 84),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u62 Z2358 62),Z5765,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7303,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3489,Z7849,(R u65 Z68 65)⟩,⟨Z868,Z4488,Z868,Z868⟩,⟨(R u40 Z1831 40),Z5296,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2582,Z6108,Z2582,Z2582⟩⟩,⟨⟨(R u7 Z337 7),Z3726,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1100,Z4924,Z1100,Z1100⟩,⟨(R u40 (R Z2054 u38 38) 40),(R Z5514 u93 93),(R u40 (R Z2054 u38 38) 40),(R u40 (R Z2054 u38 38) 40)⟩,⟨Z2755,Z6488,Z2755,Z2755⟩⟩,⟨⟨(R u76 Z577 76),Z3914,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u57 Z1251 57),Z5033,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2259,Z5628,Z2259,Z2259⟩,⟨(R u57 Z2939 57),(R Z6936 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z699 u94 94),Z4336,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u63 (R u31 Z1571 31) 63),(R Z5162 u84 84),(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨(R u63 Z2404 63),Z5794,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7359 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3525,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R Z941 u51 51),Z4600,(R Z941 u51 51),(R Z941 u51 51)⟩,⟨Z1864,(R Z5429 u93 93),Z1864,Z1864⟩,⟨(R u115 (R u99 Z2645 99) 115),Z6212,(R u115 (R u99 Z2645 99) 115),(R u115 (R u99 Z2645 99) 115)⟩⟩,⟨⟨(R u1 Z389 1),Z3762,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1135 7),Z4959,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2126 121),(R Z5545 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z2800 126),Z6628,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4131 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5065 u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2282,Z5666,Z2282,Z2282⟩,⟨(R (R u121 Z2964 121) u122 122),Z6990,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4383 u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1666 1),Z5210,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2434,Z5825,Z2434,Z2434⟩,⟨Z3335,Z7485,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3412,(R Z7633 u28 28),(R u1 Z18 1)⟩,⟨(R u76 Z791 76),(R Z4416 u93 93),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u102 Z1739 102),Z5237,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2486,Z5942,Z2486,Z2486⟩⟩,⟨⟨Z290,Z3617,Z290,Z290⟩,⟨Z1023,Z4667,Z1023,Z1023⟩,⟨(R u102 Z1960 102),Z5466,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2685,Z6304,Z2685,Z2685⟩⟩,⟨⟨(R u90 Z472 90),Z3829,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1191,Z4985,Z1191,Z1191⟩,⟨(R Z2187 u122 122),(R Z5574 u93 93),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z2854,(R Z6840 u28 28),Z2854,Z2854⟩⟩,⟨⟨Z638,Z4195,Z638,Z638⟩,⟨(R u76 Z1426 76),(R (R Z5109 u84 84) u93 93),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2332,Z5702,Z2332,Z2332⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7133 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3451,(R Z7744 u28 28),(R u1 Z39 1)⟩,⟨(R u1 Z830 1),Z4453,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1762,Z5274,Z1762,Z1762⟩,⟨(R u121 Z2538 121),Z6028,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z321 71),Z3691,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1077,(R Z4906 u84 84),Z1077,Z1077⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5491,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨Z2722,Z6408,Z2722,Z2722⟩⟩,⟨⟨Z519,Z3874,Z519,Z519⟩,⟨Z1222,Z5017,Z1222,Z1222⟩,⟨(R u99 Z2233 99),Z5611,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z2911,Z6895,Z2911,Z2911⟩⟩,⟨⟨Z675,Z4243,Z675,Z675⟩,⟨(R u62 Z1515 62),(R Z5132 u84 84),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2377 126),Z5771,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u62 Z3193 62),Z7332,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3501,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u90 Z895 90),Z4553,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u40 Z1836 40),Z5307,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2590,Z6128,Z2590,Z2590⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z3733,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1105,Z4929,Z1105,Z1105⟩,⟨(R u57 Z2086 57),(R Z5519 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2766,Z6512,Z2766,Z2766⟩⟩,⟨⟨(R u76 Z581 76),(R Z4068 u93 93),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5039,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2268 u12 12),Z5634,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u57 Z2947 57),Z6957,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z704 u94 94),Z4344,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u31 Z1614 31),(R Z5169 u84 84),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨Z2408,Z5800,Z2408,Z2408⟩,⟨(R u126 Z3304 126),Z7384,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3531,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u115 Z961 115),Z4616,(R u115 Z961 115),(R u115 Z961 115)⟩,⟨Z1888,Z5435,Z1888,Z1888⟩,⟨(R u115 (R u99 Z2651 99) 115),Z6232,(R u115 (R u99 Z2651 99) 115),(R u115 (R u99 Z2651 99) 115)⟩⟩,⟨⟨(R u65 Z418 65),Z3778,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u31 (R u7 Z1143 7) 31),Z4964,(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2141,(R Z5551 u93 93),Z2141,Z2141⟩,⟨(R u126 Z2809 126),Z6672,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u76 Z597 76),(R Z4137 u84 84),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u31 Z1360 31),(R Z5071 u84 84),(R u31 Z1360 31),(R u31 Z1360 31)⟩,⟨(R u76 Z2286 76),Z5672,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3018,(R Z6999 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z746 71),(R Z4391 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1692 65),Z5215,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2449,Z5835,Z2449,Z2449⟩,⟨Z3353,Z7508,Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3373,(R Z7529 u28 28),(R u1 Z5 1)⟩,⟨Z762,(R Z4397 u93 93),Z762,Z762⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5222 u93 93),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2454,Z5848,Z2454,Z2454⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3548,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z976,Z4627,Z976,Z976⟩,⟨(R u102 Z1899 102),Z5441,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u115 (R u99 Z2659 99) 115),Z6248,(R u115 (R u99 Z2659 99) 115),(R u115 (R u99 Z2659 99) 115)⟩⟩,⟨⟨(R u65 Z428 65),Z3801,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1158 71),(R Z4971 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2159,(R Z5557 u93 93),Z2159,Z2159⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6712,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨Z605,(R Z4160 u84 84),Z605,Z605⟩,⟨Z1377,(R Z5093 u84 84),Z1377,Z1377⟩,⟨Z2297,Z5678,Z2297,Z2297⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7035,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3422,(R Z7650 u28 28),(R u65 Z28 65)⟩,⟨Z799,Z4431,Z799,Z799⟩,⟨Z1746,Z5243,Z1746,Z1746⟩,⟨(R Z2501 u104 104),Z5968,(R Z2501 u104 104),(R Z2501 u104 104)⟩⟩,⟨⟨(R u7 Z302 7),Z3633,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1046,Z4683,Z1046,Z1046⟩,⟨(R (R u102 Z1973 102) u104 104),Z5474,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u115 Z2694 115),Z6344,(R u115 Z2694 115),(R u115 Z2694 115)⟩⟩,⟨⟨(R u76 Z481 76),Z3854,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1198,Z4993,Z1198,Z1198⟩,⟨Z2212,Z5588,Z2212,Z2212⟩,⟨(R u115 Z2864 115),Z6861,(R u115 Z2864 115),(R u115 Z2864 115)⟩⟩,⟨⟨(R Z651 u93 93),Z4203,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5117 u84 84),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2344,Z5755,Z2344,Z2344⟩,⟨Z3115,(R Z7205 u28 28),Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3458,(R Z7763 u28 28),(R u1 Z45 1)⟩,⟨(R u65 Z849 65),Z4461,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u115 (R u99 Z1803 99) 115),Z5285,(R u115 (R u99 Z1803 99) 115),(R u115 (R u99 Z1803 99) 115)⟩,⟨(R u121 (R u115 Z2548 115) 121),Z6052,(R u121 (R u115 Z2548 115) 121),(R u121 (R u115 Z2548 115) 121)⟩⟩,⟨⟨(R u71 Z330 71),Z3708,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1084,(R Z4913 u84 84),Z1084,Z1084⟩,⟨(R u71 Z2023 71),Z5503,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2735,Z6440,Z2735,Z2735⟩⟩,⟨⟨(R u76 Z529 76),Z3879,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1230 u84 84),Z5023,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2245,Z5618,Z2245,Z2245⟩,⟨Z2926,Z6917,Z2926,Z2926⟩⟩,⟨⟨Z680,(R Z4315 u93 93),Z680,Z680⟩,⟨(R u63 (R u31 Z1557 31) 63),(R Z5150 u84 84),(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨(R u126 (R u102 Z2388 102) 126),Z5783,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨(R u126 Z3201 126),Z7341,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3510,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z909,Z4567,Z909,Z909⟩,⟨(R u99 Z1848 99),(R Z5421 u93 93),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R Z2610 u122 122),Z6172,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u71 Z362 71),Z3741,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1123 u94 94),Z4935,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2112 121),(R Z5526 u93 93),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2772,(R Z6548 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u76 Z586 76),Z4092,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u90 Z1317 90),Z5051,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2274,Z5641,Z2274,Z2274⟩,⟨(R u121 Z2957 121),Z6978,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z714 7),Z4360,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1652,(R Z5179 u84 84),Z1652,Z1652⟩,⟨(R u63 Z2418 63),Z5812,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3318,Z7433,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3380,(R Z7589 u28 28),(R u1 Z10 1)⟩,⟨(R Z780 u12 12),(R Z4407 u93 93),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1715,(R Z5227 u93 93),Z1715,Z1715⟩,⟨Z2461,Z5860,Z2461,Z2461⟩⟩,⟨⟨Z264,Z3596,Z264,Z264⟩,⟨Z983,Z4640,Z983,Z983⟩,⟨(R u102 Z1905 102),Z5447,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2678,Z6272,Z2678,Z2678⟩⟩,⟨⟨Z447,Z3808,Z447,Z447⟩,⟨(R u71 Z1171 71),(R Z4976 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2164,(R Z5563 u93 93),Z2164,Z2164⟩,⟨Z2829,(R Z6796 u28 28),Z2829,Z2829⟩⟩,⟨⟨Z618,(R Z4176 u84 84),Z618,Z618⟩,⟨(R Z1390 u95 95),(R Z5099 u84 84),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2313,Z5685,Z2313,Z2313⟩,⟨(R u121 Z3048 121),Z7064,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3428,(R Z7691 u28 28),(R u65 Z32 65)⟩,⟨(R u76 Z803 76),Z4439,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1752,Z5255,Z1752,Z1752⟩,⟨(R Z2505 u104 104),Z5984,(R Z2505 u104 104),(R Z2505 u104 104)⟩⟩,⟨⟨(R u7 Z310 7),Z3661,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1056,Z4711,Z1056,Z1056⟩,⟨Z1977,Z5481,Z1977,Z1977⟩,⟨(R u115 Z2700 115),Z6360,(R u115 Z2700 115),(R u115 Z2700 115)⟩⟩,⟨⟨(R u90 Z486 90),Z3861,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1203,Z4998,Z1203,Z1203⟩,⟨Z2219,Z5592,Z2219,Z2219⟩,⟨(R u40 Z2884 40),Z6886,(R u40 Z2884 40),(R u40 Z2884 40)⟩⟩,⟨⟨Z655,Z4219,Z655,Z655⟩,⟨(R u31 Z1458 31),(R Z5121 u84 84),(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨Z2348,Z5761,Z2348,Z2348⟩,⟨(R Z3121 u122 122),Z7289,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3472,(R Z7767 u28 28),(R u65 Z65 65)⟩,⟨(R u65 Z856 65),Z4484,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1818,Z5290,Z1818,Z1818⟩,⟨Z2572,Z6092,Z2572,Z2572⟩⟩,⟨⟨Z334,Z3716,Z334,Z334⟩,⟨Z1097,(R Z4919 u84 84),Z1097,Z1097⟩,⟨(R u40 Z2050 40),(R Z5511 u93 93),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R Z2743 u61 61),(R Z6456 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u76 Z574 76),Z3883,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1234 u84 84),Z5029,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2253,Z5623,Z2253,Z2253⟩,⟨(R Z2930 u104 104),Z6928,(R Z2930 u104 104),(R Z2930 u104 104)⟩⟩,⟨⟨Z689,Z4324,Z689,Z689⟩,⟨(R u63 (R u31 Z1563 31) 63),(R Z5157 u84 84),(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z5790,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨(R u63 (R u31 Z3229 31) 63),Z7350,(R u63 (R u31 Z3229 31) 63),(R u63 (R u31 Z3229 31) 63)⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3521,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z922,Z4584,Z922,Z922⟩,⟨Z1858,(R Z5425 u93 93),Z1858,Z1858⟩,⟨(R u115 (R u99 Z2642 99) 115),Z6188,(R u115 (R u99 Z2642 99) 115),(R u115 (R u99 Z2642 99) 115)⟩⟩,⟨⟨(R u71 Z368 71),Z3756,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1128 u94 94),Z4956,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2121 121),(R Z5542 u93 93),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u62 Z2783 62),(R Z6568 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u76 Z590 76),Z4115,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5059 u84 84) u93 93),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2279,Z5663,Z2279,Z2279⟩,⟨(R u121 Z2961 121),(R Z6982 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R Z4371 u93 93),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R (R Z1656 u94 94) u95 95),(R Z5190 u84 84),(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨Z2429,Z5820,Z2429,Z2429⟩,⟨Z3324,(R Z7451 u28 28),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3386,(R Z7595 u28 28),(R u1 Z15 1)⟩,⟨Z787,(R Z4412 u93 93),Z787,Z787⟩,⟨(R Z1734 u38 38),(R Z5232 u93 93),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2477 u64 64),Z5906,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨Z287,Z3613,Z287,Z287⟩,⟨(R Z994 u28 28),Z4651,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u102 Z1956 102),Z5452,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2682,Z6292,Z2682,Z2682⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z3825,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1183,Z4982,Z1183,Z1183⟩,⟨(R Z2183 u122 122),(R Z5569 u93 93),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u63 Z2840 63),(R Z6819 u28 28),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z625,(R Z4183 u84 84),Z625,Z625⟩,⟨(R u90 Z1421 90),(R (R Z5105 u84 84) u93 93),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2320 u61 61),Z5694,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3071,(R Z7097 u28 28),Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3445,Z7727,(R u1 Z36 1)⟩,⟨(R u1 Z817 1),Z4445,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1756 102),Z5270,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u57 Z2515 57),Z6016,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 Z317 7),Z3670,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1074 u93 93),Z4723,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u7 Z1992 7),Z5486,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2709,Z6396,Z2709,Z2709⟩⟩,⟨⟨(R Z515 u12 12),Z3866,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1210,Z5013,Z1210,Z1210⟩,⟨(R u99 Z2224 99),Z5608,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u40 Z2897 40),Z6890,(R u40 Z2897 40),(R u40 Z2897 40)⟩⟩,⟨⟨Z664,Z4231,Z664,Z664⟩,⟨(R u62 Z1504 62),(R Z5128 u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u62 Z2360 62),Z5766,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u62 Z3190 62),Z7306,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3491,Z7851,(R u65 Z69 65)⟩,⟨Z877,Z4500,Z877,Z877⟩,⟨Z1833,Z5299,Z1833,Z1833⟩,⟨Z2584,Z6112,Z2584,Z2584⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z3727,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1101,Z4925,Z1101,Z1101⟩,⟨(R u40 Z2055 40),(R Z5515 u93 93),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨Z2757,Z6492,Z2757,Z2757⟩⟩,⟨⟨(R u76 Z578 76),(R Z4052 u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u57 Z1253 57),Z5034,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2264 u12 12),Z5629,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u57 Z2940 57),Z6942,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z701 u94 94),Z4339,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u63 (R u31 Z1572 31) 63),(R Z5163 u84 84),(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩,⟨Z2405,Z5796,Z2405,Z2405⟩,⟨(R u126 Z3301 126),(R Z7360 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨Z194,Z3527,Z194,Z194⟩,⟨(R Z942 u51 51),Z4608,(R Z942 u51 51),(R Z942 u51 51)⟩,⟨(R Z1870 u104 104),Z5431,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u115 Z2646 115),Z6220,(R u115 Z2646 115),(R u115 Z2646 115)⟩⟩,⟨⟨(R u1 Z392 1),Z3763,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u31 (R u7 Z1137 7) 31),Z4960,(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R u121 Z2128 121),(R Z5547 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z2803 126),Z6660,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4132 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1341,(R Z5066 u84 84),Z1341,Z1341⟩,⟨(R u76 Z2283 76),Z5668,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6991,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4384 u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1668 1),Z5212,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2438,Z5826,Z2438,Z2438⟩,⟨Z3337,Z7488,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3413,Z7639,(R u65 Z20 65)⟩,⟨Z794,Z4421,Z794,Z794⟩,⟨Z1740,Z5238,Z1740,Z1740⟩,⟨Z2487,Z5950,Z2487,Z2487⟩⟩,⟨⟨(R u102 Z291 102),Z3618,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1027,Z4668,Z1027,Z1027⟩,⟨(R u102 Z1968 102),Z5467,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2686,Z6308,Z2686,Z2686⟩⟩,⟨⟨(R u90 Z476 90),Z3830,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1193,Z4987,Z1193,Z1193⟩,⟨(R Z2188 u122 122),(R Z5575 u93 93),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z2855,(R Z6842 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R Z646 u93 93),Z4196,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1427,(R (R Z5111 u84 84) u93 93),Z1427,Z1427⟩,⟨Z2334,Z5703,Z2334,Z2334⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7134 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3452,(R Z7746 u28 28),(R u1 Z40 1)⟩,⟨(R u65 Z840 65),Z4455,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u99 Z1793 99),Z5275,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R u121 Z2541 121),Z6032,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z322 71),Z3692,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1078,(R (R Z4907 u84 84) u93 93),Z1078,Z1078⟩,⟨(R u71 Z2018 71),Z5492,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2723,(R Z6409 u28 28),Z2723,Z2723⟩⟩,⟨⟨(R u76 Z522 76),Z3875,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1223,Z5018,Z1223,Z1223⟩,⟨Z2238,Z5613,Z2238,Z2238⟩,⟨Z2913,Z6897,Z2913,Z2913⟩⟩,⟨⟨Z676,Z4244,Z676,Z676⟩,⟨(R u62 Z1516 62),(R Z5135 u84 84),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 Z2380 126),Z5772,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7333 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3503,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z897,Z4555,Z897,Z897⟩,⟨(R u40 Z1837 40),Z5308,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2599,Z6148,Z2599,Z2599⟩⟩,⟨⟨(R u7 Z342 7),Z3735,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1108,Z4930,Z1108,Z1108⟩,⟨(R u57 Z2089 57),(R Z5522 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2767,Z6520,Z2767,Z2767⟩⟩,⟨⟨(R u76 Z582 76),Z4069,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5040,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2269,Z5635,Z2269,Z2269⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6961 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z705,Z4347,Z705,Z705⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5170 u84 84),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u63 Z2409 63),Z5803,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨(R u126 Z3305 126),Z7385,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3533,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z964 u67 67) u84 84),Z4621,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R Z1893 u38 38),Z5436,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u115 (R u99 Z2655 99) 115),Z6236,(R u115 (R u99 Z2655 99) 115),(R u115 (R u99 Z2655 99) 115)⟩⟩,⟨⟨(R u65 Z421 65),Z3780,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1145 7),(R Z4966 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2147,(R Z5552 u93 93),Z2147,Z2147⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6692,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u76 Z598 76),(R Z4139 u84 84),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1369,(R (R Z5088 u84 84) u93 93),Z1369,Z1369⟩,⟨(R u76 Z2287 76),Z5673,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7026,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4392 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1694 65),Z5216,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2450 u127 127),Z5839,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3355,Z7510,Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3375,(R Z7568 u28 28),(R u1 Z6 1)⟩,⟨Z773,(R Z4399 u93 93),Z773,Z773⟩,⟨(R u65 Z1703 65),(R Z5223 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2455,Z5850,Z2455,Z2455⟩⟩,⟨⟨Z247,Z3550,Z247,Z247⟩,⟨Z977,Z4628,Z977,Z977⟩,⟨(R u102 Z1900 102),Z5444,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u115 Z2661 115),Z6252,(R u115 Z2661 115),(R u115 Z2661 115)⟩⟩,⟨⟨(R u65 Z430 65),Z3803,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1161 71),(R Z4972 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2160,(R Z5559 u93 93),Z2160,Z2160⟩,⟨Z2825,Z6713,Z2825,Z2825⟩⟩,⟨⟨Z606,(R Z4167 u84 84),Z606,Z606⟩,⟨Z1381,(R Z5094 u84 84),Z1381,Z1381⟩,⟨Z2304,Z5680,Z2304,Z2304⟩,⟨(R u57 Z3034 57),Z7036,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3424,(R Z7651 u28 28),(R u65 Z29 65)⟩,⟨Z800,Z4432,Z800,Z800⟩,⟨(R u102 Z1749 102),Z5244,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R Z2502 u104 104),Z5972,(R Z2502 u104 104),(R Z2502 u104 104)⟩⟩,⟨⟨(R u7 Z306 7),Z3635,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1047,Z4684,Z1047,Z1047⟩,⟨(R (R u102 Z1974 102) u104 104),Z5475,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u115 Z2695 115),Z6348,(R u115 Z2695 115),(R u115 Z2695 115)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z3858,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1199,Z4994,Z1199,Z1199⟩,⟨(R Z2213 u35 35),Z5589,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R Z2875 u127 127),Z6879,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z652,Z4204,Z652,Z652⟩,⟨(R u76 Z1439 76),(R Z5118 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2345,Z5757,Z2345,Z2345⟩,⟨(R Z3118 u122 122),(R Z7217 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3469,(R Z7764 u28 28),(R u65 Z62 65)⟩,⟨(R u65 Z851 65),Z4463,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u115 (R u99 Z1805 99) 115),Z5286,(R u115 (R u99 Z1805 99) 115),(R u115 (R u99 Z1805 99) 115)⟩,⟨(R u121 Z2550 121),Z6056,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z331 71),Z3710,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1086,(R Z4914 u84 84),Z1086,Z1086⟩,⟨(R u40 Z2036 40),Z5504,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2738,Z6444,Z2738,Z2738⟩⟩,⟨⟨Z535,Z3880,Z535,Z535⟩,⟨(R Z1231 u84 84),Z5025,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2247,Z5619,Z2247,Z2247⟩,⟨(R Z2927 u104 104),Z6920,(R Z2927 u104 104),(R Z2927 u104 104)⟩⟩,⟨⟨Z682,(R Z4316 u93 93),Z682,Z682⟩,⟨(R u31 Z1558 31),(R Z5151 u84 84),(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨(R u126 Z2390 126),Z5784,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u126 Z3202 126),Z7342,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨Z164,Z3512,Z164,Z164⟩,⟨(R u90 Z910 90),Z4576,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u99 Z1852 99),(R Z5422 u93 93),(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R Z2611 u122 122),Z6176,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u71 Z363 71),Z3750,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1124 u94 94),(R Z4952 u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2115 121),(R Z5528 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 Z2774 62),(R Z6553 u28 28),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u76 Z587 76),Z4096,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u90 Z1322 90),Z5052,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u76 Z2275 76),Z5647,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u121 Z2958 121),Z6979,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4363,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1653 u94 94) u95 95),(R Z5180 u84 84),(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R u63 Z2420 63),Z5814,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3319,Z7442,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3382,(R Z7591 u28 28),(R u1 Z11 1)⟩,⟨Z782,(R Z4408 u93 93),Z782,Z782⟩,⟨Z1720,(R Z5228 u93 93),Z1720,Z1720⟩,⟨(R u40 Z2463 40),Z5869,(R u40 Z2463 40),(R u40 Z2463 40)⟩⟩,⟨⟨Z268,Z3609,Z268,Z268⟩,⟨Z986,Z4643,Z986,Z986⟩,⟨Z1909,Z5448,Z1909,Z1909⟩,⟨Z2679,Z6281,Z2679,Z2679⟩⟩,⟨⟨Z458,Z3809,Z458,Z458⟩,⟨(R u71 Z1174 71),(R Z4977 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2167,(R Z5564 u93 93),Z2167,Z2167⟩,⟨(R u63 Z2833 63),Z6802,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z620,(R Z4177 u84 84),Z620,Z620⟩,⟨Z1391,(R Z5100 u84 84),Z1391,Z1391⟩,⟨(R Z2316 u61 61),Z5687,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u121 (R u115 Z3058 115) 121),Z7067,(R u121 (R u115 Z3058 115) 121),(R u121 (R u115 Z3058 115) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3430,(R Z7694 u28 28),(R u65 Z33 65)⟩,⟨Z808,Z4440,Z808,Z808⟩,⟨Z1753,Z5256,Z1753,Z1753⟩,⟨(R Z2506 u104 104),Z5988,(R Z2506 u104 104),(R Z2506 u104 104)⟩⟩,⟨⟨(R u7 Z314 7),Z3663,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1070 u93 93),Z4712,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z5482,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z2703,(R Z6364 u28 28),Z2703,Z2703⟩⟩,⟨⟨Z493,Z3862,Z493,Z493⟩,⟨Z1205,Z4999,Z1205,Z1205⟩,⟨(R u99 Z2220 99),Z5594,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z2885,Z6887,Z2885,Z2885⟩⟩,⟨⟨Z657,Z4223,Z657,Z657⟩,⟨(R u31 Z1459 31),(R Z5123 u84 84),(R u31 Z1459 31),(R u31 Z1459 31)⟩,⟨(R u62 Z2351 62),Z5762,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R Z3123 u122 122),Z7295,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3475,(R Z7768 u28 28),(R u65 Z66 65)⟩,⟨Z859,Z4485,Z859,Z859⟩,⟨(R u40 Z1829 40),Z5292,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2576,Z6100,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z335 7),Z3722,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1098,Z4922,Z1098,Z1098⟩,⟨(R u40 (R Z2052 u38 38) 40),(R Z5512 u93 93),(R u40 (R Z2052 u38 38) 40),(R u40 (R Z2052 u38 38) 40)⟩,⟨(R Z2744 u61 61),Z6472,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u76 Z575 76),Z3884,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1235,Z5030,Z1235,Z1235⟩,⟨Z2254,Z5625,Z2254,Z2254⟩,⟨(R u57 Z2935 57),Z6929,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z693,Z4332,Z693,Z693⟩,⟨(R u31 Z1564 31),(R Z5158 u84 84),(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨Z2401,Z5792,Z2401,Z2401⟩,⟨(R u63 (R u31 Z3230 31) 63),(R Z7356 u28 28),(R u63 (R u31 Z3230 31) 63),(R u63 (R u31 Z3230 31) 63)⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3522,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z938,Z4596,Z938,Z938⟩,⟨Z1859,(R Z5427 u93 93),Z1859,Z1859⟩,⟨(R u115 Z2643 115),Z6192,(R u115 Z2643 115),(R u115 Z2643 115)⟩⟩,⟨⟨(R Z386 u104 104),Z3759,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1129,Z4957,Z1129,Z1129⟩,⟨(R u121 Z2123 121),(R Z5543 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 Z2787 62),Z6608,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u76 Z591 76),Z4116,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5060 u84 84),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2280,Z5664,Z2280,Z2280⟩,⟨(R u121 Z2962 121),Z6988,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4372 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1658 u94 94),(R Z5208 u93 93),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2431,Z5821,Z2431,Z2431⟩,⟨Z3326,Z7483,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3388,(R Z7596 u28 28),(R u1 Z16 1)⟩,⟨Z788,(R Z4413 u93 93),Z788,Z788⟩,⟨(R Z1735 u38 38),(R Z5233 u93 93),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2481,Z5910,Z2481,Z2481⟩⟩,⟨⟨(R u102 Z288 102),Z3615,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z995 u28 28),Z4652,(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u102 Z1957 102),Z5464,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2683,Z6296,Z2683,Z2683⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z3827,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1187,Z4983,Z1187,Z1187⟩,⟨(R Z2185 u122 122),(R Z5570 u93 93),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R Z2848 u51 51),(R Z6829 u28 28),(R Z2848 u51 51),(R Z2848 u51 51)⟩⟩,⟨⟨Z626,(R Z4184 u84 84),Z626,Z626⟩,⟨(R u90 (R u76 Z1423 76) 90),(R (R Z5107 u84 84) u93 93),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R Z2321 u61 61),Z5695,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R Z3092 u64 64),Z7114,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3446,Z7728,(R u1 Z37 1)⟩,⟨(R u1 Z823 1),Z4447,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1757 102),Z5271,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u57 Z2516 57),Z6020,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u71 Z318 71),Z3689,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1075 u93 93),Z4724,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u7 Z1993 7),Z5488,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2718 u84 84),Z6400,(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨(R Z517 u12 12),Z3868,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1212,Z5014,Z1212,Z1212⟩,⟨(R u99 Z2226 99),Z5609,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R Z2900 u64 64),(R Z6891 u28 28),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z665,Z4239,Z665,Z665⟩,⟨(R u62 Z1509 62),(R Z5129 u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2364 62),Z5768,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u62 Z3191 62),Z7316,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3498,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z885 u26 26),Z4504,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1834,Z5300,Z1834,Z1834⟩,⟨Z2585,Z6120,Z2585,Z2585⟩⟩,⟨⟨(R u7 Z339 7),Z3729,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1102,Z4927,Z1102,Z1102⟩,⟨(R u40 (R Z2056 u38 38) 40),(R Z5517 u93 93),(R u40 (R Z2056 u38 38) 40),(R u40 (R Z2056 u38 38) 40)⟩,⟨Z2761,(R Z6493 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u76 Z579 76),Z4064,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u57 Z1254 57),Z5036,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2266 u12 12),Z5630,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u57 Z2945 57),Z6945,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z702 u94 94),Z4340,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u31 Z1574 31),(R Z5165 u84 84),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨Z2406,Z5798,Z2406,Z2406⟩,⟨(R u126 Z3302 126),(R Z7361 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3528,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z943 u51 51),Z4611,(R Z943 u51 51),(R Z943 u51 51)⟩,⟨Z1871,Z5433,Z1871,Z1871⟩,⟨(R u115 (R u99 Z2647 99) 115),Z6224,(R u115 (R u99 Z2647 99) 115),(R u115 (R u99 Z2647 99) 115)⟩⟩,⟨⟨(R u1 Z398 1),Z3775,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1139 7),Z4962,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2131,(R Z5548 u93 93),Z2131,Z2131⟩,⟨(R u126 (R u102 Z2806 102) 126),Z6664,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4135 u84 84) u93 93),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u31 Z1353 31),(R Z5067 u84 84),(R u31 Z1353 31),(R u31 Z1353 31)⟩,⟨(R u76 Z2284 76),Z5669,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6995 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4388 u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1669 1),Z5213,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2440,Z5832,Z2440,Z2440⟩,⟨Z3351,(R Z7491 u28 28),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3415,Z7641,(R u65 Z21 65)⟩,⟨(R u76 Z795 76),Z4423,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1741,Z5239,Z1741,Z1741⟩,⟨Z2490,Z5956,Z2490,Z2490⟩⟩,⟨⟨(R u102 Z292 102),Z3619,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1032,Z4679,Z1032,Z1032⟩,⟨(R u102 Z1969 102),Z5470,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2689 u51 51),Z6328,(R Z2689 u51 51),(R Z2689 u51 51)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z3833,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1194,Z4988,Z1194,Z1194⟩,⟨Z2189,(R Z5581 u93 93),Z2189,Z2189⟩,⟨(R u115 Z2857 115),(R Z6846 u28 28),(R u115 Z2857 115),(R u115 Z2857 115)⟩⟩,⟨⟨Z647,(R Z4197 u93 93),Z647,Z647⟩,⟨(R u76 Z1430 76),(R (R Z5112 u84 84) u93 93),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2336,Z5705,Z2336,Z2336⟩,⟨Z3103,(R Z7135 u28 28),Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3454,(R Z7756 u28 28),(R u1 Z41 1)⟩,⟨(R u65 Z843 65),Z4456,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u115 (R u99 Z1794 99) 115),Z5278,(R u115 (R u99 Z1794 99) 115),(R u115 (R u99 Z1794 99) 115)⟩,⟨(R u121 Z2542 121),Z6036,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z324 71),Z3694,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1079,(R Z4908 u84 84),Z1079,Z1079⟩,⟨(R u71 Z2019 71),Z5495,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2729,(R Z6412 u28 28),Z2729,Z2729⟩⟩,⟨⟨(R u76 Z523 76),Z3876,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1224,Z5019,Z1224,Z1224⟩,⟨Z2242,Z5614,Z2242,Z2242⟩,⟨Z2917,Z6898,Z2917,Z2917⟩⟩,⟨⟨Z677,Z4247,Z677,Z677⟩,⟨(R u62 Z1520 62),(R Z5136 u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z5775,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨(R u126 Z3195 126),Z7337,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3505,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u90 Z899 90),Z4556,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1838,Z5310,Z1838,Z1838⟩,⟨Z2602,Z6156,Z2602,Z2602⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z3737,(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1114,Z4931,Z1114,Z1114⟩,⟨(R u57 Z2093 57),(R Z5523 u93 93),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2769,Z6524,Z2769,Z2769⟩⟩,⟨⟨(R u76 Z583 76),Z4071,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u121 Z1276 121),Z5043,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2270,Z5636,Z2270,Z2270⟩,⟨(R u121 Z2954 121),(R Z6972 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z707 7),Z4348,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1649,(R Z5172 u84 84),Z1649,Z1649⟩,⟨(R u63 Z2411 63),Z5804,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨(R u126 Z3306 126),Z7392,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3534,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z971,Z4623,Z971,Z971⟩,⟨(R Z1894 u38 38),Z5437,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u115 (R u99 Z2656 99) 115),Z6240,(R u115 (R u99 Z2656 99) 115),(R u115 (R u99 Z2656 99) 115)⟩⟩,⟨⟨(R u65 Z422 65),Z3782,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R Z4967 u93 93),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2151,(R Z5553 u93 93),Z2151,Z2151⟩,⟨(R u126 Z2813 126),Z6700,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z599,(R Z4140 u84 84),Z599,Z599⟩,⟨Z1370,(R Z5089 u84 84),Z1370,Z1370⟩,⟨(R u76 Z2288 76),Z5674,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u57 Z3021 57),Z7031,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z754 u95 95),(R Z4393 u93 93),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u65 Z1695 65),Z5218,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2451 u127 127),Z5840,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3357,(R Z7512 u28 28),Z3357,Z3357⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44385 ok44385)
