import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s28615 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 128649974218763) (lf 57349) (lf 57349)) (node (lf 125355869642914) (lf 17046683738) (lf 125355869642914) (lf 125355869642914)) (node (lf 1044945627757707400) (lf 666609718919331852) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 958565) (lf 999900283084193824) (lf 958565) (lf 958565))) (node (node (lf 13490004101) (lf 1053942375476805643) (lf 13490004101) (lf 13490004101)) (node (lf 1450033) (lf 125351037239348) (lf 1450033) (lf 1450033)) (node (lf 52232641372183) (lf 7305766411889671651336) (lf 52232641372183) (lf 52232641372183)) (node (lf 3383707) (lf 999900283755282474) (lf 3383707) (lf 3383707))) (node (node (lf 1204243) (lf 1144040758518464614) (lf 1204243) (lf 1204243)) (node (lf 11585104751532957909018) (lf 1035930175722405946) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 128108474179749) (lf 7453250294686092181516) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391797) (lf 8781650087062056714310) (lf 3391797) (lf 3391797))) (node (node (lf 85232590957989897410068490) (lf 622644) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235342531) (lf 125351037157452) (lf 15235342531) (lf 15235342531)) (node (lf 109412288167125515646877738) (lf 8781370837496880168982) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3391845))) (node (node (node (lf 1335429) (lf 1105996) (lf 1335429) (lf 1335429)) (node (lf 8486322024707295297670) (lf 819749695282135084) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5167996997) (lf 5903588682303826657288) (lf 5167996997) (lf 5167996997)) (node (lf 17114783975) (lf 8191327234213792120864) (lf 17114783975) (lf 17114783975))) (node (node (lf 42334217674757) (lf 1116998270033264704) (lf 42334217674757) (lf 42334217674757)) (node (lf 12550856883) (lf 8486367065097252634678) (lf 12550856883) (lf 12550856883)) (node (lf 50033349713947) (lf 8781650052977196253192) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293455) (lf 8191327243009885143088) (lf 3293455) (lf 3293455))) (node (node (lf 1220629) (lf 5771788316) (lf 1220629) (lf 1220629)) (node (lf 35738356211743) (lf 1026926274868248640) (lf 35738356211743) (lf 35738356211743)) (node (lf 108203214755541699262988326) (lf 8560262104693537964044) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3375425)) (node (node (lf 6375612447) (lf 126456051843126) (lf 6375612447) (lf 6375612447)) (node (lf 15369543813) (lf 1053967664244621388) (lf 15369543813) (lf 15369543813)) (node (lf 892973) (lf 1071957876451164182) (lf 892973) (lf 892973)) (lf 3424627))) (node (node (node (lf 4630585349) (lf 17046790270) (lf 4630585349) (lf 4630585349)) (node (lf 8633913991695816810634) (lf 1026915279752052780) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14966972619) (lf 8191029983444245594120) (lf 14966972619) (lf 14966972619)) (node (lf 1040507) (lf 909828290805055524) (lf 1040507) (lf 1040507))) (node (node (lf 1187975) (lf 9328869462) (lf 1187975) (lf 1187975)) (node (lf 11437512784544503578646) (lf 1053942375477067830) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14966964382) (lf 8781316788803793485836) (lf 14966964382) (lf 14966964382)) (node (lf 3391773) (lf 1044943977549987910) (lf 3391773) (lf 3391773))) (node (node (lf 100615985488019) (lf 109957605818396) (lf 100615985488019) (lf 100615985488019)) (node (lf 140200551866543) (lf 9371972915721065496640) (lf 140200551866543) (lf 140200551866543)) (node (lf 135805189808295) (lf 6493974571253223391252) (lf 135805189808295) (lf 135805189808295)) (lf 3342663)) (node (node (lf 14966841503) (lf 12885606464) (lf 14966841503) (lf 14966841503)) (node (lf 1646665) (lf 128649974775894) (lf 1646665) (lf 1646665)) (node (lf 1076488969238724782) (lf 7010483408616565243930) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3441021))) (node (node (node (lf 7231862348606289805445) (lf 5100699659) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318390243469) (lf 1144016568389681204) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728659) (lf 7010510420318724866056) (lf 1728659) (lf 1728659)) (node (lf 140204243271870) (lf 1071957877524906022) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 2214731789) (lf 136347495645195) (lf 2214731789) (lf 2214731789)) (node (lf 7010591510958326464662) (lf 864793388808405050) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15369789635) (lf 828750301761896460) (lf 15369789635) (lf 15369789635)) (node (lf 3309863) (lf 8191327250706466537534) (lf 3309863) (lf 3309863))) (node (node (lf 12416458889) (lf 11543150636) (lf 12416458889) (lf 12416458889)) (node (lf 106115288670369) (lf 1144024264971305032) (lf 106115288670369) (lf 106115288670369)) (node (lf 8121032777) (lf 7969876226739257507860) (lf 8121032777) (lf 8121032777)) (lf 3277145)) (node (node (lf 12013838499) (lf 15301640268) (lf 12013838499) (lf 12013838499)) (node (lf 7047159881) (lf 1144042956669141082) (lf 7047159881) (lf 7047159881)) (node (lf 974931) (lf 1044936278955327514) (lf 974931) (lf 974931)) (lf 3489890315)))) (node (node (node (node (lf 548869) (lf 139647305891868) (lf 548869) (lf 548869)) (node (lf 125355869642884) (lf 16643981408) (lf 125355869642884) (lf 125355869642884)) (node (lf 50033081294923) (lf 999883787524096026) (lf 50033081294923) (lf 50033081294923)) (node (lf 8121147495) (lf 7969849211738563002400) (lf 8121147495) (lf 8121147495))) (node (node (lf 106507) (lf 102259682131979) (lf 106507) (lf 106507)) (node (lf 106114751783085) (lf 837769591349788726) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332287348809) (lf 7969876220142187741192) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260681) (lf 8781623050071129653290) (lf 3260681) (lf 3260681))) (node (node (lf 5570207763) (lf 12214255644) (lf 5570207763) (lf 5570207763)) (node (lf 105015911276715) (lf 1144016568389943354) (lf 105015911276715) (lf 105015911276715)) (node (lf 125909249589412) (lf 7969786150348663422988) (lf 125909249589412) (lf 125909249589412)) (node (lf 3359031) (lf 8560289168072744091736) (lf 3359031) (lf 3359031))) (node (node (lf 18143888236565) (lf 15301640244) (lf 18143888236565) (lf 18143888236565)) (node (lf 1613893) (lf 139646433149004) (lf 1613893) (lf 1613893)) (node (lf 129207851638955) (lf 8781415873493153955862) (lf 129207851638955) (lf 129207851638955)) (lf 3457383))) (node (node (node (lf 1335431) (lf 1138774) (lf 1335431) (lf 1335431)) (node (lf 58827831861283) (lf 837764094731173932) (lf 58827831861283) (lf 58827831861283)) (node (lf 1695823) (lf 6493884492663606050824) (lf 1695823) (lf 1695823)) (node (lf 2039929) (lf 8781695102167609573408) (lf 2039929) (lf 2039929))) (node (node (lf 81000834017446539126980612) (lf 109960491647048) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550824083) (lf 8412616117599299239990) (lf 12550824083) (lf 12550824083)) (node (lf 12765696388194831515674) (lf 6051198665889813790732) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3326229) (lf 972881985465417790) (lf 3326229) (lf 3326229))) (node (node (lf 1220741) (lf 100060658843676) (lf 1220741) (lf 1220741)) (node (lf 69823216705567) (lf 105559559422016) (lf 69823216705567) (lf 69823216705567)) (node (lf 135805726957799) (lf 7010438369321756573716) (lf 135805726957799) (lf 135805726957799)) (lf 3522881)) (node (node (lf 4228112407) (lf 105565599039546) (lf 4228112407) (lf 4228112407)) (node (lf 98530627489893313900199942) (lf 1144040757645852748) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1957999) (lf 8191210135125922136086) (lf 1957999) (lf 1957999)) (lf 3375481))) (node (node (node (lf 4630683653) (lf 900814492802809900) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131685) (lf 1144008871808548908) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 6272586614173472079880) (lf 16040845519) (lf 16040845519)) (node (lf 1007725) (lf 828755801064947750) (lf 1007725) (lf 1007725))) (node (node (lf 1302667) (lf 125353654517846) (lf 1302667) (lf 1302667)) (node (lf 105015777091751) (lf 1053942375477100598) (lf 105015777091751) (lf 105015777091751)) (node (lf 139652943691934) (lf 6125012663782550487052) (lf 139652943691934) (lf 139652943691934)) (node (lf 3178785) (lf 1044953873154637912) (lf 3178785) (lf 3178785))) (node (node (lf 12416376981) (lf 125351037075484) (lf 12416376981) (lf 12416376981)) (node (lf 9371810785588751548574) (lf 109957203198024) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 9076843046387410583718) (lf 7305631310497920057364) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3260747)) (node (node (lf 10625756950164884652048) (lf 139650862661696) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 40136939708425) (lf 1053967664244621398) (lf 40136939708425) (lf 40136939708425)) (node (lf 909421) (lf 8781370839695903424538) (lf 909421) (lf 909421)) (lf 3359103))) (node (node (node (lf 581639) (lf 136348770959412) (lf 581639) (lf 581639)) (node (lf 95119165653132) (lf 109957605818420) (lf 95119165653132) (lf 95119165653132)) (node (lf 1728661) (lf 8191102041038283653128) (lf 1728661) (lf 1728661)) (node (lf 3162371) (lf 7453376409769309945894) (lf 3162371) (lf 3162371))) (node (node (lf 3288473609) (lf 125351037239307) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651826838) (lf 900822185827434554) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15504007331) (lf 7969714092754625363980) (lf 15504007331) (lf 15504007331)) (node (lf 3244331) (lf 7969885260326791331908) (lf 3244331) (lf 3244331))) (node (node (lf 828750302433935496) (lf 109962706092076) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 869299194036617376) (lf 1026930672914923592) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 136904835899593) (lf 8560262109091584475156) (lf 136904835899593) (lf 136904835899593)) (lf 3440987)) (node (node (lf 15235080355) (lf 737366) (lf 15235080355) (lf 15235080355)) (node (lf 119310502125765) (lf 1053968763756265568) (lf 119310502125765) (lf 119310502125765)) (node (lf 811091) (lf 7231862355198526914592) (lf 811091) (lf 811091)) (lf 102258473926667)))) (node (node (node (node (lf 286731) (lf 1138740) (lf 286731) (lf 286731)) (node (lf 1324114369164140550) (lf 136354743648356) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 99740291179273090748661770) (lf 101166210785318) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8523800663) (lf 8781532972581023940640) (lf 8523800663) (lf 8523800663))) (node (node (lf 1155211) (lf 1053944576715079738) (lf 1155211) (lf 1155211)) (node (lf 97318457409680) (lf 8412553067204515938358) (lf 97318457409680) (lf 97318457409680)) (node (lf 1549291054346977352) (lf 7969885227341442498568) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3195149) (lf 7305766433879904206896) (lf 3195149) (lf 3195149))) (node (node (lf 12013707411) (lf 622620) (lf 12013707411) (lf 12013707411)) (node (lf 104466155454634) (lf 9371999934020294885434) (lf 104466155454634) (lf 104466155454634)) (node (lf 61029942616103) (lf 972878683977744396) (lf 61029942616103) (lf 61029942616103)) (lf 3391803)) (node (node (lf 10477894764999764770828) (lf 17046683700) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 97926681079912863791333380) (lf 136347495645260) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 129207784521898) (lf 7305703369191469744150) (lf 129207784521898) (lf 129207784521898)) (lf 3457387))) (node (node (node (lf 1597579) (lf 1138784) (lf 1597579) (lf 1597579)) (node (lf 10994736881380117200906) (lf 94563771973676) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 909391) (lf 5682263782215928414216) (lf 909391) (lf 909391)) (node (lf 1693419988130267224) (lf 828759099465662500) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 94567664820362) (lf 6443073547) (lf 94567664820362) (lf 94567664820362)) (node (lf 1387172460461703188) (lf 100061598548022) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 69825498701915) (lf 828743704692031500) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277079) (lf 891820490707484740) (lf 3277079) (lf 3277079))) (node (node (lf 10256632915856606773254) (lf 864793387331960860) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11732696719070832541726) (lf 1116998268757917760) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 135805324288167) (lf 828747003763834900) (lf 135805324288167) (lf 135805324288167)) (lf 3227973)) (node (node (lf 10805829783) (lf 12482986042) (lf 10805829783) (lf 10805829783)) (node (lf 98531217821735768159698950) (lf 6443188310) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13503584176538450182222) (lf 8781541974282720559126) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3473785))) (node (node (node (lf 11074084997) (lf 1026915279751708683) (lf 11074084997) (lf 11074084997)) (node (lf 59926403964941) (lf 100060658843700) (lf 59926403964941) (lf 59926403964941)) (node (lf 6510190609) (lf 6051252706886319079432) (lf 6510190609) (lf 6510190609)) (node (lf 14093884496544902529118) (lf 7305703377987562766374) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1433735) (lf 139646433148935) (lf 1433735) (lf 1433735)) (node (lf 135802102669463) (lf 1053942375477149750) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510288929) (lf 7010456379322219577356) (lf 6510288929) (lf 6510288929)) (node (lf 3293473) (lf 1071984267011932264) (lf 3293473) (lf 3293473))) (node (node (lf 12416376969) (lf 125351037157404) (lf 12416376969) (lf 12416376969)) (node (lf 1581121) (lf 1053952271081635912) (lf 1581121) (lf 1581121)) (node (lf 7047274597) (lf 7231916391796985692180) (lf 7047274597) (lf 7047274597)) (lf 3211601)) (node (node (lf 12953329809) (lf 13422559304) (lf 12953329809) (lf 12953329809)) (node (lf 57730333745223) (lf 125351037239386) (lf 57730333745223) (lf 57730333745223)) (node (lf 893033) (lf 7231862351899992031258) (lf 893033) (lf 893033)) (lf 3473791))) (node (node (node (lf 1630343) (lf 100061329932299) (lf 1630343) (lf 1630343)) (node (lf 12819243183) (lf 126450682921012) (lf 12819243183) (lf 12819243183)) (node (lf 1613973) (lf 7305676339897124077576) (lf 1613973) (lf 1613973)) (node (lf 3252619) (lf 8781559997477323096102) (lf 3252619) (lf 3252619))) (node (node (lf 401425) (lf 136348770959456) (lf 401425) (lf 401425)) (node (lf 16711622839) (lf 102260353368122) (lf 16711622839) (lf 16711622839)) (node (lf 55531981545509) (lf 7010501415318493364236) (lf 55531981545509) (lf 55531981545509)) (node (lf 3440941) (lf 8560262135479863541828) (lf 3440941) (lf 3440941))) (node (node (lf 972878685320429704) (lf 125355869110316) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 5033730115) (lf 1144024264971386952) (lf 5033730115) (lf 5033730115)) (node (lf 136355080077512) (lf 7010456384819777716246) (lf 136355080077512) (lf 136355080077512)) (lf 3244383)) (node (node (lf 1351717) (lf 15704342614) (lf 1351717) (lf 1351717)) (node (lf 119310502125705) (lf 1144050653250650208) (lf 119310502125705) (lf 119310502125705)) (node (lf 2023651) (lf 7231916398394055458848) (lf 2023651) (lf 2023651)) (lf 9328754716)))) (node (node (node (node (lf 548899) (lf 12483387450) (lf 548899) (lf 548899)) (node (lf 819750800901554310) (lf 139653412798566) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 113263322349706) (lf 1071978764957499486) (lf 113263322349706) (lf 113263322349706)) (node (lf 7986667575) (lf 8560181050895361425440) (lf 7986667575) (lf 7986667575))) (node (node (lf 1155085) (lf 105559156588555) (lf 1155085) (lf 1155085)) (node (lf 3691421747) (lf 864791189114060854) (lf 3691421747) (lf 3691421747)) (node (lf 1777865) (lf 8191264170624869285896) (lf 1777865) (lf 1777865)) (node (lf 3162383) (lf 8781532981377116962864) (lf 3162383) (lf 3162383))) (node (node (lf 14161207443) (lf 15301640220) (lf 14161207443) (lf 14161207443)) (node (lf 855786745484361882) (lf 8412616123096857378880) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 61029808136231) (lf 7969885229540465754124) (lf 61029808136231) (lf 61029808136231)) (lf 3244351)) (node (node (lf 1302559) (lf 12214435894) (lf 1302559) (lf 1302559)) (node (lf 15369543875) (lf 128649974775884) (lf 15369543875) (lf 15369543875)) (node (lf 7315742797) (lf 891813891356016662) (lf 7315742797) (lf 7315742797)) (lf 3457393))) (node (node (node (lf 7158066364012550996100) (lf 15704342539) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129205167038635) (lf 1035922479140929580) (lf 129205167038635) (lf 129205167038635)) (node (lf 6375989319) (lf 7010438362724686807048) (lf 6375989319) (lf 6375989319)) (node (lf 136905708339384) (lf 7969786163542802956324) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 253963) (lf 128652189450316) (lf 253963) (lf 253963)) (node (lf 34638307680295) (lf 1053942375476985910) (lf 34638307680295) (lf 34638307680295)) (node (lf 69825364451415) (lf 7453151215494289850380) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195163) (lf 1044942878038360132) (lf 3195163) (lf 3195163))) (node (node (lf 84023517546408279781031942) (lf 1026926274868150300) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 140200686117047) (lf 1026926274868412480) (lf 140200686117047) (lf 140200686117047)) (node (lf 127008828350631) (lf 7969687075554907602964) (lf 127008828350631) (lf 127008828350631)) (lf 3211591)) (node (node (lf 12819095707) (lf 136351925076026) (lf 12819095707) (lf 12819095707)) (node (lf 8486430125394151096454) (lf 136347495645270) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 140203773485231) (lf 6125039693076896153626) (lf 140203773485231) (lf 140203773485231)) (lf 3219847))) (node (node (node (lf 13221601413) (lf 100059182432267) (lf 13221601413) (lf 13221601413)) (node (lf 11068532857727317475340) (lf 102259682132020) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1728595) (lf 7010501413119470108680) (lf 1728595) (lf 1728595)) (node (lf 140204310388927) (lf 909828290939273254) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1695919) (lf 9328918618) (lf 1695919) (lf 1695919)) (node (lf 105015642742935) (lf 9371981917422762115126) (lf 105015642742935) (lf 105015642742935)) (node (lf 7181475939) (lf 6051252709085342334988) (lf 7181475939) (lf 7181475939)) (node (lf 3162407) (lf 7969885257028256448574) (lf 3162407) (lf 3162407))) (node (node (lf 12416458901) (lf 125351037239324) (lf 12416458901) (lf 12416458901)) (node (lf 175926222913568) (lf 109957605933128) (lf 175926222913568) (lf 175926222913568)) (node (lf 66527500755017) (lf 999900282278887444) (lf 66527500755017) (lf 66527500755017)) (lf 3408215)) (node (node (lf 2885984291) (lf 136352864600136) (lf 2885984291) (lf 2885984291)) (node (lf 7047028805) (lf 139646433230938) (lf 7047028805) (lf 7047028805)) (node (lf 1657385143260479536) (lf 8781415875692177211418) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 136348770959367))) (node (node (node (lf 9740205138888510980100) (lf 100064887046198) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16040452267) (lf 126450683002932) (lf 16040452267) (lf 16040452267)) (node (lf 52232775720983) (lf 891813890416492552) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326211) (lf 7010555475006696325162) (lf 3326211) (lf 3326211))) (node (node (lf 10805715081) (lf 1117018061242564708) (lf 10805715081) (lf 10805715081)) (node (lf 34638576115755) (lf 1035930175722324026) (lf 34638576115755) (lf 34638576115755)) (node (lf 107598678076773038304034852) (lf 7305658327697637818380) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3244337) (lf 8191327255104513048646) (lf 3244337) (lf 3244337))) (node (node (lf 50031738740763) (lf 12214255668) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161584323) (lf 9150639012831959007304) (lf 14161584323) (lf 14161584323)) (node (lf 61030076604459) (lf 7305631311597431685142) (lf 61030076604459) (lf 61030076604459)) (lf 3440993)) (node (node (lf 10773348923200854310916) (lf 15301640282) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 128106595131529) (lf 9150639029324633423974) (lf 128106595131529) (lf 128106595131529)) (node (lf 1859763) (lf 8781442900588476366880) (lf 1859763) (lf 1859763)) (lf 9328869404))))) (node (node (node (node (node (lf 90117) (lf 128652189450268) (lf 90117) (lf 90117)) (node (lf 1026915284114751620) (lf 15301640288) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1044953874296258696) (lf 720652914045222924) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 958517) (lf 1044936279357980704) (lf 958517) (lf 958517))) (node (node (lf 13490069641) (lf 1053942377691824182) (lf 13490069641) (lf 13490069641)) (node (lf 4362477613) (lf 139646433230900) (lf 4362477613) (lf 4362477613)) (node (lf 103367511432038939215151174) (lf 7453340364479616499720) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3178761) (lf 1044936280029069354) (lf 3178761) (lf 3178761))) (node (node (lf 1543675923) (lf 1117021359777448042) (lf 1543675923) (lf 1543675923)) (node (lf 11585104751532957843482) (lf 1144016568389910586) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 127558718603460) (lf 7010555458514021908492) (lf 127558718603460) (lf 127558718603460)) (node (lf 3424565) (lf 8191327257303536304202) (lf 3424565) (lf 3424565))) (node (node (lf 86871821664394) (lf 704564) (lf 86871821664394) (lf 86871821664394)) (node (lf 14161633475) (lf 126450683002956) (lf 14161633475) (lf 14161633475)) (node (lf 131407411962059) (lf 828753600967917590) (lf 131407411962059) (lf 131407411962059)) (lf 3424613))) (node (node (node (lf 1597573) (lf 1138764) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 819749696624312364) (lf 1400875) (lf 1400875)) (node (lf 5167996941) (lf 6051162634893771505672) (lf 5167996941) (lf 5167996941)) (node (lf 17114783927) (lf 8560262115688654241824) (lf 17114783927) (lf 17114783927))) (node (node (lf 42334217805837) (lf 1144019866924613643) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282388643) (lf 8633941017687197483062) (lf 12282388643) (lf 12282388643)) (node (lf 12765696389844703002698) (lf 5534689831825006821388) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3326223) (lf 8560262124484747264048) (lf 3326223) (lf 3326223))) (node (node (lf 29139004465171) (lf 125351036878876) (lf 29139004465171) (lf 29139004465171)) (node (lf 69823350956087) (lf 1035933474257207360) (lf 69823350956087) (lf 69823350956087)) (node (lf 131407277777123) (lf 8781695091172493295628) (lf 131407277777123) (lf 131407277777123)) (lf 3408193)) (node (node (lf 2080595991) (lf 128655075131446) (lf 2080595991) (lf 2080595991)) (node (lf 1026930679425286276) (lf 1117018059967332428) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315693645) (lf 7231979443291280621590) (lf 7315693645) (lf 7315693645)) (lf 3473779))) (node (node (node (lf 1409392645) (lf 94561490010123) (lf 1409392645) (lf 1409392645)) (node (lf 8633913990596238000266) (lf 1035922479141011500) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16040714443) (lf 5903651732698609958920) (lf 16040714443) (lf 16040714443)) (node (lf 1007723) (lf 999900283352629284) (lf 1007723) (lf 1007723))) (node (node (lf 1302673) (lf 6443155467) (lf 1302673) (lf 1302673)) (node (lf 11437512780695877238806) (lf 1144014369366655030) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 17047478430) (lf 6493929530858903093260) (lf 17047478430) (lf 17047478430)) (node (lf 3440925) (lf 1071965575314260038) (lf 3440925) (lf 3440925))) (node (node (lf 819742003734659206) (lf 1026930672914726940) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 140200551833759) (lf 9371981922920320254016) (lf 140200551833759) (lf 140200551833759)) (node (lf 9076870068535266394310) (lf 828750302298767380) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3162443)) (node (node (lf 1318945) (lf 12885688384) (lf 1318945) (lf 1318945)) (node (lf 4899528773) (lf 136347495694422) (lf 4899528773) (lf 4899528773)) (node (lf 1144045712696787118) (lf 7231844337501482516506) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3473789))) (node (node (node (lf 73735) (lf 5771788299) (lf 73735) (lf 73735)) (node (lf 96768634470564) (lf 105558217064500) (lf 96768634470564) (lf 96768634470564)) (node (lf 1777875) (lf 7231871349203642138632) (lf 1777875) (lf 1777875)) (node (lf 140204243140798) (lf 7305766428382346068006) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 3288473613) (lf 136348770959450) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651925158) (lf 864793389479493690) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15369789603) (lf 7010483400919983849484) (lf 15369789603) (lf 15369789603)) (node (lf 3326247) (lf 8560262132181328658494) (lf 3326247) (lf 3326247))) (node (node (lf 14563942537) (lf 100067101294636) (lf 14563942537) (lf 14563942537)) (node (lf 106115624272048) (lf 109957605965896) (lf 106115624272048) (lf 106115624272048)) (node (lf 136904835916005) (lf 8191237155624174780436) (lf 136904835916005) (lf 136904835916005)) (lf 3342681)) (node (node (lf 15235063971) (lf 15704342604) (lf 15235063971) (lf 15235063971)) (node (lf 5973286921) (lf 1035953265466703968) (lf 5973286921) (lf 5973286921)) (node (lf 974899) (lf 8781541976481743814682) (lf 974899) (lf 974899)) (lf 9328558108)))) (node (node (node (node (lf 155655) (lf 11543085067) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 17046683744) (lf 1368103) (lf 1368103)) (node (lf 50032947060803) (lf 792723702222815268) (lf 50032947060803) (lf 50032947060803)) (node (lf 8121147479) (lf 8191210140623480274976) (lf 8121147479) (lf 8121147479))) (node (node (lf 221195) (lf 102263910137914) (lf 221195) (lf 221195)) (node (lf 106114751766673) (lf 837769592020877366) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526963769431) (lf 8191237149027105013768) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293449) (lf 882806693846089776) (lf 3293449) (lf 3293449))) (node (node (lf 1812127763) (lf 12482723868) (lf 1812127763) (lf 1812127763)) (node (lf 105015911276699) (lf 1144016568389992506) (lf 105015911276699) (lf 105015911276699)) (node (lf 127558718357668) (lf 882806691430170636) (lf 127558718357668) (lf 127558718357668)) (node (lf 3408183) (lf 8781650096957661364312) (lf 3408183) (lf 3408183))) (node (node (lf 18143888236557) (lf 15435874356) (lf 18143888236557) (lf 18143888236557)) (node (lf 55530505150531) (lf 6443188300) (lf 55530505150531) (lf 55530505150531)) (node (lf 130857656139978) (lf 828759098526138390) (lf 130857656139978) (lf 130857656139978)) (lf 3359083))) (node (node (node (lf 1597575) (lf 1138778) (lf 1597575) (lf 1597575)) (node (lf 10994520700901422022666) (lf 9371783753541599313964) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 647243) (lf 7010393326728413020168) (lf 647243) (lf 647243)) (node (lf 13872496543863466164312) (lf 828753601907441700) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 81000834017453136398098442) (lf 1053952273296474184) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 837769598262853778) (lf 8486403093894271664182) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 104576584825607806998102042) (lf 6124985642184786214924) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3162391) (lf 999903583229689918) (lf 3162391) (lf 3162391))) (node (node (lf 1237015) (lf 100061598367772) (lf 1237015) (lf 1237015)) (node (lf 11732417495893935570974) (lf 1026926274868330560) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 131407277777095) (lf 6051225691885624573972) (lf 131407277777095) (lf 131407277777095)) (lf 3547567)) (node (node (lf 6375596055) (lf 109963645616186) (lf 6375596055) (lf 6375596055)) (node (lf 98531217785703672605851654) (lf 1117021358502264908) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449960551) (lf 8781505945485701529622) (lf 7449960551) (lf 7449960551)) (lf 3408249))) (node (node (node (lf 4630814725) (lf 94567328743468) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131661) (lf 1053936877919010860) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510190665) (lf 7010456377123196321800) (lf 6510190665) (lf 6510190665)) (node (lf 208915397509228) (lf 7305676356389798494246) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 1433739) (lf 128649974693899) (lf 1433739) (lf 1433739)) (node (lf 105015777091735) (lf 1144014369366687798) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510338137) (lf 6272586616372495335436) (lf 6510338137) (lf 6510338137)) (node (lf 3211553) (lf 1071975470918910040) (lf 3211553) (lf 3211553))) (node (node (lf 10805764233) (lf 126450682920988) (lf 10805764233) (lf 10805764233)) (node (lf 9371810785588751483038) (lf 109957605851208) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 9076870068535266164902) (lf 7969714097152671875092) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3293515)) (node (node (lf 10625756967207516225552) (lf 13422395464) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5973286983) (lf 1144039658134208598) (lf 5973286983) (lf 5973286983)) (node (lf 909417) (lf 6272631660065350516762) (lf 909417) (lf 909417)) (lf 3383707))) (node (node (node (lf 1122439) (lf 139646432870411) (lf 1122439) (lf 1122439)) (node (lf 96768634421388) (lf 5771984948) (lf 96768634421388) (lf 96768634421388)) (node (lf 1777861) (lf 8781397851398063046664) (lf 1777861) (lf 1777861)) (node (lf 3187075) (lf 8191246172719034187814) (lf 3187075) (lf 3187075))) (node (node (lf 139273) (lf 126450683084811) (lf 139273) (lf 139273)) (node (lf 9076653868811560468630) (lf 900822186498523194) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15772442819) (lf 8191075021639542636556) (lf 15772442819) (lf 15772442819)) (node (lf 3309867) (lf 8191246189211708604484) (lf 3309867) (lf 3309867))) (node (node (lf 972865490509791368) (lf 11543347244) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 106115221553312) (lf 1035937872303882312) (lf 106115221553312) (lf 106115221553312)) (node (lf 136355080093924) (lf 8781623037976501747732) (lf 136355080093924) (lf 136355080093924)) (lf 3473755)) (node (node (lf 12013887651) (lf 786518) (lf 12013887651) (lf 12013887651)) (node (lf 128106595147973) (lf 1144040757645852768) (lf 128106595147973) (lf 128106595147973)) (node (lf 811059) (lf 7453223284083444187168) (lf 811059) (lf 811059)) (lf 105557411463179)))) (node (node (node (node (lf 548875) (lf 12214255627) (lf 548875) (lf 548875)) (node (lf 10847144912192639614982) (lf 139653278580836) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99740291233317385855918090) (lf 101166210834470) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8523800631) (lf 7453376406470775062560) (lf 8523800631) (lf 8523800631))) (node (node (lf 1269899) (lf 1116994971498381370) (lf 1269899) (lf 1269899)) (node (lf 105564995960976) (lf 8486340043499488362550) (lf 105564995960976) (lf 105564995960976)) (node (lf 12691900407449987498056) (lf 8191246156226359771144) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3244301) (lf 7969849220534656024624) (lf 3244301) (lf 3244301))) (node (node (lf 14161191059) (lf 704540) (lf 14161191059) (lf 14161191059)) (node (lf 104466155454618) (lf 900825483691229248) (lf 104466155454618) (lf 104466155454618)) (node (lf 57731273252903) (lf 999900281742016524) (lf 57731273252903) (lf 57731273252903)) (lf 3522875)) (node (node (lf 1279039888305635340) (lf 102266795671606) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 11953940559313576148996) (lf 139646433181772) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1071985919098699946) (lf 7969786155846221561878) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3285391))) (node (node (node (lf 1335443) (lf 15301640203) (lf 1335443) (lf 1335443)) (node (lf 129204361732267) (lf 94564040409132) (lf 129204361732267) (lf 129204361732267)) (node (lf 5302214727) (lf 5903624711100845686792) (lf 5302214727) (lf 5302214727)) (node (lf 136905775456441) (lf 7010555471708161441828) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 94567463469188) (lf 125353654517836) (lf 94567463469188) (lf 94567463469188)) (node (lf 11363716796102272647188) (lf 100062001201206) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332690034719) (lf 7010429357724455305228) (lf 53332690034719) (lf 53332690034719)) (node (lf 3293463) (lf 909834889216999492) (lf 3293463) (lf 3293463))) (node (node (lf 10256777031044682629126) (lf 102259682131996) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106115691405495) (lf 1144019866924793920) (lf 106115691405495) (lf 106115691405495)) (node (lf 128108608413863) (lf 7010456383720266088468) (lf 128108608413863) (lf 128108608413863)) (lf 3260741)) (node (node (lf 12819112095) (lf 12483035194) (lf 12819112095) (lf 12819112095)) (node (lf 113812943986883) (lf 125351037190230) (lf 113812943986883) (lf 113812943986883)) (node (lf 140203773485287) (lf 8781623039076013375510) (lf 140203773485287) (lf 140203773485287)) (lf 3506553))) (node (node (node (lf 13221568645) (lf 1026915282369413164) (lf 13221568645) (lf 13221568645)) (node (lf 26941055082509) (lf 100061329932340) (lf 26941055082509) (lf 26941055082509)) (node (lf 630801) (lf 6125057697579801018376) (lf 630801) (lf 630801)) (node (lf 14093884496544902529086) (lf 855785095410728998) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1695879) (lf 139646433148939) (lf 1695879) (lf 1695879)) (node (lf 105015642841255) (lf 1144014369366736950) (lf 105015642841255) (lf 105015642841255)) (node (lf 1585320401457315872) (lf 7231817308207136849932) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3178789) (lf 7305793463174249873470) (lf 3178789) (lf 3178789))) (node (node (lf 14563860617) (lf 126450683002908) (lf 14563860617) (lf 14563860617)) (node (lf 35738356162593) (lf 1117002666804346952) (lf 35738356162593) (lf 35738356162593)) (node (lf 66527500755045) (lf 7305703368091958116372) (lf 66527500755045) (lf 66527500755045)) (lf 3244369)) (node (node (lf 105563922088080) (lf 125357748158536) (lf 105563922088080) (lf 105563922088080)) (node (lf 48933166964745) (lf 126450683084890) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315726385) (lf 828753601236353050) (lf 7315726385) (lf 7315726385)) (lf 3506559))) (node (node (node (lf 1122313) (lf 100064886964278) (lf 1122313) (lf 1122313)) (node (lf 16040468655) (lf 6040502324) (lf 16040468655) (lf 16040468655)) (node (lf 118761350267028) (lf 8191120055436793167880) (lf 118761350267028) (lf 118761350267028)) (node (lf 3260675) (lf 8560262118987189125158) (lf 3260675) (lf 3260675))) (node (node (lf 9731940489) (lf 139646433230859) (lf 9731940489) (lf 9731940489)) (node (lf 16711688377) (lf 102260621803578) (lf 16711688377) (lf 16711688377)) (node (lf 57731139018789) (lf 7231862344203410636812) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457325) (lf 8560289157077627813956) (lf 3457325) (lf 3457325))) (node (node (lf 972878685320413320) (lf 126455380754476) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 5033746499) (lf 9150611991234194735176) (lf 5033746499) (lf 5033746499)) (node (lf 1925227) (lf 6493974572352735019030) (lf 1925227) (lf 1925227)) (lf 3277151)) (node (node (lf 55528894275619) (lf 16643981398) (lf 55528894275619) (lf 55528894275619)) (node (lf 128106595147913) (lf 8634112179761805312100) (lf 128106595147913) (lf 128106595147913)) (node (lf 2023635) (lf 7305703374689027883040) (lf 2023635) (lf 2023635)) (lf 5771591691)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12885426187) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 136355146301546) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128656686538890) (lf 5460866824533992112136) (lf 128656686538890) (lf 128656686538890)) (node (lf 17114800375) (lf 8781541979780278698016) (lf 17114800375) (lf 17114800375))) (node (node (lf 24740957921293) (lf 105559559241739) (lf 24740957921293) (lf 24740957921293)) (node (lf 3959857203) (lf 864791189785149494) (lf 3959857203) (lf 3959857203)) (node (lf 2040025) (lf 8191327221019652587528) (lf 2040025) (lf 2040025)) (node (lf 3211535) (lf 7969885249331675054128) (lf 3211535) (lf 3211535))) (node (node (lf 12013756563) (lf 16643981340) (lf 12013756563) (lf 12013756563)) (node (lf 1564735) (lf 9150485886046581620800) (lf 1564735) (lf 1564735)) (node (lf 65427854647335) (lf 8560181039900245147660) (lf 65427854647335) (lf 65427854647335)) (lf 3277119)) (node (node (lf 2214846491) (lf 12214517814) (lf 2214846491) (lf 2214846491)) (node (lf 15369576645) (lf 136347495694412) (lf 15369576645) (lf 15369576645)) (node (lf 7315742765) (lf 972878684648833046) (lf 7315742765) (lf 7315742765)) (lf 3482023))) (node (node (node (lf 872488965) (lf 15704612970) (lf 872488965) (lf 872488965)) (node (lf 129205167022243) (lf 1053936877918847020) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449731143) (lf 7231799291609604079624) (lf 7449731143) (lf 7449731143)) (node (lf 136905708208312) (lf 8191147092427720228900) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 647199) (lf 136347495530507) (lf 647199) (lf 647199)) (node (lf 34638307581975) (lf 1144014369366573110) (lf 34638307581975) (lf 34638307581975)) (node (lf 105785658228184424395685918) (lf 7969660049559096819724) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3244315) (lf 1071964475802632260) (lf 3244315) (lf 3244315))) (node (node (lf 10671546515) (lf 1144019866924613660) (lf 10671546515) (lf 10671546515)) (node (lf 140200686117039) (lf 1035933474257371200) (lf 140200686117039) (lf 140200686117039)) (node (lf 135805726941383) (lf 6051252713483388846100) (lf 135805726941383) (lf 135805726941383)) (lf 3227975)) (node (node (lf 14966579355) (lf 139650460008506) (lf 14966579355) (lf 14966579355)) (node (lf 1035937878814244998) (lf 139646433181782) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 140203773452463) (lf 6272613645666841002010) (lf 140203773452463) (lf 140203773452463)) (lf 3375485))) (node (node (node (lf 11074183301) (lf 102258474123275) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292645) (lf 102260353220660) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107619411) (lf 7305649318299359805448) (lf 6107619411) (lf 6107619411)) (node (lf 140204310257855) (lf 972878685722574886) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 7600842271574581133446) (lf 125351037190155) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 135802505322663) (lf 9371999931821271629878) (lf 135802505322663) (lf 135802505322663)) (node (lf 7181492323) (lf 6125039685380314759180) (lf 7181492323) (lf 7181492323)) (node (lf 3211559) (lf 8191246185913173721150) (lf 3211559) (lf 3211559))) (node (node (lf 12416360585) (lf 139646433230876) (lf 12416360585) (lf 12416360585)) (node (lf 106115691389105) (lf 1026930672914841672) (lf 106115691389105) (lf 106115691389105)) (node (lf 8121032805) (lf 1044936278552674324) (lf 8121032805) (lf 8121032805)) (lf 3424599)) (node (node (lf 2886000675) (lf 704588) (lf 2886000675) (lf 2886000675)) (node (lf 4899512329) (lf 1053967664244621402) (lf 4899512329) (lf 4899512329)) (node (lf 958547) (lf 7305703371390492999706) (lf 958547) (lf 958547)) (lf 1138716))) (node (node (node (lf 1188989884648439812) (lf 1026920777309929483) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12819226791) (lf 139646433148980) (lf 12819226791) (lf 12819226791)) (node (lf 48934106488855) (lf 972878683709308936) (lf 48934106488855) (lf 48934106488855)) (node (lf 3350935) (lf 7305703380186586021930) (lf 3350935) (lf 3350935))) (node (node (lf 11879456905) (lf 1144039658134208523) (lf 11879456905) (lf 11879456905)) (node (lf 34638576050203) (lf 1053944574500241466) (lf 34638576050203) (lf 34638576050203)) (node (lf 128108474425541) (lf 8560036924712169029644) (lf 128108474425541) (lf 128108474425541)) (node (lf 3260721) (lf 8560262136579375169606) (lf 3260721) (lf 3260721))) (node (node (lf 50031738707987) (lf 12482723892) (lf 50031738707987) (lf 50031738707987)) (node (lf 15235326147) (lf 9371999941716876279880) (lf 15235326147) (lf 15235326147)) (node (lf 58830516477995) (lf 7969714098252183502870) (lf 58830516477995) (lf 58830516477995)) (lf 3490145)) (node (node (lf 125905692565667) (lf 15435874394) (lf 125905692565667) (lf 125905692565667)) (node (lf 128107668906121) (lf 9372063008604333998182) (lf 128107668906121) (lf 128107668906121)) (node (lf 1728691) (lf 882806692772347936) (lf 1728691) (lf 1728691)) (lf 6442680331))))) (node (node (node (node (node (lf 155653) (lf 136347495137291) (lf 155653) (lf 155653)) (node (lf 125355399856260) (lf 15435874400) (lf 125355399856260) (lf 125355399856260)) (node (lf 1044953874296242312) (lf 720652914447876108) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 2023543) (lf 7231979448788838760480) (lf 2023543) (lf 2023543))) (node (node (lf 900799099506311300) (lf 1116992772475125814) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4362477585) (lf 1035953265466703924) (lf 4362477585) (lf 4362477585)) (node (lf 103367511432038939215151126) (lf 8781505937789120135176) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3211529) (lf 8781532978078582079530) (lf 3211529) (lf 3211529))) (node (node (lf 1812111379) (lf 11543085084) (lf 1812111379) (lf 1812111379)) (node (lf 11585104749883086422042) (lf 102261024571450) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 127558718603428) (lf 7231916387398939181068) (lf 127558718603428) (lf 127558718603428)) (node (lf 3473717) (lf 8560262138778398425162) (lf 3473717) (lf 3473717))) (node (node (lf 102265185853578) (lf 737332) (lf 102265185853578) (lf 102265185853578)) (node (lf 15235375299) (lf 128649974693964) (lf 15235375299) (lf 15235375299)) (node (lf 131407411962027) (lf 6494019608349008805910) (lf 131407411962027) (lf 131407411962027)) (lf 3457381))) (node (node (node (lf 1138823) (lf 704519) (lf 1138823) (lf 1138823)) (node (lf 32438613270563) (lf 8633895976193365557292) (lf 32438613270563) (lf 32438613270563)) (node (lf 42336231399437) (lf 6124949611188743929864) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781943) (lf 8781623044573571514400) (lf 16577781943) (lf 16577781943))) (node (node (lf 80999653353768227677749252) (lf 109956263641095) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12282388627) (lf 900819986804178998) (lf 12282388627) (lf 12282388627)) (node (lf 12765696389844703002650) (lf 5682263784414951669772) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3195157) (lf 8781623053369664536624) (lf 3195157) (lf 3195157))) (node (node (lf 1243008891726479364) (lf 837769590141796380) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 34638576148511) (lf 1053947873035124800) (lf 34638576148511) (lf 34638576148511)) (node (lf 128108608643271) (lf 5903633724897170210836) (lf 128108608643271) (lf 128108608643271)) (lf 3440961)) (node (node (lf 4228112411) (lf 136351656640566) (lf 4228112411) (lf 4228112411)) (node (lf 1630279) (lf 1144039658134208588) (lf 1630279) (lf 1630279)) (node (lf 7315693613) (lf 7305766419586253045782) (lf 7315693613) (lf 7315693613)) (lf 3506547))) (node (node (node (lf 4630618117) (lf 819749693805658123) (lf 4630618117) (lf 4630618117)) (node (lf 8633913991695749628042) (lf 1144008871808516140) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14966972615) (lf 6051225685288554807304) (lf 14966972615) (lf 14966972615)) (node (lf 1007707) (lf 1044936279626416164) (lf 1007707) (lf 1007707))) (node (node (lf 1433745) (lf 9328918614) (lf 1433745) (lf 1433745)) (node (lf 101717107957927) (lf 100062001315894) (lf 101717107957927) (lf 101717107957927)) (node (lf 139652943691934) (lf 8781325796003048243212) (lf 139652943691934) (lf 139652943691934)) (node (lf 3490077) (lf 1044946176573243466) (lf 3490077) (lf 3490077))) (node (node (lf 10805764245) (lf 1117002666804314140) (lf 10805764245) (lf 10805764245)) (node (lf 7084410014100092207262) (lf 9372062987713613070400) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 9076870068535266394278) (lf 7010483405318030360596) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3195211)) (node (node (lf 53330676293661) (lf 125357211287616) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933166964805) (lf 139646433230934) (lf 48933166964805) (lf 48933166964805)) (node (lf 1144045712428351662) (lf 7305631313796454940698) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3506557))) (node (node (node (lf 188423) (lf 6040223755) (lf 188423) (lf 188423)) (node (lf 792728653582860428) (lf 1026926274868150324) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14564352197) (lf 7305658325498614562824) (lf 14564352197) (lf 14564352197)) (node (lf 140203706269886) (lf 8560145025396877279270) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 139277) (lf 139646433181707) (lf 139277) (lf 139277)) (node (lf 9076653869361651925142) (lf 8412580091001303466042) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15772475619) (lf 7231844329804901122060) (lf 15772475619) (lf 15772475619)) (node (lf 3162411) (lf 8781623061066245931070) (lf 3162411) (lf 3162411))) (node (node (lf 14564139169) (lf 102266124582956) (lf 14564139169) (lf 14564139169)) (node (lf 106115624272032) (lf 1026930672914874440) (lf 106115624272032) (lf 106115624272032)) (node (lf 128108608659657) (lf 7969885233938512265236) (lf 128108608659657) (lf 128108608659657)) (lf 3359067)) (node (node (lf 11476983971) (lf 16643981388) (lf 11476983971) (lf 11476983971)) (node (lf 7047028745) (lf 1053967664244621408) (lf 7047028745) (lf 7047028745)) (node (lf 1007715) (lf 6493992592248802672672) (lf 1007715) (lf 1007715)) (lf 100059182235659)))) (node (node (node (node (lf 548871) (lf 11543863340) (lf 548871) (lf 548871)) (node (lf 1324087979878400006) (lf 126459138850916) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 58829979623499) (lf 101166076616740) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121147447) (lf 7969876233336327274528) (lf 8121147447) (lf 8121147447))) (node (node (lf 352267) (lf 102260621656075) (lf 352267) (lf 352267)) (node (lf 864788446912544912) (lf 837769592289312822) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426882121) (lf 8560172030501967134728) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326217) (lf 972878686393663536) (lf 3326217) (lf 3326217))) (node (node (lf 10134659219) (lf 12885426204) (lf 10134659219) (lf 10134659219)) (node (lf 105015911211163) (lf 9371972912422530613306) (lf 105015911211163) (lf 105015911211163)) (node (lf 1892455) (lf 891813890684928012) (lf 1892455) (lf 1892455)) (node (lf 3424567) (lf 8781695132953935151192) (lf 3424567) (lf 3424567))) (node (node (lf 15944730714125) (lf 15704342580) (lf 15944730714125) (lf 15944730714125)) (node (lf 55530505183301) (lf 125351037190220) (lf 55530505183301) (lf 55530505183301)) (node (lf 130857656139946) (lf 7010555464011580047382) (lf 130857656139946) (lf 130857656139946)) (lf 3391851))) (node (node (node (lf 1204363) (lf 1106016) (lf 1204363) (lf 1204363)) (node (lf 10994736873683535806474) (lf 900814488574951468) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 647239) (lf 7305541231908302716936) (lf 647239) (lf 647239)) (node (lf 1693419988264583272) (lf 828755800930730020) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 774698310208405636) (lf 6040420363) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 29140480991253) (lf 9371846809433940754486) (lf 29140480991253) (lf 29140480991253)) (node (lf 1826911) (lf 6272559594774731063308) (lf 1826911) (lf 1826911)) (node (lf 3211543) (lf 1044939579503476798) (lf 3211543) (lf 3211543))) (node (node (lf 47830836371475) (lf 1053942375476805660) (lf 47830836371475) (lf 47830836371475)) (node (lf 11732696719620923932702) (lf 1035933474257289280) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 131407277777063) (lf 6125012668180596998164) (lf 131407277777063) (lf 131407277777063)) (lf 3178821)) (node (node (lf 6375858207) (lf 12482871354) (lf 6375858207) (lf 6375858207)) (node (lf 98531217821732469624815622) (lf 1144042956669141068) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8523735147) (lf 8781532967083465801750) (lf 8523735147) (lf 8523735147)) (lf 3424633))) (node (node (node (lf 9463472261) (lf 94564040146955) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 1144008871808598060) (lf 24741897609229) (lf 24741897609229)) (node (lf 630857) (lf 7305604282303086018568) (lf 630857) (lf 630857)) (node (lf 2089087) (lf 8781415882289246978086) (lf 2089087) (lf 2089087))) (node (node (lf 1695883) (lf 128652189450326) (lf 1695883) (lf 1695883)) (node (lf 101717107859607) (lf 1026920777310273590) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332690018337) (lf 6493947545257412608012) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244321) (lf 1044957171689521246) (lf 3244321) (lf 3244321))) (node (node (lf 12416458903) (lf 128649974611996) (lf 12416458903) (lf 12416458903)) (node (lf 9371810785588483047582) (lf 1026930672914759752) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 9076870067985174806694) (lf 828753600833699860) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342667)) (node (node (lf 10625756967207516209168) (lf 13422477384) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 7047028807) (lf 1144040757645852758) (lf 7047028807) (lf 7047028807)) (node (lf 7449944113) (lf 6493992588950267789338) (lf 7449944113) (lf 7449944113)) (lf 3408255))) (node (node (node (lf 1237127) (lf 837769590141796363) (lf 1237127) (lf 1237127)) (node (lf 11879702699) (lf 6443073588) (lf 11879702699) (lf 11879702699)) (node (lf 1777813) (lf 6494019600652427411464) (lf 1777813) (lf 1777813)) (node (lf 3195139) (lf 8781541983078813581350) (lf 3195139) (lf 3195139))) (node (node (lf 3288604689) (lf 128649974775819) (lf 3288604689) (lf 3288604689)) (node (lf 12953526455) (lf 8486403096093294919738) (lf 12953526455) (lf 12953526455)) (node (lf 15772442787) (lf 8781370831999322030092) (lf 15772442787) (lf 15772442787)) (node (lf 3375405) (lf 8781541999571487998020) (lf 3375405) (lf 3375405))) (node (node (lf 972878685320429716) (lf 11543429164) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1597507) (lf 1053952271081799752) (lf 1597507) (lf 1597507)) (node (lf 128108541542600) (lf 5903651740395191353366) (lf 128108541542600) (lf 128108541542600)) (lf 3490139)) (node (node (lf 15235113123) (lf 15301640278) (lf 15235113123) (lf 15235113123)) (node (lf 110514274869385) (lf 1117021358502264928) (lf 110514274869385) (lf 110514274869385)) (node (lf 679987) (lf 828753601639006240) (lf 679987) (lf 679987)) (lf 109960491499548)))) (node (node (node (node (lf 286739) (lf 12214951990) (lf 286739) (lf 286739)) (node (lf 127005875298467) (lf 128658296356966) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291233317385788735498) (lf 118759604838488) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986798679) (lf 7969885240535582031904) (lf 7986798679) (lf 7986798679))) (node (node (lf 1400971) (lf 1144016568389681163) (lf 1400971) (lf 1400971)) (node (lf 105564995944592) (lf 9150422830154240180278) (lf 105564995944592) (lf 105564995944592)) (node (lf 1549304248956297288) (lf 8560181037701221892104) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3260685) (lf 7305793455477668479024) (lf 3260685) (lf 3260685))) (node (node (lf 10403111059) (lf 737308) (lf 10403111059) (lf 10403111059)) (node (lf 104466155389082) (lf 900825484362317888) (lf 104466155389082) (lf 104466155389082)) (node (lf 61029808365639) (lf 1044936278015803404) (lf 61029808365639) (lf 61029808365639)) (lf 3162431)) (node (node (lf 1279038238836817932) (lf 105565330604086) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13490495683) (lf 125351037239372) (lf 13490495683) (lf 13490495683)) (node (lf 893035) (lf 8191147084731138834454) (lf 893035) (lf 893035)) (lf 3309935))) (node (node (node (lf 1597587) (lf 15301959780) (lf 1597587) (lf 1597587)) (node (lf 102815948431523) (lf 94564443062316) (lf 102815948431523) (lf 102815948431523)) (node (lf 6375989323) (lf 5682272789415183171592) (lf 6375989323) (lf 6375989323)) (node (lf 136904835801273) (lf 7231916400593078714404) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 253969) (lf 126450682920971) (lf 253969) (lf 253969)) (node (lf 1387172460461588500) (lf 1026920777310109750) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 53332690001999) (lf 7231790286609372577804) (lf 53332690001999) (lf 53332690001999)) (node (lf 3326231) (lf 972885284000301124) (lf 3326231) (lf 3326231))) (node (node (lf 10256777044238822162438) (lf 1026922976333217820) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 140200686117051) (lf 1026926274868363328) (lf 140200686117051) (lf 140200686117051)) (node (lf 131407143526599) (lf 7231817312605183361044) (lf 131407143526599) (lf 131407143526599)) (lf 3342661)) (node (node (lf 14966595743) (lf 125356808634426) (lf 14966595743) (lf 14966595743)) (node (lf 127007486189767) (lf 126450683035734) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407411994831) (lf 8781650060673777647638) (lf 131407411994831) (lf 131407411994831)) (lf 3539321))) (node (node (node (lf 10000375941) (lf 1053936880133685292) (lf 10000375941) (lf 10000375941)) (node (lf 11068532859376786292772) (lf 1035927976698888244) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 794697) (lf 6272631650169745866760) (lf 794697) (lf 794697)) (node (lf 14093884496544902398014) (lf 882806693175001126) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1433759) (lf 139647305891926) (lf 1433759) (lf 1433759)) (node (lf 105015642841239) (lf 8486529194683838267446) (lf 105015642841239) (lf 105015642841239)) (node (lf 1859683) (lf 7305604284502109274124) (lf 1859683) (lf 1859683)) (node (lf 3195173) (lf 7969876249829001691198) (lf 3195173) (lf 3195173))) (node (node (lf 14564139159) (lf 139646433148956) (lf 14564139159) (lf 14564139159)) (node (lf 175926223028272) (lf 1144024264971223112) (lf 175926223028272) (lf 175926223028272)) (node (lf 8121032807) (lf 7969786154746709934100) (lf 8121032807) (lf 8121032807)) (lf 3342673)) (node (node (lf 1335331) (lf 126457259802696) (lf 1335331) (lf 1335331)) (node (lf 57729259986953) (lf 128649974775898) (lf 57729259986953) (lf 57729259986953)) (node (lf 892977) (lf 7305658335394219212826) (lf 892977) (lf 892977)) (lf 3539327))) (node (node (node (lf 1188959098322862084) (lf 100061598367755) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11745452199) (lf 6443155508) (lf 11745452199) (lf 11745452199)) (node (lf 48934106587207) (lf 7010555456314998652936) (lf 48934106587207) (lf 48934106587207)) (node (lf 3293443) (lf 8560289140584953397286) (lf 3293443) (lf 3293443))) (node (node (lf 10805715085) (lf 139647305891936) (lf 10805715085) (lf 10805715085)) (node (lf 136352328261814) (lf 102261024456762) (lf 136352328261814) (lf 136352328261814)) (node (lf 107598678076773038304280644) (lf 7453223273088327909388) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178801) (lf 8560199086184591867974) (lf 3178801) (lf 3178801))) (node (node (lf 1269787) (lf 136350985551916) (lf 1269787) (lf 1269787)) (node (lf 13356277955) (lf 8634112164368642523208) (lf 13356277955) (lf 13356277955)) (node (lf 59930564976683) (lf 828750302432985110) (lf 59930564976683) (lf 59930564976683)) (lf 3318163)) (node (node (lf 55528894341157) (lf 17046683734) (lf 55528894341157) (lf 55528894341157)) (node (lf 128107668906181) (lf 9371981942711529554020) (lf 128107668906181) (lf 128107668906181)) (node (lf 2023603) (lf 7969786161343779700768) (lf 2023603) (lf 2023603)) (lf 9328836636)))) (node (node (node (node (lf 1138821) (lf 12886040640) (lf 1138821) (lf 1138821)) (node (lf 1035927981061849222) (lf 139653681234026) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128656485138570) (lf 5534653800828964536328) (lf 128656485138570) (lf 128656485138570)) (node (lf 16712130791) (lf 7969903254934091546656) (lf 16712130791) (lf 16712130791))) (node (node (lf 42334217707533) (lf 1035933476740448320) (lf 42334217707533) (lf 42334217707533)) (node (lf 3557187603) (lf 864791190456238134) (lf 3557187603) (lf 3557187603)) (node (lf 16711885001) (lf 8560262102494514708488) (lf 16711885001) (lf 16711885001)) (node (lf 3244303) (lf 8191246178216592326704) (lf 3244303) (lf 3244303))) (node (node (lf 14161240211) (lf 17046683676) (lf 14161240211) (lf 14161240211)) (node (lf 35738356244535) (lf 9371846814931498893376) (lf 35738356244535) (lf 35738356244535)) (node (lf 108203214782563847118798918) (lf 8781541968785162420236) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309887)) (node (node (lf 2214846487) (lf 12214599734) (lf 2214846487) (lf 2214846487)) (node (lf 13490495621) (lf 139646433230924) (lf 13490495621) (lf 13490495621)) (node (lf 893029) (lf 999900282413105174) (lf 893029) (lf 893029)) (lf 3359091))) (node (node (node (lf 1409359877) (lf 16644137080) (lf 1409359877) (lf 1409359877)) (node (lf 6862972516324592599178) (lf 1144008871808434220) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449862223) (lf 7453160220494521352200) (lf 7449862223) (lf 7449862223)) (node (lf 1121531562716496056) (lf 8560081973902582349860) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 9961593097067841011718) (lf 136348770959436) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 65425170161703) (lf 100062001283126) (lf 65425170161703) (lf 65425170161703)) (node (lf 105785658223678075989245982) (lf 8191020978444014092300) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3277083) (lf 972886383511928902) (lf 3277083) (lf 3277083))) (node (node (lf 12282159251) (lf 109956263641116) (lf 12282159251) (lf 12282159251)) (node (lf 140200686117023) (lf 1116998268757999680) (lf 140200686117023) (lf 140200686117023)) (node (lf 135805726941351) (lf 6125039689778361270292) (lf 135805726941351) (lf 135805726941351)) (lf 3260743)) (node (node (lf 12819095703) (lf 109964048269376) (lf 12819095703) (lf 12819095703)) (node (lf 1035941177416278150) (lf 125351037239382) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1144045712696983758) (lf 6493974574551758274586) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3391869))) (node (node (node (lf 13221666949) (lf 105557411659787) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292621) (lf 102260621656116) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839151123) (lf 6272640657369000624136) (lf 5839151123) (lf 5839151123)) (node (lf 140203773386943) (lf 999900283486847014) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1187857) (lf 128649974726667) (lf 1187857) (lf 1187857)) (node (lf 135802505322647) (lf 7379562422871689527354) (lf 135802505322647) (lf 135802505322647)) (node (lf 15504023779) (lf 6272613637970259607564) (lf 15504023779) (lf 15504023779)) (node (lf 3227943) (lf 8560181067388035842110) (lf 3227943) (lf 3227943))) (node (node (lf 14563844233) (lf 1144039658134208540) (lf 14563844233) (lf 14563844233)) (node (lf 106115691389089) (lf 1053952271081717832) (lf 106115691389089) (lf 106115691389089)) (node (lf 7047258185) (lf 8781505944386189901844) (lf 7047258185) (lf 7047258185)) (lf 3490135)) (node (node (lf 11208532131) (lf 737356) (lf 11208532131) (lf 11208532131)) (node (lf 48933166948361) (lf 1053968763756265562) (lf 48933166948361) (lf 48933166948361)) (node (lf 1007735) (lf 7969786158045244817434) (lf 1007735) (lf 1007735)) (lf 94560953008139))) (node (node (node (lf 1188989885118226438) (lf 1026920779927552054) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 16040452263) (lf 6443188276) (lf 16040452263) (lf 16040452263)) (node (lf 52232641470535) (lf 999900281473581064) (lf 52232641470535) (lf 52232641470535)) (node (lf 3449251) (lf 7969786166841337839658) (lf 3449251) (lf 3449251))) (node (node (lf 11879587985) (lf 1053968765970890854) (lf 11879587985) (lf 11879587985)) (node (lf 32439015923739) (lf 1144016568389828666) (lf 32439015923739) (lf 32439015923739)) (node (lf 128108474425509) (lf 828755799320117260) (lf 128108474425509) (lf 128108474425509)) (node (lf 3309873) (lf 8781623065464292442182) (lf 3309873) (lf 3309873))) (node (node (lf 85231410240267290920763402) (lf 12885426228) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13624729795) (lf 9372062992111659581512) (lf 13624729795) (lf 13624729795)) (node (lf 109412288176133265261609034) (lf 8191075027137100775446) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3514795)) (node (node (lf 125905692565637) (lf 15704342618) (lf 125905692565637) (lf 125905692565637)) (node (lf 1044953874296258756) (lf 9372063010803357253738) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 135255098540210) (lf 891813892027105312) (lf 135255098540210) (lf 135255098540210)) (lf 9328918556))))) (node (node (node (node (node (lf 286725) (lf 139646432673803) (lf 286725) (lf 286725)) (node (lf 1026915284114751620) (lf 15704342624) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663051) (lf 765696606900404250) (lf 1663051) (lf 1663051)) (node (lf 8523817079) (lf 7305766425083811184672) (lf 8523817079) (lf 8523817079))) (node (node (lf 1138699) (lf 900822189384204346) (lf 1138699) (lf 1138699)) (node (lf 1369129474381414416) (lf 7379535399074901999670) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1777753) (lf 7305793433487435923464) (lf 1777753) (lf 1777753)) (node (lf 3227913) (lf 8781541985277836836906) (lf 3227913) (lf 3227913))) (node (node (lf 3422724115) (lf 426012) (lf 3422724115) (lf 3422724115)) (node (lf 94905178124557991190806554) (lf 1053944574500356154) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1044961022799544484) (lf 7305703363693911605260) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3522869) (lf 8781695125257353756746) (lf 3522869) (lf 3522869))) (node (node (lf 837756402512576650) (lf 786484) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8338874188302428700867) (lf 136347495612492) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407411765419) (lf 828755799991205910) (lf 131407411765419) (lf 131407411765419)) (lf 3359079))) (node (node (node (lf 1204359) (lf 704523) (lf 1204359) (lf 1204359)) (node (lf 58827831877675) (lf 837764093791649836) (lf 58827831877675) (lf 58827831877675)) (node (lf 5167947789) (lf 6272523563778688778248) (lf 5167947789) (lf 5167947789)) (node (lf 1144050661371723958) (lf 8560289137286418513952) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 81000833945388945089052676) (lf 109960491532360) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550824099) (lf 900819987475267638) (lf 12550824099) (lf 12550824099)) (node (lf 12765696389844702937114) (lf 5903624713299868942348) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3227925) (lf 891817192172601406) (lf 3227925) (lf 3227925))) (node (node (lf 1220755) (lf 864791188308672540) (lf 1220755) (lf 1220755)) (node (lf 69823216705591) (lf 105559156768832) (lf 69823216705591) (lf 69823216705591)) (node (lf 128108608643239) (lf 6493929535256949604372) (lf 128108608643239) (lf 128108608643239)) (lf 3506497)) (node (node (lf 6375596059) (lf 139650191573046) (lf 6375596059) (lf 6375596059)) (node (lf 56630687899719) (lf 1053968763756265548) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315497005) (lf 7969849206241004863510) (lf 7315497005) (lf 7315497005)) (lf 3252619))) (node (node (node (lf 2483200005) (lf 819749699509993516) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 94564443177004) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 6125012661583527231496) (lf 16040714439) (lf 16040714439)) (node (lf 1007675) (lf 8560289139485441769508) (lf 1007675) (lf 1007675))) (node (node (lf 1695889) (lf 125351037157387) (lf 1695889) (lf 1695889)) (node (lf 101717107957911) (lf 1026920777310224438) (lf 101717107957911) (lf 101717107957911)) (node (lf 139652943691934) (lf 6051225687487578062860) (lf 139652943691934) (lf 139652943691934)) (node (lf 3522845) (lf 999917876880851032) (lf 3522845) (lf 3522845))) (node (node (lf 10134659209) (lf 5771984924) (lf 10134659209) (lf 10134659209)) (node (lf 9371810785588751548590) (lf 109956934762568) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 8781695141208057757862) (lf 7231844334202947633172) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3244363)) (node (node (lf 10625612834976808796176) (lf 126456722931776) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 57729259987013) (lf 1035953265466703958) (lf 57729259987013) (lf 57729259987013)) (node (lf 9372022478413690945710) (lf 7969714100451206758426) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3539325))) (node (node (node (lf 319495) (lf 125351036878859) (lf 319495) (lf 319495)) (node (lf 96768634470540) (lf 109956263641140) (lf 96768634470540) (lf 96768634470540)) (node (lf 1728709) (lf 7453232278088559411208) (lf 1728709) (lf 1728709)) (node (lf 1148553160883421374) (lf 8781505954281794551846) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 2214731785) (lf 139647305891930) (lf 2214731785) (lf 2214731785)) (node (lf 9076626847213796245654) (lf 8486367067296275890234) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15504007363) (lf 7305631306099873546252) (lf 15504007363) (lf 15504007363)) (node (lf 3195179) (lf 8781695118660283990078) (lf 3195179) (lf 3195179))) (node (node (lf 14564139145) (lf 105564659515436) (lf 14564139145) (lf 14564139145)) (node (lf 106115624206496) (lf 1144024264971337800) (lf 106115624206496) (lf 106115624206496)) (node (lf 136904835915977) (lf 8781541973183208931348) (lf 136904835915977) (lf 136904835915977)) (lf 3391835)) (node (node (lf 12013854883) (lf 17046683724) (lf 12013854883) (lf 12013854883)) (node (lf 57730333745161) (lf 1144039658134208608) (lf 57730333745161) (lf 57730333745161)) (node (lf 1007667) (lf 828752502127362080) (lf 1007667) (lf 1007667)) (lf 100064886702108)))) (node (node (node (node (lf 155659) (lf 425995) (lf 155659) (lf 155659)) (node (lf 1324114368157466630) (lf 128658162139236) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 99739700883462732043010058) (lf 999889285082234916) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8523800679) (lf 8191237162221244547104) (lf 8523800679) (lf 8523800679))) (node (node (lf 614411) (lf 1026922976333217803) (lf 614411) (lf 614411)) (node (lf 105564995961004) (lf 837769592691966006) (lf 105564995961004) (lf 105564995961004)) (node (lf 66526963769417) (lf 7453376393276635529224) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178765) (lf 1044936280431722544) (lf 3178765) (lf 3178765))) (node (node (lf 10403094675) (lf 13422362652) (lf 10403094675) (lf 10403094675)) (node (lf 102816351084699) (lf 9371981919621785370682) (lf 102816351084699) (lf 102816351084699)) (node (lf 61029942616135) (lf 909828289194442764) (lf 61029942616135) (lf 61029942616135)) (node (lf 3359035) (lf 8781695136252470034526) (lf 3359035) (lf 3359035))) (node (node (lf 18143888187405) (lf 16643981364) (lf 18143888187405) (lf 18143888187405)) (node (lf 11953832472922519257092) (lf 128649974726732) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 130857655943338) (lf 7231916392896497319958) (lf 130857655943338) (lf 130857655943338)) (lf 3441003))) (node (node (node (lf 1335435) (lf 786443) (lf 1335435) (lf 1335435)) (node (lf 10994736881380184383498) (lf 8633977040986658373676) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 778319) (lf 5534689829625983565832) (lf 778319) (lf 778319)) (node (lf 1693419988264583256) (lf 7010528450110397169700) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 79174300680324) (lf 9328869452) (lf 79174300680324) (lf 79174300680324)) (node (lf 1387172460461703204) (lf 100061330112566) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 53332690034775) (lf 6493920523659648335884) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227927) (lf 1071961177267748926) (lf 3227927) (lf 3227927))) (node (node (lf 47832447049751) (lf 1144014369366392860) (lf 47832447049751) (lf 47832447049751)) (node (lf 11732696719620923899934) (lf 1053947873035206720) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 135805324288199) (lf 6272586620770541846548) (lf 135805324288199) (lf 135805324288199)) (lf 3195205)) (node (node (lf 10805829787) (lf 12482953274) (lf 10805829787) (lf 10805829787)) (node (lf 98531217821735768226848774) (lf 1144050653250650188) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8523735143) (lf 7969885235038023893014) (lf 8523735143) (lf 8523735143)) (lf 3449251))) (node (node (node (lf 10000343173) (lf 94567328858156) (lf 10000343173) (lf 10000343173)) (node (lf 59926403964965) (lf 8634112148975479734316) (lf 59926403964965) (lf 59926403964965)) (node (lf 794701) (lf 8781343808202534502408) (lf 794701) (lf 794701)) (node (lf 69826438225983) (lf 828759099599880230) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1302663) (lf 136347495612427) (lf 1302663) (lf 1302663)) (node (lf 135802102669479) (lf 1035927976699232310) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510338081) (lf 828747003226963980) (lf 6510338081) (lf 6510338081)) (node (lf 3277089) (lf 1071978769453793374) (lf 3277089) (lf 3277089))) (node (node (lf 14563942551) (lf 139646433067036) (lf 14563942551) (lf 14563942551)) (node (lf 9371806279240076607646) (lf 1035937872303718472) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1908841) (lf 7010555462912068419604) (lf 1908841) (lf 1908841)) (lf 3178833)) (node (node (lf 12953329823) (lf 13422510152) (lf 12953329823) (lf 12953329823)) (node (lf 4899528713) (lf 1144042956669141078) (lf 4899528713) (lf 4899528713)) (node (lf 909361) (lf 828752501724708890) (lf 909361) (lf 909361)) (lf 3441023))) (node (node (node (lf 1368199) (lf 100064886882358) (lf 1368199) (lf 1368199)) (node (lf 11879702695) (lf 125351037075508) (lf 11879702695) (lf 11879702695)) (node (lf 14564237461) (lf 7010528434717234380808) (lf 14564237461) (lf 14564237461)) (node (lf 3227907) (lf 8560199068592405823526) (lf 3227907) (lf 3227907))) (node (node (lf 270353) (lf 136347495694347) (lf 270353) (lf 270353)) (node (lf 136902151184567) (lf 9371846811632964010042) (lf 136902151184567) (lf 136902151184567)) (node (lf 1876069) (lf 828752500785184780) (lf 1876069) (lf 1876069)) (node (lf 3391789) (lf 8191327254005001420868) (lf 3391789) (lf 3391789))) (node (node (lf 972878684649324680) (lf 11543511084) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 4765294659) (lf 1117002666804510792) (lf 4765294659) (lf 4765294659)) (node (lf 136355080093896) (lf 828747003898052630) (lf 136355080093896) (lf 136355080093896)) (lf 3539291)) (node (node (lf 8338730055520019054755) (lf 15435874390) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128107668906183) (lf 1144042956669141088) (lf 128107668906183) (lf 128107668906183)) (node (lf 111830139851395718072385586) (lf 8560036935707285307424) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 5100503051)))) (node (node (node (node (lf 548883) (lf 12482723851) (lf 548883) (lf 548883)) (node (lf 127005875364007) (lf 136354877866086) (lf 127005875364007) (lf 127005875364007)) (node (lf 129206509461699) (lf 999903578733396030) (lf 129206509461699) (lf 129206509461699)) (node (lf 7986798647) (lf 8191246169420499304480) (lf 7986798647) (lf 7986798647))) (node (node (lf 1663115) (lf 105558217064459) (lf 1663115) (lf 1663115)) (node (lf 1466419) (lf 7379562420672666271798) (lf 1466419) (lf 1466419)) (node (lf 16711885001) (lf 8781541966586139164680) (lf 16711885001) (lf 16711885001)) (node (lf 3326221) (lf 7969876242132420296752) (lf 3326221) (lf 3326221))) (node (node (lf 12013723795) (lf 786460) (lf 12013723795) (lf 12013723795)) (node (lf 102816283967642) (lf 900825485033406528) (lf 102816283967642) (lf 102816283967642)) (node (lf 56631493189671) (lf 7969876222341210996748) (lf 56631493189671) (lf 56631493189671)) (lf 3211583)) (node (node (lf 1279039888305586188) (lf 109963377180726) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 125907571876035) (lf 126450683084876) (lf 125907571876035) (lf 125907571876035)) (node (lf 7315742821) (lf 855785094336987158) (lf 7315742821) (lf 7315742821)) (lf 3408241))) (node (node (node (lf 1597603) (lf 15436177510) (lf 1597603) (lf 1597603)) (node (lf 129204227498147) (lf 1026915279751970860) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449731147) (lf 6124994647185017716744) (lf 7449731147) (lf 7449731147)) (node (lf 136905708339416) (lf 7453277329477995986980) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 647185) (lf 128649974611979) (lf 647185) (lf 647185)) (node (lf 1499191) (lf 1035927976699068470) (lf 1499191) (lf 1499191)) (node (lf 69825498701911) (lf 7305577262904345001996) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162395) (lf 999906881764573252) (lf 3162395) (lf 3162395))) (node (node (lf 10256777044239291965446) (lf 1144016568389681180) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 106115691372703) (lf 1053947873035239488) (lf 106115691372703) (lf 106115691372703)) (node (lf 131407143526567) (lf 7305604288900155785236) (lf 131407143526567) (lf 131407143526567)) (lf 3162439)) (node (node (lf 10671579287) (lf 126456320278586) (lf 10671579287) (lf 10671579287)) (node (lf 927851487757353094) (lf 128649974726742) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 140203773485263) (lf 6051252716781923729434) (lf 140203773485263) (lf 140203773485263)) (lf 3187075))) (node (node (node (lf 11074117765) (lf 1116987274916986924) (lf 11074117765) (lf 11074117765)) (node (lf 11068532859376786292748) (lf 1144014369366392884) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12396644405983100600336) (lf 6493992579054663139336) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 140204310388959) (lf 891813892429758502) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1695903) (lf 6443188235) (lf 1695903) (lf 1695903)) (node (lf 100617327796375) (lf 9371972910223507357750) (lf 100617327796375) (lf 100617327796375)) (node (lf 6913040483) (lf 7969687071156861091852) (lf 6913040483) (lf 6913040483)) (node (lf 3309861) (lf 8781532989073698357310) (lf 3309861) (lf 3309861))) (node (node (lf 10805747849) (lf 128649974726684) (lf 10805747849) (lf 10805747849)) (node (lf 175926223028256) (lf 109957203279944) (lf 175926223028256) (lf 175926223028256)) (node (lf 7047274569) (lf 882806691967041556) (lf 7047274569) (lf 7047274569)) (lf 3359063)) (node (node (lf 2617548835) (lf 128656283091016) (lf 2617548835) (lf 2617548835)) (node (lf 5973286981) (lf 136347495694426) (lf 5973286981) (lf 5973286981)) (node (lf 860209) (lf 828755800259641370) (lf 860209) (lf 860209)) (lf 1105931))) (node (node (node (lf 9740205138888510980100) (lf 100064886997046) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12819226795) (lf 125351037157428) (lf 12819226795) (lf 12819226795)) (node (lf 52232775721031) (lf 882806691161735176) (lf 52232775721031) (lf 52232775721031)) (node (lf 3318163) (lf 8781650069469870669862) (lf 3318163) (lf 3318163))) (node (node (lf 11879456909) (lf 1053967664244621323) (lf 11879456909) (lf 11879456909)) (node (lf 1531963) (lf 1026922976333365306) (lf 1531963) (lf 1531963)) (node (lf 107598678076773038304280612) (lf 828753600296828940) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211569) (lf 8781560015069509140550) (lf 3211569) (lf 3211569))) (node (node (lf 50031738724379) (lf 139649520484396) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624713411) (lf 9371981927318366765128) (lf 13624713411) (lf 13624713411)) (node (lf 61030076801099) (lf 7010483406417541988374) (lf 61030076801099) (lf 61030076801099)) (lf 3342687)) (node (node (lf 55528894275589) (lf 786522) (lf 55528894275589) (lf 55528894275589)) (node (lf 119310502109321) (lf 9371999957110039068772) (lf 119310502109321) (lf 119310502109321)) (node (lf 1859795) (lf 8191147090228696973344) (lf 1859795) (lf 1859795)) (lf 6040027147)))) (node (node (node (node (lf 1204357) (lf 13422911560) (lf 1204357) (lf 1204357)) (node (lf 1035927981531652230) (lf 94563100688428) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1053955576127045770) (lf 5682227753418909384712) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16712130743) (lf 8191264183819008819232) (lf 16712130743) (lf 16712130743))) (node (node (lf 42333143932933) (lf 1116998268757737483) (lf 42333143932933) (lf 42333143932933)) (node (lf 3959873587) (lf 8412580088802280210486) (lf 3959873587) (lf 3959873587)) (node (lf 52232909840411) (lf 8560289124092278980616) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260687) (lf 8781541988576371720240) (lf 3260687) (lf 3260687))) (node (node (lf 7748434236364146507923) (lf 5100699676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823350956091) (lf 105558888251456) (lf 69823350956091) (lf 69823350956091)) (node (lf 108203214782563847118798886) (lf 8191327223218675843084) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3350935)) (node (node (lf 4228128799) (lf 125356540198966) (lf 4228128799) (lf 4228128799)) (node (lf 125907571875973) (lf 1035953265466703948) (lf 125907571875973) (lf 125907571875973)) (node (lf 893005) (lf 1044936278686892054) (lf 893005) (lf 893005)) (lf 3391859))) (node (node (node (lf 2483101701) (lf 17046683659) (lf 2483101701) (lf 2483101701)) (node (lf 8633859947400709554314) (lf 94564443144236) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13893198023) (lf 7969669054559328321544) (lf 13893198023) (lf 13893198023)) (node (lf 136904768684216) (lf 8781442902787499622436) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 1187979) (lf 139646433067019) (lf 1187979) (lf 1187979)) (node (lf 11437512784544503578662) (lf 1026920777310191670) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 17047478478) (lf 8559955859918876213260) (lf 17047478478) (lf 17047478478)) (node (lf 3375389) (lf 999907981276201030) (lf 3375389) (lf 3375389))) (node (node (lf 12282224791) (lf 109956934729756) (lf 12282224791) (lf 12282224791)) (node (lf 140200551866551) (lf 1144019866924875840) (lf 140200551866551) (lf 140200551866551)) (node (lf 131407143297191) (lf 6272613642368306118676) (lf 131407143297191) (lf 131407143297191)) (lf 3293511)) (node (node (lf 14966579351) (lf 12885524544) (lf 14966579351) (lf 14966579351)) (node (lf 1035941177349128326) (lf 126450683084886) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1144045712696983726) (lf 828750302701420570) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3416479))) (node (node (node (lf 13221798021) (lf 109955995041803) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 102261024309300) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728707) (lf 828753600028393480) (lf 1728707) (lf 1728707)) (node (lf 140204243271902) (lf 1044936279760633894) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1140957193) (lf 128652189450330) (lf 1140957193) (lf 1140957193)) (node (lf 135801968320663) (lf 864793388137316410) (lf 135801968320663) (lf 135801968320663)) (node (lf 15772459235) (lf 6493974566855176880140) (lf 15772459235) (lf 15772459235)) (node (lf 3260711) (lf 8781541996272953114686) (lf 3260711) (lf 3260711))) (node (node (lf 14564139157) (lf 1144040757645852700) (lf 14564139157) (lf 14564139157)) (node (lf 106115691323553) (lf 1117002666804428872) (lf 106115691323553) (lf 106115691323553)) (node (lf 66527500738633) (lf 7305793440084505690132) (lf 66527500738633) (lf 66527500738633)) (lf 3178841)) (node (node (lf 11476967587) (lf 786508) (lf 11476967587) (lf 11476967587)) (node (lf 57729259970569) (lf 1144040757645852762) (lf 57729259970569) (lf 57729259970569)) (node (lf 974947) (lf 999900282681540634) (lf 974947) (lf 974947)) (lf 94567328481308))) (node (node (node (lf 9731907717) (lf 1035927979182309430) (lf 9731907717) (lf 9731907717)) (node (lf 16040583343) (lf 139646433181748) (lf 16040583343) (lf 16040583343)) (node (lf 65427317907527) (lf 1044936277747367944) (lf 65427317907527) (lf 65427317907527)) (node (lf 3482023) (lf 909828291207708714) (lf 3482023) (lf 3482023))) (node (node (lf 792721505079361672) (lf 1117019160754192486) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 11585104751532957909034) (lf 1026922976333447226) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 125909316706469) (lf 7010528436916257636364) (lf 125909316706469) (lf 125909316706469)) (node (lf 3375413) (lf 8560289158177139441734) (lf 3375413) (lf 3375413))) (node (node (lf 85232590831888008332066826) (lf 13422362676) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161600707) (lf 6443155532) (lf 14161600707) (lf 14161600707)) (node (lf 109412288176133265261609002) (lf 8560009908611962896406) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3375461)) (node (node (lf 94569074278532) (lf 16643981402) (lf 94569074278532) (lf 94569074278532)) (node (lf 972888033719779464) (lf 666609718516678668) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 991349) (lf 972878685319921696) (lf 991349) (lf 991349)) (lf 125353654517788))))))
set_option maxRecDepth 524288 in
private def p28615 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x249419189308d5f09cc149469d80c602f4031869d0f4e1abc81c8130a0bb1cdc341467780c6023c33b9048a02b40540e5503b86e640ea7e0cfc101791d163dc87448d33025413680da8837025c20d407980c602f434c87b70d0601e40038f9a9f8702f47e181328e7702f434c869d0f6e1e9c341873b00ee00241d4441f812e107a82dc06f04de036a82cc3db08ad41460d2808b20a1415e063905581b20a42829c2bb1f49414608582bb1fcd413e01d80a8a09b031c14950498856018c1b99048a097018c824c3cf0755411682280bca08f09e42e150458d3a1a1c03c46a38d4602f2821c64f066141061238290a07f018c099503d81860354148503b8af2105281cc2b7043140de3438752a06b0f54338c0630ce140ce34c80bc9f373e6c107479f8f7e1e7c2f74993863e264a818c063007e01d237cc6870df140be0cc80c301aa193c197835105253e960318fc90eea1b841068015000e3e927e4c0630d161acc7e44fc19f82084238dc7930e351b7e05e86df039540b6123828c9f4f006c05e8fa70cd91bae3ba86ea9f5b02547d647318f4e1cc2815c1df04cd1d0638f87408cf719ec05e502980ae097c813c1df03fd1a6e34d80bc9f530bec05e8fa902f9409680483589f6b07747da502380c6037c052807720431a1c349422b85f608aa80fc45b095e12927c9c06f1f25404e06a9012a03b02341154ffb8bfe3fea80dc31f06a940661cd8502a02f1f34388c7bf0e2140567e286cca027030c149501181ee4012807c0fd052540363aa871f0d2d402e13782929fb7024407b82611fb540263d68724a00f1dd433a500584c20a42801c26f043140063168fff8c961eac3df87bc9f2709bc7c94ffd8ef2134a7fdc6070c593df63e687678f7e1d9a387cf7d0e1d1eb63d787ac8d431a8405e4ff98c060a6c158472186aa1c8438746558c2212dc32a4ff785360aba7fac1b9069d1f263e587c91f093fbe7f7834e9fe707740ff4fe58c063f927f8c0c70b853fbe06b85c29fcb0a6c7f24fed817a3e9c37346e58f6e1b927f5c1db0a32084a36ec7a70db93fa636686878f4e1a1a7f3c065017a3f0c09c4fe5855e3de41804fe38f961c3a7f0c603055e3e0c31646918f721a42793c5ef0c963c9c3ce4fdf8d0219527eecf190efd3f6e02b80ac9fb31b6c7e7c7b90dcd3f067e086dc9f7b019c7e746d98336062c05e80a70cf71a643db868e8cef1d0405e867b0d4519ae36c86e10cd619dc341873f1f793f5e34e80bc8ce302f434c869d0cd619c4341873b1f7b3ef403c4fd586de3f4e05e83ab0d3a3f463d3873a9f9f076c1074fcd86e612041d84fcb82163efa7e4c075000a04c237bc7b90ded3f1e7e180bc9f7f3efc05e4fc58f4e1aba7e1c6af1f831e9c34e4fbf8d3e3d4409846fd8cee1bf27dec00907551aae3db86aa9f77019401f8fb981ce3ede03a8f97817a3e5c3414fb584f601bc16482188d7b1e4c35e4fa19f421b627d9c1a302613ec62b282049f5f1edc36c46b98f721ae27d6c1df04893eae22084c88e6f1edc39b4fa98d723e9e3dc869a8dbf3e5c364418581260612358c6b10f261b7a7d2c13100ea3e8e3558fa18f6e1a0a7cfc7b90d49082604a82089e87025c7a14f9d8cee1b823c6c7cd0f7e1e327cdc6e1017a19dc350420984ee0902100c201004208220c3c093030d3e660ed820c830f04540c346f5850e02f437a8f978f6e1a627cac06f04f63e4e0ee82188f33176433fc67f0f3129163058a449e373c6c3154f9180e20dd41dd4f8f804600dc0ff4f8d8ca61a063e486810f771eec32543498126061a1a3c34901aa0d1a7bccf790e1d3e2e0f381e90bf93e2624b8f878ace18da7c2c6070e053e0e3d587018f7e1c027c0c61f05de18ea390c6810e413dfe30986549efb1a0439083568e131f2c3844f7b838a0d5a381c6410ca919f638183570cfa1c927bcc7cb0dfd3dde1588f498c963d24381462f8bfe18ba3d0c7a10bdd1d963b287cb0d7d3dd630d86609ee71f2c3b24f718eca1f2c3d447578f961d5a7b7c313062a0a9c11f4f6d8d863dae3d787029ed307b413c823e9ecf09dc11e4f6584ea08fa3bcc7ad0f5e1de27b1c61306460afa7b0c1e103be0c5a7afc4451e7d3d7619a831289870df42614f5b812e10fc1be841e9eb332541e68c909eaf030c06384c09eab11140df84c08e2b1edc38a4c9587c20f2c64a43b780e20eda7a9c73d1ea31e4c3584f4f87723d36292852f0bf9034e06680d3007113e630084f91e97192c3c18f498f5e1f027a3c1e103c617f27a2c071087e0eda7a1c441083d3d0622480da9e7f06d42604f3d8c3a18f279dc61b0c753ce61498f3781aa074a79ac5710ada3cce30e863a9e6301ac07d80849e5f01ac1fc80849e5b09cc2e244c3812e10fc20c44bf8986035c25f4f2b8c960d543de87bf0e453ca6322840d0b32128c32587651e4f1f2c3dd4f2584f20902791c1e504793c862ff862d09ee1eac3c0c7bf0f011bce32586f30f361f0a78fc645081a12a278ec53f16513c6e3d48f198f961f2278bc11d03053c562ff860d0c5d3c4e22f846100712cf6323829f063a0bfa594c1e504ea088258bc645095e116c2514b15962a122c2468b16962b2c542478b28954f2a9c552848f15792a9e245848d154d2c6e5988b3d09122c6a12ac2830b420952315c5ff0c553c4622684551735) (ReplayFast.packedGroup 6 0x1eb4317511189b21602183c29f064e0c1a7fac277061a3fd2887c0670e7e3f447ce8fd70022083a886c08f086e1d0a885c09101ea036a884c01f03fd441e1ba83e9076d1e7628f87890f3944160e386cb0149440e02c80aea2030bec19850ff80b6081287ec6910e7143ee1b983d521d943e60d78f16a1ef019424087c71ea604e287ac6ab0d1d43ce0c780a486570d4c19543df808203a41ef8076a1e313942c550ef80820f24876c3ab21d7417403b4187836e061a874c4e50b85439e05286cb0391439607d8f2f80a63cba871c1a9057604c2870c0e5008a109c05450df80a20fec042507789da41da29ac5350a7617f286ec50d07790e061c0837f0bf93ea60468fa89fdb023417d8feca1b73e8410750d984e203f41af828ca1af075c8188fa1041943561f583b8a1a710bc3a150d180da06f406d50cf86b60a32866c03b07b6109c03b90cba042029a864c5b70cbd431e26f8502a18b09cc14850c381b2430606a84c0a0cb01b483250bf84e2403a85ec055015d42ee1508316a17316440f184df04093d060e08f40a16f17142e190b589ca1642859c4d108ad42c61b783a8a15f04340a150ad8392029c365c6910d95428622490a0a15711141df4f4184fe3d02854c4450779429e26f8590a14b0dd4851c445076d428632e908ea13f3fdc7bc82fea13b109c053509b831a049284ccfe30f75425e1ba83b6a12b00dc1d1509380ee00241d45091890204e2847c27f0b893f367e681c8a11b07042605083a1060d12845c375077d422628683be82fb0bdc0be405780ae02ba843c68700ed421622383750771384e2168e12a10709fc32f50818a2641ae1b783aaa0b303641a2504f888e036a825c59d0ef940fe32e84c6a077197413f834c9f9b3f3436645ef8eba17ba81cc2f706a20d127cdc0a51f361a4a819c68700f9408e02a80b29fd71bac1164fe589a207227efc6931f9b1a9c092437b8c961ca41ab437986f60de42fe4fc1834e1d0a7ddc0751f463eca7cdc68700e91c5e340865085d33f3c38b42e185c217d4174469d80de1a72498c08912613dfe0338f9a9eb3019c7e04f4f8c823f7a36cc0e10db13ce60388f4e8cef10cc33b466b80d219aa64ac19d1f7508ae046822a963703ac82c4b15811e40ea3e5c0691fd51f1e21a8fcc8f8b022481147c38a9e3d623dfc0fd1e711ef658a8b1a8f73067483547b780e240e23d7c19d207d1e9e216904a8f430224827479b8c8e3f923cac6411efd1e4e1f18c9480eb018c03a407b80c601ea03bc06300ed01f6031807c8b03190c2c0457f8c8615fa2bec6430af912ae32284aa894f191425344a38c8a128a0bec08b02f90836033820c81530224054422d811a08b20bfc08b02fd06060458180875b01a41d643ab80d20eaa052c089014910460478410875301a41d443b180d20ec21d7c069075d084e0338212841f019c107421180ce084209cc065027104ce0328132826b019409a413780ca04da098c0650261103e047840e8827023c20940a78112029a055c08901550ace30182b28563180c15842b58c060ad2157c603055d08c60468230882b023c20a462d8bfe18b2328c6410ca10bfe32382fe8953191425444a58c8a1292183c647060d0c1632383048607191c18143018c8e0c02318c5ff0c61194e3208652845f023411744f58c0213d227bc60109ed1e463d787a08eb71ebc3ad470d8f5e1c323c1c7af0f051df63df87bc8ddf1efc37746c18f7e1b02337c7a70cdd1a9e3d386a68e871edc81946698f6e19a2395c7b70e851ca639587288e271cac38947078e561c1a363c72b0d8d1dee3be877a8edb1df43b6475d8efa1d72362c77d0d891e2e3cd87908f131e6c3c447858f361e1233cc7cb0cf11e1e3e5878a8eef1f2c3c3471f8e3e1dda3b1c71f0ec51d5638f87548e6b1c7c39a47758eea1e5236bc7750dad1dce3c987728ec31e4c3b046cf8f261b3a336c7b90cd91cbe3dc872e8dab1ee436a464b8f8e192a3e0c7c50c951ef63de864a8f4b1f0c32547a38f82192a2f7c7a50bdd1e763d185ee8cf31e742f7401b8cf2006a33ac675003519ce339801a8cdf19bc00d466d8cda006a334c66900353e660338f989f67042c0328fb2a0f3066c83c500380de400a7fbc6031fed407e322901e8cab190432a4f898c3a3e227b4c0951ed13d9604a8f649ecf02547b3507f80be3cba20cc097083102ce04880b29e3b01bc78e421980de086220ec097083908860378220843b01bc10e421b80de086a10fc06f043d091604a8244847b025411e423f812a08fa120c09504813c8e04a8f228487025412143b980e20ee20a1c06d028502b604880ac81630244058408580d6021278bc0931e2d060e0498182877701c41dd43bd80e20ef27a2c37d1e8941f60288f30965301bc59446a58d0a1ee43528124a0f713841c35079811604140c4817ca0ef13ac01c46f781da0d4c14346e78dee1b9a83ac04d01e602be04880aea0e7015404880f5015d41c632684c4877f01c41df506f836a131a836cfc90e3b1dd438e474d8e3e1d32803c68f0d6f1edc35b46e18036401c370506b820604c2834c2ed0525419e1378290a0cb06c406d506383ba080a830c0c3018e13227f6cfed04613c9604a8f248d3f01ac02880848943128479340bd8d3e02f282fc0fb0052008481cc3f3010924c633d80a8924b)) (q (ReplayFast.packedGroup 6 0x215c3ec80970122021c00e8095005e024c85388f910d2081c0fa8dcf19de3904716817902f6028404e822508111f7e2b2850284a31fc412888230fea03340648093118213043ef47f184a2208c3f3861b1182231425888d484a3094441180cd0196032404984c10fe2186c1a787f91bbe3aac19391bf02ee20223fcc7f911b212dc47347f9895e12e447a47f190461f9e24d863a8fbf05dc6ef47c181961db6017821884a321dc3f3817710f2211c43e8647019a032404984c110e6407c257876d18121f0204dc8230fbe026c3f3887702ee02440498ccf014621ba04dd09910461f7c04d87fd11b217fc0658091012a00bc0498177053e191c6eb8ccf1ade0944325871306020aec10c8dd28fc7089c2068e7e81371f7c04d85ff0c8e213c32587070fe21ffc3f181f51fed1fc63fc85ff0c8e213c3dd8f73012e025485388030fe21fd42068b16909f025c04a859b0b4a200c85387fe81371f7c2ff8647013621f43dd8f7310ee05dc80f88728137426441187df0bfe191c04d85a50efa1eac3258713053e213c18081771e2a122c460484fa132208c3ef85ff0c8e026c2d2877d0f561834427817710a9213e84c88230fbe17fc323809b0b4a1df43d5860d109e2156460848b2259213e193831b2132208c3ef884f0bfe191c04d85a50f763dcc06680c9012e025480f88d50982198c2f8859090a717142c9484f8bfe191c04d85a50f763dcc42788df2372407c466484f8c8e16943dd8787053e0334064822709b23514603857f063605dc2d491bf064b1304332409b8c1a17fc32380970122021c04a80930b421df43d5862f0916026c46690a71191026e14f82271a8a375c6c38cfd1cfe0c9404d842b2349212e6a18d31031632c23efc84710464264065802f0432213c14f85ff0c8e024c3ef884b02ee214c6b78dd30c960aec441482385e620f44118819115e2032429c097012a168c2cc8853214e2152457c091012a09a40f886470bfe22cc3d188af10213d26048809504cd1c163c287049b970a64158482390462062457cf6b1fed102e69d818b19511026204840b1f4d208e0488095012622bc3ed882b104605dc0518cca999b156c41a48af8196091c05f8291115d06560ca864a915f089c0178247012e007404a88af199a372c10190a7107522be12391c3238a22ba719c60d0c1221fa681c24d0492340a69fcf491fed22be3f88177115d34be3d587011fed33360488093049a09246664cf199e2092c7194cdd812a34bc66e818b031a34fa66ecd2f01220254656818919b9471641587db0122025404981770146372c6668249199546e68dc88029b9b10342514dcb812202540498cc71b96092c6e651c3803a00bc0ff51c1812202541345099819200b40a145238a4617f2603c647012a024c1828c0721311e663cc87a49b771e943c284f49a5f024404a8093199636ec0c78d2ea37f239c1938876a37b099c87dc0cb017e0a4a45cc43321f522ce04b80950b2a167c2ce88b9214e22ca8dcc17711bd46c6323877c829305240a283649a8b191c8d84ce38122024c668ccd1237235140c68ce299a333446e04d338e0e34ca441c713060121f604b80950b36169443e8882a04300ec03b90210f4121f6853887ca377032c05f82909a671ed43164cd19a66063c66851b98312062c6594ce9831a33a28dbc27503ca086a8dacfa3026146ce13791a8a363166c11387bb1fc60bfa8d7c1eb03da17f28d6c5fd03da0c5a8d5c08d0d4146a60ee821aa1ab0dd486a51a78a320eba8d2c10b1f85468e04784350e8546860d68fd6a33f0dfc1df4f03899612ea70fce1f099613447074e1f9dde133c7064e1d9c3e3c0c2678e1c9c3f132c2688e1ea33b03dc12e80aca33706e41868348a333183c329519781fa06cc06d519581fa464e0da80daa3230f6c75a518f888e0ef28c6c26d0521462e136825b2313077c11e5187836609c41af8344a30b34540218d5aa2af16748ab47c98f921ea28c1c423084232d28c0c2831e5545fe2ec867f0f6143ae87583a8a2fb3df4252517b807645e621180a6a21b10dc2bc80e50846029c34786e50e561044209800d003244340bc8230a2ef01240925175812a09dc06d517384f608628b8c103021632928b7c11b06913f0e0328fc2a2db1404102516b80be00e28b4c1d9049a4072273c4e722cf18942fe5165818e031432e85c28dcf0a1c373901ca2c70764124822ca2c30364063821b004202128afc1b7022a050a8a7c43f229d3f1e0ce8fc7026d45760dc830d04ee0d127b3c30d1ecd1dae18d822306210a563b687d30ed61e2c2d6857d0bbe1942147c295018a0a3a8adc33305420c428acc55b1311455e26b84f6a2ab16b432951538b3a1eea8a8c2770699453e1be83b8832b1b1c0ca514d8c6e17c4282514b85321c1c157511d8b2e4472255c4b90955452618f8302a28f167c3d1514584720c5a8a1c4df0b15450618d8312a27f1b143e0513d8b96194289dc4b1094d44e63d9862ea26f17b418251358c0e18ba899c72f0ea123ae27184e1007122d645a88eaa26340241ab512f8506095a896c55b0c5544ae11c858ca253192c2ee862ea24f1eec14d8fe3060944967ff862aa24708e418848b5889e22d2890c29b0609447e0ef823ea23b023c0469110a2373ffc31751198116022488bc1c50325445680f91138ed2) (ReplayFast.packedGroup 6 0xbac52b51a58916446a6b7c5511add236607588d8a1cf03848734fa9834a3ea27f6c1a51fd942b607691a49a070384856451d8c1e147247cc0eb11f133c66818cf0a343019c8d04f03885e3c0a87bc1ab21ed19de0758676a42b06bc0c1509b820a426a14ac5ad052921e60d38878a34f10ec8d3509d81ca42728cbc271232d43ce02190f28957116c25550cd81ca433258ac43316291f1e03487c68f8b00ec3e251f383ce47ca8edc42b23b53eae0dd8faaa42706ec0c150ef808643ba3f3c2f30fcd419e07d9066a4230c8c3ca503b838240ea3dcc0650f711ede07d87b68f43037c3d051d5837647528e7c527239d21560268854a41f06ec78b4f698b0a3da2791c2751e45483628c866aa417022c0469120a413112413c80daa40f111488352058c82191447252038bea0c42900c7ad0c591bce0ee821884af1bcc12b51ff85420b8a889c60b22262c5a8fec3350cc147ee19c887ca3f309bc10f51f78066007c10251f58e76000c00990eaa3e70b1410e51f183ba08728f7c4df0a0947b6074866aa3d73e8c03b4ff380a23fca8f4d0af02e5479e12486f69c83110c13c85870b8119ae720866aa07f1124741c1c1207d371e0ed821299d33b1476885791d052e862ca859f0b3a2e8266bccd719d2371a8f0c6150c1618445fd455d8aba47825bacb7516ee16ac5bd4b758b5e16b45ba4eff8c4a13742a149d58aaa27523e1ceff0f85479607d82928f273bfc3c98c9c9dff0f3c77f51e393a647862b08a109f3700ec7cd51df83ae0832101c1df04054776072843112613c6e3038f1b0ca1476e1b88421081d476618b834ea3af14ac4664f6583ca3d927cdc0df1f35475608e8348a3a7012c1ec84f3072116fe482891903ea241a16fc09700da0b7c16b8f8b0bfa0e1401c45bd8b7a03642df51d18472098a8e7c5f10bee3e2c8e6c26f043544ce1c7913308ad472e14c8f26a393146410751a5831e4692856c0432159471e0eb8f7ea357407437591aaa38b0adc8ae510581c2441266bc18f0312335a8dfc1ab2373120409951a584a602928abc28306b144e60818124a25b182c241875d227143be0c780e1014d426e021909a91eb012447a50ad831e42b2673c04301c2339a63bc3c318ed14762d7851ca1db16bc1919198a1d31c1c15a50db8d6a1c7c25d50b9a17231e41ee8eb0a1730f4c1e28c76a16b182c3174f838c5a3e0c158509381d21d0c7e18683000a01d2843c1db1efd1f263e48ffaa0870d1464050078c3618da787cd331b953c062f182b09dff0f8c1f28efa9d9f1cf47e88f511fae003c0994eaf89b2165c27b4e7f89ba14122b8c5710ade39de26e85088db3022c36c454b8e020ad22a3c54b0be2151a673c18f1ce9335666a8dc5031a339a66ac18f03123352621c6070ca130ce0d191a498631eac610c701055d307e60f8c331836062c6184c1f983e30840c68c42983f063c0c48c1e9ceb3f7c0534e6b9bae31e2720c019000e43b2719c61b0c7138b6020807707221cbc3424dd7879e0f6c758482da1fa029a177c61f05de18e2410c82d089e20826e7c2f10c75361e1b790ee9adf455c382c705055d3516342872f071d350e2b482048273084c35881389a7f34fc73a8e6b0a1e39da69fcd3f1dfe14447804d3f8a2614647874d318a9243a42a54cfd8b5e1942677c7290fa93026057826a81a303440608292851b096c1464c07866a0d9a47cc6890e7a0f3c849432b833e0caa335c66b041d23d607281a7031a127c84e90071105239e1b783c50751237e0eb820e91b3115c84387528057008c0158031006e3c4c23948d58e621d1a466c447077123262728592918316d427285429167031c062865d0b8d22be1bb8418910704140c6817e90fb188c3304879893e060243bc1ad208521ce0d1810b027121be03281ab0d4121a61c285fc90af04640a1485581e60212429c4430b060e1420f484f80de086c01780da908f12943b2c765032520c6310865e901317ac15947ff89b213d22bec6230672198a14ac59509620a542f485e10afa1e3432842958962165414a87fe9007181c31547df89ba1f7a119c4df046616323ffc4b109450e7e1cb839f00711ff619183568167016405947e3812e025485a40a19032026c41180cd019603240508815106e1ff43f1861b013a0d3c2e38841064e16bc75747fd812e024400e80950b2a09a485c883a8fc7208c050863b0c72205441b861710320a7c04d8647012e02440168095005e1f8c41a90a7107609a4155881109b613f42fe860308b23c9a3f1c4ef0fc51fe61b182810bb11fd63018d3e8fc7125c2b640a18142206404d8091012a09a40f887e28fe3392472c85791cc11f8e41e8e330c5a1eac3808ff710210286411854f0fc6028431c87f1107902863f180a10fe3155441b40a18fc6032c41180cd107a20dc30d809d1052171c42085af014220c23f1c8191046032c06487e30c3a18841a7883d019a032c04b80950ab6205441a8841214e0c9c41d85c30b5a3aba3f1c54f0fe2156c2b088350fc6207a3f8c8230a9e18e441e47e389ba4062204c61d0c71094686d8076844b17fc247911a82f73a0c68a824b1d1d026e04d88188143033406484b7098e3b3a04ec0cd0196025c04a85f10c3a186c429409b8136208c04b809504a2215c47188bd013a1f8c481409d8136094441188bd11c6))) (q (q (ReplayFast.packedGroup 6 0x9cc2c6531189be1414988932f80be140a996c32315654276022909ca5e317e40f092f0a65706e41a4510980664422994c3770071200e2ff8802a64f040c099532584ee0912991c57904594a461c1841897af17dc2844bb9a5222ee425b8bd68cfb19f4157532184f6086a98fc27f0b8d4c762408c32a6370c7c1ab4e219c423b841a98ea0a633189498685fc950f0c7c5435317807a01da893c9a713760c744e44993a24e264c4ca5315a61a0b8a989c3cd07ca31e2988c4df0b22409c282530d85464c32987c0c5018e171a986c2a50071449e19183271351424e13e821aa02f019c8494bd9973a10345ec4303863e405c1814ea98c06449a545c31f06462a2a6ffcea91d1a0d4c6ff51f580d247d2089c111022617f2985c49d0c6d4c2614d8299151d4c1e0ed8feca60b182c5c452898c5a3fec94453038c122f32980c455089e2d22914d22918854bfe5bd848d179d4bf61298f9aa5cb0314061834ca5a709c41a6435586460d52924c707249145f697287ba8ca3184425c845b22fa194295ac3230d024662957c341256a0c428d2c5ff2349445632192ae8e0b1c1427b4f8589723e12252c5ed09493e163d587a90ece3c647c284a48f1b122c88a44a3880e128a2bfc5ad25a61e342bf52fba01a115a97cd2e50dfd4a3e150928f23fd4b5690e92f709814a362d692d48f2307d44bb4619853218643c84a538c22184c529478b8f1613642bf51ada35a4a323ffc6430ffd095e1418256a5ef3dd4224921ca5eb1104260504f80e2413a6b7c2991add4bce1c083bea4af180492b52f18a06017c0ff52ef893a15a480351158c164452976c0d904f20c92975c44909814ba62d4831b1ee9486e2ff921aa5cf0a0c3cc52e59ee61292971c6450c862e3a954c49d25514b8625b860ea5bf0c6c90e52dd873e140a96dc2f10c794b661648310a2a30c5c8a88312a5af0a0c2ec52d58b562faa969c5ad0c2619427b7c3351edd4b4613e8218a59f0a647bb466f83b219bc374901ca56f077c95b52cd89ba141a965c4ad0cc5459e322864317a944a626e916697c3190c5f0511ba2521c1c15785e70bc6446a525ca4b0b32166c51a4a4b9732169c52546538c26194a964ce23099e3c22963d2b90621299e227845514cd4b16306860b14a54b0e9618a7f095e29ea961c4b7096229ca960c56112fd48662ff9218a57f0c4c18a809525714af6049809506294aee2248f3e9c17132c2688e0a9c1338242678ee0a5730a9c15480389edf0c5418980950bea3dba7bbc6031eed498e93192b0966f19143218b36a2531ed489452b784da08fa7b7c3351ede0c5495ac2790cc14ace305860d15793da61888f690bf94ac619a8662a55f1eec7b98f1ea55b0ddc20f52ab881a0a52954c2f30c7d0ace0f882b2a54f122c2478b609f9701947e54a3b8b2a28ea512c5a114494976305848d24b94a9614b82aea4fb0ccc93e52a38a921514950c447076d3c6e25b848b1e352f86320864517c14a7e150833f06254a76150833f06213cf624e8f3ca5371df41acc72306b149ce0fa84f89477167c2d08a3a8eb7120c3ad8768a43f487c9394c219e421eac2f58c208e0b178c382454b8a9618c294cc48b091e2d7294bc45b0945493e258924ea52b07d44b748099ed62022949c62509d217f2948c4b909622f0a947cf6506214a1e2fb85f3250d4a3618b831304ee08fa945c5ff22354a26304860b17994a1e10a854ca24b17fc8925009838a4022942c5f906214a0e0908dcaa50316645c05141838a1ff27c2cf8502ea450293fc60322953cae1918f2aa4fb0bb48ff527b85420c627a5c1f512cd1ffe7a587fea4ef1c1c93b52798432152293bc5e3055d49d62408cbca4e70cd49014777896e194233cc7770f51185e14c86170cf129563048a549e2b12dc7a74c3198623c52938c61b0cbd49863049260a4df16a4923526d83ea49ae14c82ae90d30e0c43450e9a1d2192a8a5d14b0c9549a615083330625499614c926486f707141bd52678b32165c5ca526583e20aba931c5f51eb949862a9862ca4bf0cfc3118662a4bb180c88d44e78542139a76aced907863b52901d2030cc5496e18b9259862206e40c152578c8613642cb92559e9613da618c2991861494e2458bb6a4a3035c1a6524f896e2eca926c48f091a2f02925c5710a15469630591a4a477167491d42b385320aca812c28106b118be812862ea223165c88852498bda0aba923c6130646194a922c6210a990e161c283770a0507b60f681df0a0948a691487cea4871584315524185ca48fe0db81150305487e19a921ea47b156c2ec52258c82489291dc55b24313c063be87a30f563dac780862c8f87158c26e87c2a27f44fc0cb4cfd89ae15442ce8dba8c1f183c67e47c38c3a150a2a5c54b0f551e4e3e18792a47312e45df523789723aaa804c359201218b28c8d19118f548d60118204a46706bc1b35231a3d205c2890c55b1e411de63bc86309ef344847bc8ff6a45f1ca42ea8358a45b182c53d478b8f161f44329522b83fa1422914c7ad1ff546662d79198a44f06bc06d52258efa1eac7fd4fc780ca3f1a3cdc31f0f35200e320877d0f56200a911c26d05253db67b682b4a443079413a8244a43f199433186211c81487630d8662a02f405c32951278c8e449a90dc6410c0e446a90ccfff0c61485e303860d0c0a) (ReplayFast.packedGroup 6 0x316e04b8c3d0122108c60e47c1985a1f0441e4c559fa20eaa3e0c54f18aa187406680cb0f8234c23e3c1a3021612043e3873d1ea204ca62ac093012a49ec2a782ef18aa210440c8c59863e207262ac01d005e081404a8091185631bc62c824d019602fc1499374985b20f42a7849b200d309e08590f718e5238e41d9375044e206241acc2718aa094c63647e3812e02540498c8f18e2313441a8c2d0fc63194481857918b6325c32e939d11c5410e06680c90991320617d8c8098cb024c626809518e20094018801d19024afc17d889298b702546388097191e15e464b80cd019642da616c54f0c3a18e404880cb017e007404a802f0a9e3194177820518b630b47ecc29304c930b60488c2d012a31c4126880c98cb187428680cb012a00bc049854f043215242fc8c65062e208a632c0cb005e0864632801d27aa025463890431fb23ef2821c09518e2076c0498c4d012230b406580c9049a45a411582f7208520d641b855110694f5e64b851118c94f561028c5aa7a7033406590070b854f4601b80350555483626e920ca79f190c2cc877ca79b137c01a82392256429c9e5c44308314f2604a8097214d48ae1d0922aa78f08e48e893c584d203dc057429d853a048c158523d8b3a48f2542c55b0aaa2a1209ac10302694f0e3068d3324d54a5694a8a02a78317ac15753bf8e6e1d7a9dec59d0e09417682e9366a7773ffc93051958b4a46529dcc72d07254ede34890eea76b1cdc39653b383524c9a9d8c59d275f135c6dd53ad81d623e23ffc5970ffd4eae3069130a6c701249b153a98c4a0baa757d1551fba3aba99ac4e50b19498e72f8d9f05763ab2909c1b5035e498a84fc4e50b66163214dc29b213d483613a854c87070e0c20f519583ea1c128b9c5fd0a9a3e2c8b95095804242528b9c27b05a608627e6c5b323f53c1e22491949deb16cc9384e6d889211048784e5183764cd267cc6210b661512116ce6d1ca208b467c4ea7885a10c474f46f98df240c26e6c103033a3f3246ac371082223541c842ff864e0a7c17f4dbf88b63732667c239062a0c4408d9212999333246df8cce9993063c6674b43831e06246644ae79d4e144c7294aa196862b9c1938aa09ce3077416c91729cdf10ec9064e6981be01da6a5c5bd0b8211243314b3d84f20912390cb3d063a1c823feccef0ff934f66728e6f1dea14647834ce599ca39a42878e7099cb144c2888ef699a7334c0c6818919c9334e669818f1b8534de69b8cb69a5b34b46554d39997634e40c58d4a9a6b34d40c58d469a6f35240c58d369a5b34b40c58d3c999f33840c48cce9b7f06346df53a78d9628442a88a168d97156c2aa8a0c839b03840c790ef0d9607323b6c76d01b54e9601f80768df71b3c37d53a3821604ca9d0cf4721fd4e7e8d7823ca73b324c24f8c8ea73711044574fe9833a3fa29ccc10103051be637c82869ae3067c6b8539786e610cc1d55395807601da552c60d0c162a9280ac01f20294e4e14f8300840f017c01c8399040d1b9e0ec82490dcd405601a83a28e6b067480a81308d2f1cd434b4fe580a2140c1024e0b81de3f92704ce0b1c1109d60f2827504314e4607d900aa71f10fc1be83bea71b443c1d5938b80264e2600c8f7ea70f09cc8268f2ca1670f2c8594553887a16c2161c06500ce0b0a290c5530a41308613e821e8e0b30842ef8704984330843165385895e134a103c05f040d4e0e22084188ff30c6c3cb87f8866f073c19b8368a7031e243e8537d835a4df29bfc5ff24494df6078842f0de94dee02f8faaa27b1f3489e52df895a4b7c1ab537980da4afc08a8038a21b127c6e9474b8a32144476040ab86e610cc034808f03461a8c34d874d1f9e1a44207901d02ee02aa116c579086e108c886824b0012001c208822d0dd61d2a886c423049615e40788437221a02a434786e50e5608bc0bb8412a08b018c82253779f1608729bac0950122099440653738a6643529b8c42123a54dbe8f983bf25e600dc167821ca6db06ac23c9326a6d710e44735369885a11ec473536788660dcc1d45365834604ca848c1ab21214d8e1b783c5071d43d687790f50f71411e2c39046a6c302bc9afc02308314d7626f858ca5970c6c965535b81d201da9acc4e522551216677931a88bb040c22e8484a6af161c20f535582ee407a941d28308e53fa607381c71fd201da15fc29f063a0afa942d12b04724a129a9c4c10ccd477e1cd87dea39714fc84946e183ae1b848ef50ad808642b2880c1a5220143ce07090f2961319045844b118c822c42875c6032395128632284a09f7f01947df4ecf80ca3b3a47cc3db008201da3d7c8f9079e3d443d78017000a43aa9a8c08b18654d3e145828901b54d3631085bb0cc1490e3d99242a55f198413c92af062a046c0c15131a26218b28cac27323294d2e19e833b01b54d260e284d2a68f09ac134828904894d162588794a687096c1ad83149fe303147f853418b1a3c8c2a6533fa6620a4299ec5f30bea047a99dc4e10732140a99cc5f90be20b92882c043033e441299bc53d0bf94ca63128548a607138c0fd850483db07b412251e1854a0d2273cd1e1260538be4bf848f130d2c46323864316212c263228647161133fe0498095062d33c66788e7919fe094c7174fab812e4ca2262c4c51f564cd60e08312a66709b4120533184da)) (q (ReplayFast.packedGroup 6 0x32c2543d1b71959240e658890182a2055460d83d3197523fe0a68ca70336457c65248fd82a232c2291c5290a4515c62b2857091e30fac8eb48e387860f3c644487f8c8621fa33cc4d11bc9148693086790a41212e664884a91932a84587831d15b122f656b8b41063a2c32450c8a1153e0c9c57248a186460c7c548489d95420c8c18f8a929127132c6be4885953a0c9c571452189ae14820e3c0e7038d21fe3228647160d21062138421197120f617d8230906b111c8e5853f006e0efa415c19d08f604da411c1031f7d207e0468fbe903b037c8104819888e0efa40ad1b7236609a2406c43d19291ff67e18ecf0fc7005c1d447dba5e208023ecc31f06462a3a3e1c323150d1f065818ac3063a2cca3b8c97d1e9627123a4c5a704b11b9e02980848a8f166488a4025804a151c666463981264d0c41145478a9e18e424c85468c7318e440f467d8c8e190c44846398ac20092113c227012e024404a809301463404665840d02ee22422a4ccd71a71151e1cd80cd00621f7c1df83fc881717fc94d440981e21b9a18bc7fd2421009601288bd089e23c2012c025019a00c41df80cd006200947c483b685d3187431b42b180620efa116c097012a2322114c5f50bf2150a04dc5a12301009604d8025107902ae6a08cdf031a36f204fc40b1a55027666c8db7031a34ea012c0250c3e153c1788638804b027406580c901562064012834d2579009604e809f004a1f6c04880930a9e186c803930b02ca207c1ea817e8157027404f87db102a207406580c905ee0a7c18e8345015607c4114802519c508a640e81c30cfa2042055c0cb013a032417b8345103a205418e80bf05261f8c9ba40258242205440e80250192033405f80cb0eda153c40882990562057c37f90071e321c2442092471ec616a42888547106d027e06480cb013a0254049854f1c660d3431c85f50632032406684c901960d3440e8815108220644158829063a48da04ec54f05de027441184090141027606480cb0a9e0bbc04a8093257a0cd48ec85f505e618e204dc09f0156026c04e883d0a9e1dc406680cb2792170401780cb043620dc116822918d508b604a82e9012e339404880930a22143c1168dd485d30ba4288850f1c950ba674385131c9908a62898c96815702ac04d40e3831a336a055c0cb017e153c055409f8136027406580bf0a9e137477f9329013e02ae14982ef1079027e7a4883d2792033406585c3003a00bc2a78e3327a60b140ff912908ca4b3204dc09d0a9e0ba404d809f012a024c2a780ab01424af419a831706b61d242fa863911fd02ae87d809a813f032c05f801d010a0a4c2a780aa813702742a7809b01c6027a0bfccd51a6d038e06580c9017e007404280ab069a4bbc41e40aba55220f204fcf49003a00bc0ff880d0122025441a809f18460924614409f8496093462b409b813a4f2404b8091010e0254049809b0a921f0c3ec88851206228495e909911261f0418e8c4b18de30ac6418c751872089c11480e308660dcc0d1810b015602f47d3840d0d7a027c0bf47c3813a152404d93c9019a032c2a787c310fe22743a485c11ee921fe065802f09ba187493c47c3813a032c017854f0f86186c43f84dd24f121fe7ba93c9019a032c2e047c3813a15249e487c310fe1d26065809d279203342e3802f04421d249eb487f819603342e3890110fe23f42d6832319091f0e9e480cd0196170c3e147c1812a024c6388c8118991d2628987c08a931d242a447e38122025467847498a9e3d2405f801d005e021424e81ff2299152604d85491141026e0488095257a099c04d4549910a4af4449831d06a2009406480cd017e032c3b6854f05d223fc17a8ae685d302fc01280c9019a032c3b693c909ba151c2a486210b85027617487e3107a153c3a4809c910732a42798cb4813b032c06480bf003a025401780930a9e021424e92a9069a0a4c60e85f5013a220c18c816102b608144718cdd0fb530762a780bf003a4c2c04248838a9e18fa3f1c2e90a9e20f43b8c61f017e0074042849d25b51d2680381671c650f1e04a8093067e49ea174c8830ee21d243f18837107a143c289864d056e032c048801d012a00bc049854f1c66086c1028c5318ba311c6128c6b03b209341e38c6122020ba411543c78c9a0b2c32e8c37078e31a2441c749106e220c3b887490fc6153c289883d0196032401782ef0696086c420881918b23182441c7710f8f025404990ba8ee31d243f187710f8e1f0606580cd0b8a032c0178221012e319c04a87c118d6143c2c788fc8ee31dc43e3c513106d1dc601680c9019600bc1108771028630da3b8c0cb005e088432680cd01920f1c2608c68878f024c62381a3012e319c1b9843300620074240849f097a1dc47e883a907820f1c1d18c628f8331742bc8c6a8e93032c0648095012630b43e087490bea18948ec474991061d243e08c2d0a1a1f8c06580c9012e0254049854f183a150c2fc84e523b20adc41d87c71932120441447c78126309c2bc8ca10f8e313a613c0950126309c6244c1d985a03340658097012a42da3a4c749110730b482147498e921f0461680cd01960324016854f0286189416c8d308e9314343f180970122024c61a8c1d188230f424f8439034e0dcc62d840f0e8e1d247e886bd07620eac4418477078e30bc61f846f1875) (ReplayFast.packedGroup 6 0x40d6073819907aa120421c91f4989b096c14841e98332306c04581e9196e143c21d903483d3022c06b85a91836313401b81e903ba079465483bf0a8232547c58437188232e2626cc1b0862312e085808b0332035434e4c49856e0862441c071004a036c1388db6901b03ac822450783660704653880d197904b60f281dd04f613a401b802f004230b4042812d196e14cc62483b507da32fc8688507110605b462590cf189904b60108085078207946568cc1011a08540ee827b0066143421d812d075e410c8108ca2a08730b4653819d01de3b3a096c0332042328c0968481038232f2620c58d070504b66548ca308f632ec2408cbd03aa00bc01480db088232e4096866d95ce306a096c37300d200fc82486770e7204b433646d583ca32b40ee8ca9005e00a4821853f0daa310465b504383ca32b40ee8ca9006e00bc0148819196e120465e84491e821974672906f01fd40e629f8818a04306f40a1501d88f604c465d819d02ca329a7dac0fb04de41a46584fa183ba45b27c4c3cf00f53d2e07e90649c9b0b5c725cf130bf938ce21583710821379600781309bab33046dbc5cd195d35061b893709a77131c65e4d3984de32bc69bc27d187134ae0d48065057604e47eb8fe70dba00541094139801e004409c487384261ac443942d985b232ca36ac52d197e031c06180c5017e1b5460d8c9918691b560ec81f10a7e32dc2968cbf0a1a0374063803f07aa01dc45c86830d0a32e43728d2b0daa32bc124916303f215cc95688829a5734ac2168431196e14fc6604d2b81fa329c06e808d00c632543a18ca30336067c6528cb305b2457a680c5cb197d339668080dd01f6306c07e8ca719ca32ac0628d37196e34ac10d4d3781fa329c07d8c1b033a023403180dd079e3e5c9d24d31a1423302695c037018e0efa680c42b085a33c665c938f196d3396046819d21ae325482982b7085e10c46588cb3197a3304671c35b2075337612486f92072407266dc48118a533660d581a11946329c0a58c631835335e6588fb51951335607d8caf07e6319a666c5730489332e1f9853322c20ee2664c01d012e02fc0128cb9197e02141f98c37196d328628685c4993301ac07d80da992f32f464b847718ea32ea64bccbd12061cdc63880dd0752004c0048cb100ee0b341658687195646846594c8f81fa329c06e80c7018632d48c188f907b61a343aa8457099e32162608cbc9907067c3a14c73811a3f5a638cc7118ea31cc640c14d19610f7e05b80bb085a10ac2178431196e32e465e8cc1012e4e3c78383df195d31d60aa8cb098e30544036842d085610c465b8cb91982025c1be938f1e8a31c4312853f01024c52639c173059a32ac60d82b7016e10a465d817305a20b1c21683e3196e01f497986830a1a3ebc1084c718852025c216842f086232dc65e8cc106fa0edc0418f4098df32c41668caa98db0de48b54c678bae32fa61bcc6501de01a4215808f186e32bc6338fd7033a066c651923f194930de0778373085601ac07d90e5230630dc65e8c6d033e06740cd8cb3194632940a9809319763d048598cc10ea63f441d5851922be0b646554c6da1ca460c58180ef00d210ac04790b318d71d0c3a74c37a1ca460c077842b099e115c3a98fd1186d319e633819d18d323f46514c6780d2023c21580ef0e861d3c1b98fd1075614349b38ae701de10ac65d90b308f6460c2e78ca307f21b9c2b78cc102a203140638f3b0b8930a6216806901e211242218cbd1972023c6148ca703423f5c7e88c3718cb0f2c5814c37a6ce120423b8ca302a632ea614c08f085a01a46158c291fa23f5c0d58c3698c730ac65780f1007e01dc3418737187e33042248443197a32e49b3848108ee328c630c14f1975317607c8c1b185600fc03d4c5b83ca07741344c5986b632c2629c1431945312e01081e503ba099407d8085195a00dc624905f197632c40b08151194e328c2688065033a312c65380ef197e0d4495481cb0d92329c077808d274e14fc3a18c4f88623302625c1e503ba4e4413246d3805e07746548c4b03ca008404283f3197e07a41f685071106313482d8cb5009600dc6248cad03aa313c12381f90da61b9462981b3035e32cc1158ca498a732ec65384d11405313e0ee81e5004232a4625808507e632fc0f483ed0a0e220c8338c4d995a32a46578265049225c2625c1e903ca32b40f880c701f632bc132824918960fcc1f68cbf0a0e220c4b84c4b806e0eda624c3f1188f0edc063808498833d0493a4c3f8b9e32ba61ed00f18770d846584c398b9e3302614d367185230de0a58ca2985311ec6144c358bae32ba617c5cb198130b60b08cb098570f3c1e58c1b1853058c65d4c27859a32c2612c2c9196130761f686e68033019c3518f7f0e9a006420a428d818e09dc1464b41811a421a587ccad22ba3292583c01923912c0e65d8ae782ce32c2550c0f1153b0f3c7374a9380f20946001801104a10f7e28681b5088a01c429f852b195632fc0128a9d01b603e460d83e515260f7c65c4a93811e10ac03c43df8a5632fc07c8c1b07ca14fc655850d036a2a846598a9319464e6c15d8cb504223e841ef4a938a1a2a4c15b821115cb3ebc571c68300f92a8632e9060953b16ec54e4a9f88563d1465c4a9d836a11142634a938286215c08b85349523414c6514a8f91fe)))) (q (q (q (ReplayFast.packedGroup 6 0x33c655824f0116000c0078ca5036e06e46518cb323d6438a127c14103ce033c655819900f106be0a081e7019e32ac0cc8c2d035e306c652808b00f1050607580ef0281079e286812d196e093c60d8c2d194e0f9c1f683f1196a32ec26881e7025a32dc9c780cf1956019c0cc884118d6115a1f3c12d196e035c1de424f8a1a04b465b819901ae093c1dc914f06ea32e465a808f0ee5093e286812d196e035c25d8cbb0a7a32d486a8cbf07ce000c127453d8082093a25dc12d196e06641f48cb5008241140f3c08f03cd04b60678cab033210b40968ca3036e06fc0d88ca5197a329c04580ef0daa306c1e784bb0a7a11dc65d866b0a2632fc1fa8cb50ee7010482246f380ee00241d5453d819e32ac0968ca30362329c07786d518360f3c216866b0a3233040968ca3019e32ac0de81bf01ae035428685130b8a32fc90e856e8977033c655812d194606640db8ca5011606c465380ef037e32f403386d518360f3c21680bd0ee63f5c7e884cf01ae035429e84ba8dab04b465186d502a61bca37bc3c321611bce0968ca30362329c0df8cbd099e32ec1e5847716b11b56216812d194606dc652808b0332033c65580670362329c07780bd0ee63f5c7e881bf197a035c06a83c10de632ec23b8f030a7b0ebc8d3864d0a1a1714660412d885a033c65581990daa329c077812d090232f40e081bb196632948b882bb0a791bce1e083fb07ee32fc8408cb4825b1b54653842d01de1ebc60d812d16051b5621680cf195630b40d781b50366306c6528cbd196603ac2409050825b10b40678cab08f604b46538c2d035e06cc60d8ca5196603ac828412d88f60f2c268812d03d31ad43b18490825b033c655882b025a07a2369d10719690f9e0678cab063232f41f3807d0d061a1c35591a1196606f40dc8ca3194a11e48b89364849f033c655806703323edc0458ca5036e06e41274383a35e091218cc0cf195606640df81c1049d0b5e8298cb2849f2a4465941e9857632ca0f3d38f197103a607680e90283329c6168c1a825b06640de81b90382328c8b891b91979033e09680cf1836309c59440cf819e04b40d88ca701ce06dc65281bd1966030c06a80750d061a2c37286fd0282086413a81d503ba32b465491e7045641046574141984e04b2067c12d01aa033c064803f008232a465a81dd0436086431282d7028231b2096c1e7025904fe299821a825b328c60d812d027d079e5738382832f0f94075842f208904fe65381b3196606d465e81af194a03540cb8219027e0adc6608fb3087a1acc625871d01d21bda0cbcca7036632cc0d78ca517fe30040f381dd03ca32a4656831905f6073c48589a9032e1b1c362864b0e4e093c4b2902504c904b660d80e7025a330409f81dd03ca32a4656803f00ea1a0c34586ab0dfa1b4c65981e923ce1bca369c19903721b548b88132825b306c0738199086204b43698003000a3efa369c12d01ce06643698075001e46d2369c06303323ee21c1cb29185a035c0b682c5059e0e0c3698381027e332c66089eb997e3ed46db4383985a05b465d8ca3194e32dc23d89eb196e2ca416282c9192a079409f8383198132560dd8ca519663c746564b2981ae035410c827503ce1b4c6568cb71652328c6588167197611ec64a81c1037632cc6528f1d86320bec4d74c9584ea035410c81e701ae1b4c65b8b29194632c40b38cbb08f630b465389eb997a13344f54b29995a06f40db81bf02a632cc6528319197a32ec17d8477135d22e635a8741075d0e0e15b8c2d194e03bc1c1483d9ea64da21e8c291195d04fe06a821b0a5a472c65b813f07a10eb67a98136827f32fc06a8219027e328c1d68481197a07040da8ca715ce07a21d6c0d5043204fc6518cbf056e086c2868199026e1ad47a887410d122b9c60d83d500f600241d643d181aa086c2968cbf239632dc10c82b70a1a066465d83d1027e328c23d81370d6a1d0421683ae8de732fc3798cae8df311dc9b584bb0ee61cf237bd02f195d141e24083ae825b16a415b80c301aa086413a821f03ba32b4654808d0dee141c0968c1a8def0adc13a8cad011a035410c81dd1952008410f819901ae030c65886f7010a1b4c0b383c1196e32ec21d847b01de1ff237bcc1b03d2325465f843b0a6632da379c0c30a5a43148db82688707066421d8383090232f40dd8ca522e214f60458fbe87073b3c7e3808d0657004c65683b10a1a46da0f4c32b03d2330460d80e71966066406b80d500c61bcc15b8f93195200fc610821904ea01d4286853d0a7e075465686830d0e3e2c65b8c730dca22e421c8cb9197a0e0c0dd8573107a3292379c1e91982306c073819901ae1bcc654803f1f7601d465286830d0a06ec355872f197a04dc098848108f2005c65b8cbb0a7e441c9c78cb526e232e2379c1e91982306c0739043196e0f5481a807d197a1a0c0dd86ab1f663292195c1e91982306c0738cb30332035c06a8caf0de60adc82f8fc90c9a1c7437e832b0dee0bdc1238f230b8a32b429f82fb196e329481a81bb19791bce60d8cb306a6039c3798ca9007e1be41238249195a079478e8b29047e32dc2868587117232e20f4cdb71836039c0f48ca5037632f421e9067056e3e4c6548c9520d309d40468caca0cf32cc65e80e703323f2438e902ea0bf039c1a9906d065d410e06a853f2351) (ReplayFast.packedGroup 6 0x50408a8ca5011606942a08cab00ce045c08c8c410d421bac625871b0d7a0c6c080803317fe315457385c7195a193432b81db05f6440411585fd1fda060415e82b909aa166c2504c5580ce00542b98c950bfa161462a4c958cae1322634c6f302820454652808b034a15046558067006a045c08c8c410d461d3462586bd063604040198cbd18d232e424f887905f632b4573857318d710541b9881898d3329420f8c6580ce15cc2c38c55a60e32b2620cc41197a10e440cc819196d310640c8cb7188210cc65c4c4b8de6050408a8ca5034a150465580670116046408b80bd085a10ac65b8cb90a6a4e3a620c5c10b8a160c32b85fc8de705043794c3d8ae62b9c65646f39982310408a8ca5011606942a08cab00ce312c351874d0d421dd401a86f3197a30f428c8511196e32fc9c783bb19720fac24f91db196930f632785530ae630f2379cc4b006a42ac65b8cb10a8232ac28c8067022a329404581a51fae1a1c7e8815112021bcc60d4c4b887610dc6784c41998215046558067022a00542868c410c4230f46258429087a34ea625c5730a1a330465281a501161a843ba85b10c9e32f47368015099130f608a8ca5034a0c6c2a08cab00ce045c0198c3c988314346608115194a069418d85411956019c08c8117006617f42728c3d95ce32b40ed82fb187a08c42bc8cb9168200d4214841e987b022c7e7869b087610dc65b8f5b19712b9e18982448a83309c57345398a7215042fe4c33882a0bdc6664b29806a40e2573c03304312a7e43c8cb8950f0f3c6328c1a92cb14dc99b48e7835a23fc1658cb2914b06ac0d08ca31902329a439c063099610bc0a087430e9e130c2734835806e0efc9c78819077632e46608445197a10a468083c107de0fcc1f58cbb183632d48c184cb008223623b9c56b274e32fa39ac2a3250e4a4a38cc4810a3221ca37cc1a900ca050437c87190d061a1c39b86ab0262003c00b86d5198220d465b842d0f4e31cc2868a868e33050447c8cb506f201dc1e083cf07ca32dc65f853307751be60d480650282000c0048005007e04c465486b51f8a46cc3a0850d0f4e32dc29f8cc10dab10c47eb46d380ce32b404686830e8632c4338ccb30352328c0cf814d194d10061a48ca48633133c0d08cb7085a0c642878cbf07f632ec2d786f88633133c65b842d0b9632fc1fd8cbb08ee230c18c42df996a32dc1b7842d00d2025c1e08141002a11043388cc10da6329c16f806b01f6326482d869904e232ac6568cb30a32067c62a8c7285bf025c2208671198232dc65a80151836100436a850d0a3232ac8d9826f20b6473c6548061236e47e410d8cad0066339462082df19451b5621681411b0d1b4e65b842d196a050400a8c2d01fa306c82d8cab0a32361a338ccb7196a0f041398671187a329a338c015088209cc64c8c1b085a0504338850d1b0d19c6020842d028239048508cad196602340cf90448a7b1d0465a83c109a2050429e8cb700d210b41b788e70b9e0eac23b8cc10a1a32f472090a1195a32cc046819f0cdb0d4c64186c9039514f62eb85cf197e3304298c52b271d139e0a08cb9108210ac22b44bb888e00541398c99003a00943db8cbe87cf30b46538479011e06842178141002a30cc7e1939919490dfe6398cac86fb039c03b4329865206b40d08cb3194e316485f4329879e050421d8069011a1d0c341832906fe146465591b306f90dfe046843b02820f3c338432982820f3c2868670863305040348c2d21ca329c65a81a107863f52117c26f0522091c2d491cf085a0e9422082131972412439c873f1f9e1d143ba83190a620dfc6568579162a19dc2d8822f05ee0ca40bc8cb3194a47548b9437f888232e482487410d1a0f3c0a0825b06fb4e946544319a36e086c65681d52645084e28682131956093e13788150521084e286842d028201a400a85191982112413985c11e5a42842b9864d196607a434c80db195a024c0ed8fed194907a60368ca303520aec0688351065e1c6438d8fc51bca02f20deccaf197e173466041af9d9e0ea2067d0a3019e32fc096c0230f6e32bc6168ca701da0df465c808f06ea32d41bf8035002a21042158ae7197613441eb8457114a1d3c3a18c83033a066c6598ca3194a42a40a184e72655033e851837d19720dd465a836d108210ac57383d9028230b46538cbb09a2115c3a9873123a632a483e8c34802b06640678cab025a32dc0a081af0782005465e81bf038206ec6518cb3194a45c415d808b153e3efa00ac1bd183631a421781bd183606bc1e0812d196e035c0f481b91966437400a41e9994a10bc0de8c1b02824d4423c8b02837b06bc0968cb701ae0f8c1ed86d3197506be0a081af085e32f40de8319183506f60d7842b197204b465b81bd1976079e1f88f44837b033c65581af085e32f40e08cb3037e328c15d81b5194e06ec8b8814109a2084c39a41af833206bc65381e7196606f40dc81c1194645c465e84cf049e32ec23c81e90265093e127866c83cf05040f3824f18360f9c0d78ca7019e32ac0338199017a1b3c00a8ca3037e32f426781cb0427030c06a835106a60a4c6574015819e32ac033814107ce06647eb86dd0576084c00a8fbe87cf05040968cb7019e32ac06b808f011632e4652837d036e06e40dd8ca3196632f46958479076e0fc465d424f8282)) (q (ReplayFast.packedGroup 6 0x146c65945c78b8e139c013802d002a0ed41f98cd5197e036c13f82711ba9171e01a801f188d01ce2e380731965171e11582b70032328c019851b857632ac05bcd39043101ce0398c1b0852009c0168015016e036c13f8c4e816f3354067842f197901ce03980b7085200d417e407380e610a411582b70032328c01386831f5e10c421783df198232f428d8cab0576171c6598cb119c603fa2e3c4e70a1a08ac00c8ca3004e005415d8fbd196645d465644e7806a139c1df453d8b9e34c229ac30d1959139e00c8ca3020210a4222843f197a32e40d5808f02823f0c0a08019194601942148445197a06ac21f8cb9011e1d0c341803508f20eec65d83e907e232d447c8c1a845708ac2228cbd0032328c21481ab0282040421f8cb9011e3efa115c035076e0f0429a8f510d12139c60d853d195608ac65780e900f916169b98cbe8a3710c45948cc0845700cc115826f0a3514f62738c1b0a6a3d4434486b31f3a0f042c285c7195e02dc11544e78a6a1ad43aa83c1185a0fb41f88ca7196a32ec26884e70a7a32bc11584bb189d171e1e085838b0601da2c2d35b0b07001c10645358032328c2c180bb0346329408d811d045632bc01a83bf0a6a30e22c1c01919460404098454184a23d62115c0191946019401a854104de09c41368cab196632b40d4808d045605047eb45758d62371a2a0c0191946040401a8027005a005406d8c9901ba03f460d8ca7033a04c47df8f510116000c3448ca500ee046c08e83c107ca3ce465f451b8862330429f821a865b09bc15ec033189108ae36e90891b8d046615b821c803300d428d8cc10232206400c851b198209cc657827d1956019c08a8ca504fe32cc13c8cad05f6076c074822b011604046588151183624040a6807d194e1a0c34483530dca1c5435b87430d9e0cb40e58231030210cc14a41198032146c660827d195609e46568273195e03a413f8cb301b204546528119022e143429a82bd196d146e00c85cf195e09b41378cad1956146c36d85410a1a3ef22a0c51b0db600642e78caf04de32ac1368cad03b615048e48cb68a83006406c8035077d146e08a8ca50032173c6578271196609b465682fb04de32ac0ed80d9006a3f3c11885730af2107c65c42fd80fa0f041db422b803203640628115194a046408b8035004e00b40d3819b034a32f46538cb31e8230b48cb827b1982306c6578cab04562a8465b422b802a220c65f8f4d077d0066016822b0032329c17e8cc11e9630fa00cc2fd198210c400c45178a8232e200cc115194a066c28b8cb7003232e428d85418a1a4e3a28dc541195600b401380150456036c06e8517196e006465c82fd1982046408b8035168232b420f85890bfa172c65f852f077d145e17e8cc1005a009c00a822b01b603742a08cab022a329428c843b0a2d006617e8cc1005a009c00a822b01b603742a08cab022a329421b8019196e146428bc517194e066c2ba451781ba30b46158e6f1835006600c82fd198208ac08c8117006a0efc31085fd0a4a340200cc517196e0bf46608437005a009c00a822b01b6037400c8cb30a8232ac08a8ca5020200d41df850d0a3634ea28bc2fd1982150465585190b090bf628b822b0b8a005408a81170232006465985c705fa32e428685350b0a32da17ec5830b0e0bf42fe45c78a2e08ac2e14585805a009c00a822b01b603742a08cab022a329421985750336329c6168c2b0cd6306a2bac9032719146e033808b034e3d6405e82b70d7a0d3c17b88788a2f00b401380150456036c06e8019196615046558067022a32940458119022e040401a80330cb219742fe8cbd034e145c65c8435093e02f435186bd0e9a21e417b851b048a32b45a0850d0b81146e2b984e518d5145e2c1841e89430b2c65842fd8cb20b748ec422b8a8232ac0a0822b195a045465282fd196e111421f8447197a32e466081a7093e15e425089fc85fb15046558141045632b40ed842900ce0454652808b02022ffc6008585198211242218cbd1972069c24f8a8706e602f47eb86a31efe1af47e8874d0a2e146c43c9367082a0bf423e85751e4d16160ed8429022a32948e485190dc62d043a081a70b0a32f41b98441197108ae00c8cb3045632c416588fe845710a42a08cab00ce0454652808b017a1a847eb86a30d7a3e747e8874d045633042e3843f196e14645838585885216122e3c115194a022c21485411956019c05e86bd0d461d341158cc11fae3f4408080331972128412282f710f232f42228cb70a320dcc2c2c9030755128665c8cc10852022c03386a30e9a3f5c3438fd10ae6450c250849f197a111465b851906e60eac2268410894310a401a801f082a0dcc1b88cb7196a0e8c1e083ed057301f460d422b8852040401984470892110c65b8cbd1972127c43c8373186500662a08cab00ce0454652808b022e0404019831b034a1bcc0a08c4b0d7a006421484470892110c3518cb7197a32e43a6849f10f20dcc17d8c3d082900663798141022a32940d2831b0a8232ac0458119022e00cc00a822b0a1a14d465b82bd195a2b9c15c85730b0e32f465c8439093e006215ec1a5006a076c17d8b411f7a10cc36d8cb91f9e107c2b9823085732b9c2c28c950bf908ae3798141022a32942a08cab0232045c01a8c4118d208ac65c8c651e8508ae01a86f318d2) (ReplayFast.packedGroup 6 0x646518119033a329c6168aa1183501e60a08073196e006465180bd195604e465e810100f206740d4812f194e32cc616833118360cac6608cb90a320dcc3d3873d1ea240746584079817a32ac0398cb7099232cc03c827704fe32b4660808d03b614647bf407980f20af417e8cc080f302f46558221056e13246598073196e04e465e849f017a32ac03c8ca50032328c032803316823dfc65681d7061a3d9c8ae8ca92316091c1a886f5195d127e28685191a6108862648cb3027232f4110849f19820af4224865d194212f2264c019194602f465581010576127c66082bd1f7d12f605e8f591955127e11080bd195601cc65b85191eb20bf60398cb7017a32ac28c85a9027232f401a8027005a0054046808f116a32b465c8441083e036c83085892489088605e8cab027232f40398cb7006a005406c8221011a023c6568cb904f2107c66084c90b12146492288b4844302f46558019194601947eb86dd0442330413c8f99195908860398cb70a32084208ec139023a32f205ec139197a02f408ec0d9002a130205ec14100f2329408e811b0032328c0808033017a306c6168ca7033a0bf46608965057a08841d8c2b71f7d0bf603c8ca5023a00d400f8027005a00cc10c821b2632149c4f540bd8032328c0a0810100660bf434e81a9196600cc05e433188921974837432b88823cfa17ec139197a00d40479383197106f6286821a827301cc65b81010032328c0de90910d6a1d047e28139195606ac240806502823f9c639832a837b04e465582b7006602da09cc019194604e415d81bd196504e60398cb705fa330428c8019194606ac2408101028204e47f341bd8662329c0de8caf00e632dc17e8cc10a320ec403c8ca50032328c08082b719620d6c8ae8cad011a127c07391e51835127e0d584811f850cc60de8caf00e632dc17e8cc10a320cc41d8c073196e0064651810104da09c46568cb3057615d48484331828201cc65b82fd198214640de8caf0032328c240832d9a5632cc658835b201d0bf600c8ca3035601cc65b8481020205047e182bd806a0af20dec0e90032328c0d58073196e120401a81190a3233040de82bd811a023c6568cb90453110c9ab41bd8032328c0d58073196e12040808fc28233443c9c583b080f301cc65b80191946019404581a300f232ac1968caf057a03a42868119197a120421c86a30e824e241d84119823233040de8cb30cba00b41968caf0452009c00a80e905fa418406d41bd865a32bc03c8cab0032328c15d81bc865b046466080791956006465181a3011601cc65b8101028210b4658931d1f7e32f415b82bb19c632ca17ec1191982006465181a3011601cc65b80650852110c22486a3197232f43a082fc857b046466080191946068c0458073196e019465780e9065a1a8c3a082bd0886112465c8cbd05fb0dcc2408a8707510af665780e90032328c0d1808b00ca0cb4351871f00f232ac15e82bb19660adc1148119198205d401a801f004e00b400a8e83197a0cc417e8073196e00646518481034600d432684bd093e0d3620c8cb8866301cc65b80191946005408c8cc1195e08a415e82b700f232ac15d8cb31d0632f4240802d004e036c07481a30116019419686a30e3e1a6c35c8101006a0cc432684bd093e4d5c65c4331802a4c3c1a7858705ee2a7a196c019194601e465582bd057632cc15b8caf04520464660817500e632dc01a801f004e00b400a8429087210cc06d8cbd19721974459858705fb0d3c95c91d8857b06f4657422ba14232f20dec0e9045606f2114c0e90232330403c8cab0032328c0398cb7006a005406c827f19660aec0de8439086632f465c841f0b72132208cc0791956006465181a300e632dc28c843b02320af465780e904520aec2e38cb2857b046406c8073196e01e46558019194600541368271195a32cc0ed82bb0e32321208cc141187e00646518079195608a465882bb196601cc65b843b0346022c03286a30e821a843ba81190a3200d400a835b069a19342d8857323ca306c14980c7083e0a368248cb8823301cc65b843b00f232ac28c80191946068c04582b702823d6203cc03300f2046407491cd195d046603c822b006604640de422b80e610b465b4079806601e413d80bd984a086203cc1410a1a32cc03c8cbf0a5a330429380bd045301cc65b843b037b0064651808b034604047df40bd80e632dc660843b0032328c0d1808b00ca040401a8033002a0adc1968caf01d2086413a869b0d42036465686b90eea0bec2c6841f197215e443c85b120e232f203cccb300e632dc216801900e605d42a7807904fa05042868ca30346022c65b80650202005435086a3017a1c743a08f51057a424465e8449079a0eac1b98cb920e244041988cad05ee161c9104079a67a08a42a185f7023d01ce28d8c1b09ce143411582b70032328c01a81bd19560aec6598cb100e602d40d5819d034632f46538ca5088a0d748ae8cad03b6083c7d7868305f901ce0de8cab006a0064651822b057632cc273850d00e6146c60d82b719621ac4657835b02822d04656915d194a022c7bf807903ae0f04654828d076d1ac628d8c1b00e6139c286803501d230e422383b707822a4a2e3c27104ee32bc65680e9168106f6273822b056e00cc29f8533200606f228dc22b056e006465180330b8e))) (q (q (ReplayFast.packedGroup 6 0x1a64068806d1946033c60d8677033a06a4018406f996e00b40678c1b005232e4824873f1f3a07a40378cab1b8e04b433b80bd856e2a3c651406f83d2088c65b802d019e306c0148cb920921ce43a2811904fa32fc00a806f239e09bc3b680bd20b6164c8ad8cc1012615e458a8ca50cee05e444841e9805232e465b81e9201632aa0f4c02d019e306c82487391f9e076c33b86af19623304338932304e240b2014ccb7085a033c60d81410232018c00c8015012e416c655802901a232b414986af196209c46608cb30ce231cc36e87cb056e0aec62940d1802a034434c40298232005404b905b195632dc2168141005a033c60d806303f2330413980db005201b4651812d195a161c82382450c9a0cd40f48cb2825b10b40678c1b0282018c658835b196619c415d8c730dba371a08cccb701b20a4c214802d019e306c08c8cab1876329c07381f919821124221812d197a32e47e8808f2342316465941f9819e306c0a08a9c825b033c60d84430519046682a827d197e20542968cc104fa32fc0678c1b045e32f41948cad059209d203dc3db10820dc403d85ab0d061cac2084031825a32ca016c02d244609f465f802d0d5e33041278cab0a3232dc2868031229e32e40678c1b195a04647c88cb4823315e421b804107b6210446a806189de15b2018c27d197e00b43578cc107d632d4018801500e21a64656850d271e10c40a080cf183632e442083710af210443a3868711f100c6222843f197a32e404781f8805b093c655850d04fa32fc0678c1b006243141488cc101b209c41368519196e435465a8041005a15bc2b6914f1eea429c0678c1b07b62dd2016c0cf18360f040a084310da60df401640318a1a09f465f8015051200c408c8cb700e20184656808d03f232f422282b101b507e61f58cb507de32ec1e080cf18362294439406184fa32fc1f58071019e006400a825b0d3201841d9883501a5046601883c1049e32ac0a082470a1a033c60d8519085a084c6608cbd02321dcc0fc8cad1c82096c65c8ca9007e01dc341873726ce11dc24e8cba83f332f40a080cf1836018c04681db18b232cc90e81ad0b7a1a842b98fea823310b41d283c10282091c13e8cbf019e306c27781f91952140412d8cb507fe32b41b7808d18b232cc8d08fd1196204641d4403184fa093c6558289048e143465f80cf183615bc2b684ef006232dc28c83cf042633040fc8ca904b6316490e8f2d0b7a110c85341f983ae00fc03d81f90dae1a2a018c27d197e14342b6856f002a453c0188445069a111c660434d997a16a48a1927118b232cc32782b98b562872018c07101b600c41dc424f8a1a093a13ec0cf183609f428682b9059a32aa15cc27d004a00542888513198232dc139904e84fb09f40678c1b00de32ac0388cb7028210b415c43319f16086a13ec27d185d0ae61ea866a84fb00940678c1b002a09cc06d84431972111c65b90490e821a341f28141019e0ae2096c35f194d033e067850d08fa0cc40968cae819f033c65f83e7069a32dc0678cbf04fa32ac2898c35025b0d3465b812d1982033c65f8025185a329c035801504e60cb414980db19720d440a0842d079a11241b98cbd07560684267873d0d9e072a13ec12d1982033c65f827d212611f462d85d707a111f60678cbf07cf03ec61a434d825a330425d8caf0663033c633431984da3132096cd01019f23f465180cf19820c6465b83f30a56475c8a7812d197232f41f38b028633050447e8ca3185a329c58182f9885a06741e5847b05f2004c3fe40cf819e30fa17cc3cb05f10b7e1f9853322c20ef2067cc2d194e332416f8cc1019e32c216fcc2d194e005425d832d196e30dc65c40cf819e439465a8c2d194e0fcc65b8319186e32f416f8cb8819f439465a88fd1946059c65d833108f611e465b80cf19790cc665d83d7185a329c2688b58865b110c1398c9885f3067423d81ae85b310b41e1906a80e732dc655807319520b6461c407380d2050421480c7003200542e78cc10886112465c8cbd011e0dcc5438073271a1a843a18fd70a263e743418fd1197e0ea466d8477056e32ec2c190df183501ce0d081ab194e328c616807318364d9c3a0868d00f90b6614084431972112465e8a87011e05042148c29183600fc63190450342329a124c2811982110c65c8449197a2a1c1b9808f03aa01a40a08429003200545ff8c01041607740f28ca9195a092466c86a11fae46ac2eb86eb1fa2458c1d483ab0af6336c23f847d09021e7465182f905b104fe41a813e85fb0b342228caf077e00dc8498c38859b47e4164ccb1057b0adc16682c9059e0b1465186f919650886074903282ab32fc2958cc08273328c0d48a90823b137c28441198902055465140bd84fa14b4427407986ea23c2039c47718c100b661d8ca6804f06848d14019806a01cc65b8019085210cc1a6401980320474653401980e632dc05e8cab185600b40138119198204e465e8f07195e30b460d91ed0a1a0064651806500f2050415e873b03524284659411d8232330415e814100f200646518101033a3f0a08cc139197a04740a0807900e632dc00c8ca3020200b400a8119195e0884653819d0f5e306c64c84411972023c7e14221823a046465780790032328c05e8cab028201cc65b8519065904660398cb7017a32ac28c814100f2) (ReplayFast.packedGroup 6 0x68c652800f000e32ac03a802d195e006400a82d305b601cc65b8071195200c401491630ae6173c8b28cc080e300a406280c1017e00640ee8071196a06f416c40738022328c0d58cbd034632940678c1b05fa43e429c40158052001405b86830dca004465181a3194a003c0038cab00ea00b465780dd018a033c60d8019002a466c6568cd703b23372002c00f000e32ac03a8011194600a406e80cf1836018c7db8005007e3efc65482b700e501d600c808d01163294018d19b1959001e0078011194600a406e80cf1836018c5ff8c01006232bc03d8351000e1a0c344868b01721b3c37e8ca7050e06740e385a10e86022c0ca4007805203740678c1b00ea02dc001800681730d74658407b806232bc0078011194600a406280cf1836005403d8007034606ac6528cbd016e1a0c7d780b9196e2a84660903b0cba0adc1a58f990a6902e60088ca3035632f400785d70b9e055429e40b780520044651819d194e06ac65e80dd019e306c47c807d196a30ac1f18cb7240e32ea003c031195e0044651802901ba031c0678c1b00c61d0c7eb8fb7202e1a0c36e800700fa083c1e083a70a1a0ef465b407b8022328c01480dd019e306c046808b017232b465291c51f4900c60078011194600a406e80cf183603f4653819d1f4a32c415b835b005a02340458b0e805b0044651802901fa329c0ce80dd018e033c60d80630e863edc341804100fa00b465a83cf1976441c65b400f805203740678c1b0022328c65981a9001e414c655400f801e033c60d8031007e32a4039c1dd016d01b60628218806300446518cb30352033c60d8063005203747db800f0022328c659803119560aec4094031a0d2003e6598031195601b40398cb50032023465681e5011e32e401480c126f632a400782b70022328c0d480dd019e306c0988fa3206101ce036800f00060adc0088ca3035200a406e80cf18360f6c8da807680db004465181a9005203740678c1b00c61d0c341806d275a32d2036c011194606a40678c1b00c600a406e87430d06031c06080bf003201b407f8cb1058a0b3c0388ca9007e31748228cb707ca1612038c1dd18d901b606782c9183500c60088ca3196606a401480dd019e414c60d402d87c601f2008c019002a050c6378031195e00b465b8019002a050c63882b70052037406380cf1836018c105806d0a32330407f83cf029a01f411086831f5e325c10684c7002219743118fd7196647fc0d2840080db033c60d802d196e006400a814318e200a406e89030cd500c600c8015028600c42508cb2806300a407e8ca7005a32dc00c8015028631c415b80dd018e03140678c1b00c6067c0188cab21ae32a4036850d0a32144c6608cbf194201c465a8c8f11f232e43438e4106fd01c6280856d0ee60fd41788f3a80db00a406e80cf183603f4653819f079e1502018c019002a309c0a1402d98ea32ec00c8015028631c415b802901ba031c0678c1b07c600b465780fd194e05cc15e82cb05a20b1c6558cb325e6067c2868540805b033c0148281190203fa014c031196e01cc0148445114a32f2014c073006232dc0388029005a328c0d481a3035632cc6528cbd01263d0461c402d80da00c465b8071005a32ac0678c1b003200540a182b7017a1a0c7d78f99041a084465680070a1a02549c7908b01b632e465a827900f6330205ec031196e033c60d802901d24eb403e8cb50782425a039c06d006232dc014802d1956033c60d80e900e632d402083db208a0944047851680e702f4656809500da00c465b8071005200b465580cf183603a4031801506ea01cc7eb808f197210fc06d827919820344286825102330f047a240d1806232dc0478cb9087e00b465590d5116a144465f4073806232dc03983b7006232dc0148447187102f60368031196e00a40168cab019e306c0748063011a2d047eb850d0d0e4eb465a837500e6233461c4073819e306c01483c1044101be0ce8ca680db10bc65e8029005a32ac07480cf183601b409c8cb3006232dc03884310856330465c80971e8101b600c801518e2050a018c3a5005200b465580cf183603a400a8aa100e60f3c2168cc10cd614340188cad012a09e406d806d194602f43eb806e817b06a40688cb2806300b465580cf183600a421680e9079e19ac2868aa119820e9403981db006232cc13f80bd01a2328c8688093012e329465c81a706e632f432e931f044215cc3748747046205e420a40d1835608aa05ec08d085a033c60d83cf005203a4037c06300dd00c60168cab03b6023421680cf18360f3c01480e900c600c4037c74315c500c60678c1b079e00a40168cab01d200c4572820c806306a405e402d805234dc0148281005a30d465f402d805200b42968c38805b00b465b80290502005461f821b0492213a016c533027d00a60678c1b195e09f465f8029005a32ac29982cc805b0504657802900e200b400a8cb100de1a640188429088a10fc6548cbd1972075c04788df1f3a04647bf406f99620504657802900e200b413e8cbf019e306c0318015195a02347de86dd1f3a034403780db085211143508cbd0233239c4378ca280df32b404b883700de32e2068ccad011a05040678c1b00c609cc1388cc10ce21b52037c5250a56164c6608579107500c618c8cae8053046465b802d002a00a465c806f195a)) (q (ReplayFast.packedGroup 6 0x72c36886c90e3a1d0c197808d116a16bc6c447739b66173c6c9476d80a21c7a3adc4ad0eb61334449475d9ae613446c9475b899e35ea3accd950b9e36d23abc5cf1b411d366c6874b8b9e36aa39fc6f903ba1cee028820509ba3f9238fc1dd1f6115e60ee9321236e01442bc81fe8deb1bd4098471b83ba3bfc102471980ca01a46c8470f885a10c42158ef68dfb0be474f46fb808606348bc46f980a207741cd82048def06a440f46f588f622e2379c2471fe51bae02882048af30774028806b257a4b1c1888205006a1384150857900d91ba67148e190a3237ba371c64527611b76321877c8db70064221912a8abf0d4c2af46d785f237720d2c1a5034606740d48dc0834b1b5c0cd81a51aed1b5e6b88d6c8da708e413346b989fa43f487046b7812a4822359c08b1f810c2e185916e8aeb0f3c8f6453f8aea14fc49b46b1950612e453a46a3896212bc5b046a19a5e18aa34ec33506211a5e320927e8d1706840d58d7e8ce3132c964448389063342036c06d010919ae3c8899085a73b443a58e5e85a30b4c168465d84724d72327c47708f2369231ec59f0f751866108854c8bcb19143238a5c8b8f18043ff45b1837606122cbc31d0e1e15622c9c5ff1e0116263e18aee8b0f03e434f45858aca39fa2c1c59f0b3a2e922bfc595131915ee2ce859f15ed15e698192dc8aef05dc97c8ff88aeb14fc492455f833e0a1e07682870df6072a29fc53f12760c9c49345218c1214822acc31d272515062ad87048a7f0c7c18e892e8a7b071498d42bd8bf20af229cc59d13c114d65408923038a2992299c50907d61412241c8a111790e0e2fa85fb0705065608b902082f30c9c3ca413989323d1495085f90b1604e20a6c60d0c0e2b0a09cc5350932126c2998139032a121c0bc8297074a053422d860b0bfe191425c84830eb21d743b3879f0fa6310c2bb9296832b121c0bc819516b211345bf4195832a11545b0419588aa4aac5a3417982f214fc5e04179874a182c22d817916da14f45f7417988b6182c25784830eba1ecc3e9862b02f2172c28d413982722de422a8bec8273121c1d281950272065424383a5095e150429c845516a51506308814c832b06545e1453f88aa2d720cacb5f08962e1a09cc139032a2e6c30885388a7b12e4241875d248514e622d875b1b7d14d624c853526022d8a29ac455089a2e2a299c499076e11141dd92a110611476093812900710b2e2d092d6854b154416540d1854a0342283c4390a0d0be607782f88a3718443bb447f81aa11fa28bc4211c650d2e24c834a819f0bc406744fd885a1bda196c0970659139e2728cf8899300ec73444c588ee4daa19bc2ed066d11f6314847c86830d0495744bd8882131225dc5970f151296301911a894316542bf449f8c06186223fc33b25d911f63038e78886f2d5c5b384b716c51056100902b0409100607a910287cf068c9d143b18762087213cc2790b0e447a039c0730796238a039c07307ae0f8c643407380e63ba21efc5f10bf206f213dc27b043d0f5624d8dce87a313bc2b543b98bfe1df21d9cffd21690dfe202908b08050d363a082d8869704a41ce847283df08540f743318c220c7c80d8cef0e050ca6311929f05420cfc920430182ee45f217ed17f0c590bbe2d087a285c7159c79e42db8ac60bba0f1c1e309fa43fa16bd26123621eaa169c5ad0b5e2fe2168cbfb0b562ff2166c5b321e10b2e26b860f27021472164c5910b1609e42e242c7a7a20e02162c23b03dd0af617282e704f60cc2158c61b0fcd08861108662851b183413ec5ff2001094632092b4849f01141c78697014d092630187a50c961e1438393c109ed08c624590b4845f0c7c32a422b8a5a3082110c36506c63c1c33042198f9a1c443b384a50601084e072803b105a4122108c381076d083e21c84cd08ee0ea49df8490841b188433141f9a106198a0f4c31d064e2c720f2c7a30bca13d20edc239279a496a0ebc5a30b322fda0e3c10f030505560879214829b05340aa849b175d05560a68155093612645be41bd87020eea0cac49b17e105360a68bef093205e622a8b7a829b05340ca8bd9037a11b42358b93090e12645aa84bf1712182c257845b02f218ac3d587a90f661d9c3ab877b203e120c9c281890786358a0bcc55f02f22e920dec40d140106560ca81bd09322dc20dec195090e12645b3911316c106565f081550b2a11ac2438195174a157c2439218832b05e4982912482f3153c2ac850309ba2ea20aac44b141505364a7844f12b505065458a9a827f164422188ae82732ee45f8412d861a4752074c59f26fd0346934915b066604548db82ea819f127430f863c8183179479040bd8c162ec205dcf65275102e604b8441232502de5da84b717a501ee0dd92f480eb0a848f0407391c60f6c64840719806301489f406f8be24062018c5a926b900b622d8f8480530b0423c8794803308e42c840158bf217c4171401181de434a007c5bd0b8a110c2c8400781ee09748c640058052030400283df019e001c07f8028800f003c00280bb0022328c01480dd019e306c2188cc1085e001c65e8cab1962338c16b400f800a02ec0088ca3005203740678c1b056e001c7d28caa800f10b465b80cf183610bc2188cbd198214fc17e40058022328c002806f000a02dc34187370dca004465181ab197a) (ReplayFast.packedGroup 6 0x56c0ae8d1087270adc00287b90b9e33b2168c2cf0026215468b81671a150b3e0ee801300a201b42c3808501ba03148d4850d026e10b438d85270c4a0adc04481af059e05740b382d11a8e040c7df81a3035206ac6e18e051c1e0d368b9812d23aa4a7483042d1885a06747df81031aad0b3e21682b71c1a06747df81031ac2056c75a41af85b2072c39c84ef0d22418c12390e082170144085815d1d4a37d46848e97033a02241e182d082170adc10284ef035e001466f8d0502161ee20d7c42d0112072c6f88d51033a208a09bc0510026021406291a903ba01b438d850d20fa161c42a8137035e0b3c6b98cc31b2605741028d270a02063c6c7909d21fa0b62167c0510026021406291a903ba01b438d8137035e143442a820509de14042e78cc51b5a072e213804507860dbc16c93b5072106be009907d02a2054c74685cf1d9504de37981371b5e059c6cc4137802641f42c388551ce2051c0a881531bfe359468c8ed91c2a063c882410b869a1ad2009c3fd03ba01440098fb1264101d60d58481075a141a009c3fd03ba01440098fb1236d004e1fe805103ba3ec41fe82df0396042c0d582cf0726055c37c83c103ba47348f8821b21260adc06a8075085e06bc2408013026e03c407786b51bea0ec46f841af835e03c42bc41af885e06ac22984c71bc5004e3fe8013035d131e2e784c688a7022c7e543498bfa0696220929082573bb42138d1c821f38442138cec8217042c1fe805103ba3ec48f8410b88a61b241fe82df059e056c1c98157039601440ee871f236e086c990909301aa1b5c76582b702b6042c03ac10f00ea0c441a4410b81e204ac0d286f5021610b4761410b80ca3efc7eb810b1f8a378c4158dc88deb02340458dd88daf1bf475246c987fa01440ee8fb12365114e1fe805103ba3ec4229457981de37ca099c8b90265114e0ee91f12642086c06c80d50b52114c311935288a70e4c16781cb07fa0b7c0ee821b01b203548e6815708a5131e6ed86d71b79114e26385cf1d3a3a8417c8df687fb0b3c0ad81cb02561be40ee873f23e24c8438c43b18e8213121c9c15d059f072c09586f903ba1d748f8821b2642031416790df02ce1c62167c1dd0eba47c4990909310fa07743ae91f100a2081427782b7264247340e583c10762114c167847b08760ff41b790b10e721cf43978f51072604dc0d485cf1a9d0ff63ae805103ba081422982cf03960ec43649093236e4d748e686f9078247c415b81dd264207c41fe85cf1d150ff621d83fd0346042c3a686f4859f114c364875d23e2014415b81cb02560b3c7d981dd212646dc102935d04360354062932103e21dcc1fed1b723e61d34188874a859f114c0ee875d236e4c848e681cb059e0b7c2bc85cf1d210b3e3ae91f103ba086c06c9321039604ac37c871907fa47cc16792f28af30b7c0d48fc500ca10c42e78e7b18e6039483a8d0688a70ec40ee875d212646dc8f88051043608149ae84ef01b20adc99091cd03961be41e0845305be15e474f8d671dbe3a1c77680f1020606a437b81310e1e1ab4397839306da107a2bcc47b0af220f476b8e991d0a06a4078808d085a1ff22bcc135026e06a46ae445383ba1be43ac43b18d9207743ae9093236e47c4028821b040a4d7406c80d501964c848e681cb02561be40f8806b08a615e438c816123e63f942fb88eb26de040408f81750eae3a947728e891dfa38940d4808d01da0ec421c84c71e15114e0ee875d23e2014410284ef056e47340e586f907820b7c2299093264246dc7528ee51ad63a2477e842d01e206a4081808d0761114e990875b0eee06a421d91b70b9e39f46aa8e97011a040c024836f076204c422986ad0e5e0e423bbc5cf1d251dce0e9816c8d9307743ae91f126424734364414d8c160532054c42b0846115c80680a88edb0a0c48242d186de0b4237ec6fd1bf11d760ee80511f621cfa3adc5cf1d35157e2af848108f23b622afcedb08f63b820e5c6f903ba072c2af873b03ba014403591f1043604f410280cb11d63f922afc1cb0df207742af91f126421d6c0ad87188eb7072c2af91f103ba4c8437c871902ce1d667f285f708e51d5e3a5874d8b5e0ae23a5c9c7136e262c3cd8a188e334ce47f2455f83961cfa168c06908763f4a0e5c1dd0eda086c06c81cb01aa47c41688623059e157c84991cd0106437c26387590eae132c6c946d18a3a11ca168c1dd0eda086c86181dd00a21db4990855f1a86072c10d80d5239a020c86f82d106a2074c3ad875d1c120d4c6be42d183ba424c9908667236e47c48e682d10d930bb41b142d18ee615ac9ae86c905a22cc45a284b71b691b262458b33164e2cbc9558b1e8abf07743b6821b019647c404190df0df20144197c06b028e157a0e5c1dd0eda086c06591f10106437c37c805100d60cbc0e5855f827a00ac01c41cb8eda01440ee832f040a13bc8499321236e473416f86f907821b440ff82470e321d2c2af86c901da1ccc36781cb0b9e067c6d547198e3236446c68d271b0a363c75380ef033e0124046836f0e864ee23a5c3530e951b463b681dd2126473436881611ae6173c6c046d18eae362a1c9c04907251b266948da51b4601241b78392865f07743b691f1056e424c99091b7239a0b7c0ab814702b636646ba832f1b2e0d4c6c5432f885a01a43a680ef033e))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe7e012854f073e20ee3c5850290470e6c24c8822906f03140574835827a1e2a416c4650bf920ae4e6848b13a1015e02b82669047153c99d80250a0617dc27186d085cb17e42f882e485cf12bc5f542e585ce0b9416f932083a7031c06b81d290434d249658f7a903f4a645b640bb85420ccc934915b247e02ea40cc1770a8d1ffe3a587908f3f156c3cf47fd8afa11248fd47e7889209cc06d47d785420ccc92092688fa71684141840a8f87167c29345d1896e17fc2e8479f940624642e9862900da1f4c8ad879f05da1f0a3cfc5a10f3e08e44b847d3938a07144f683b313f11f0e24c89ed091630548d245d1a27a17443be47b98c823e323d2d1a513d9174e5018919136a27b42e989f88f3f16545074219864e4d14258817704311d9621b84b109722d6239dc4b11e9d0c5e25883168b1316749bf41e98b122a5c2c481e915b916d62da88c1087e43c22c4c589063a1f0c556471f8e7643c2121d1af04851c6e91f82ea8e1f18046dd462f80ae03d41b343b389160eca16bc5ff05ad174e0bb878c893f1d9425442b1893e0ac42e989d884430ce411045d3893e174c2ce86c90c021e9433f862f05da1c3a110c62305da0882317c55b0c5d1c3e19c91fb06c616a438f45979a96198224fc71b0e1e401c2b6854f065e165c36487b913a618044cb864b0f461c1c4bf8dcb24da04844b486f313ae13643ff838908e6127c4e6470f8ba601b44ec859d0d9209f430589cc8c5f16743648aa504f9174e3dc8b7300da1b24387827c8b2f26f42e9832f121e26ac3178b69155207142cb817716c918be2ce86010d921eec7f189970ab205dc4e745d393b2174c317855b0b3a1804364923b04fa17843058ae916b22d5c26583008c5f250449f848b0c5d174e5b98b690f3e174a317c6010d9248ec4a245d38d922dcc4a18b6916b61f4c0e2860b234a174c317471b8936121c03687d313b2167438d47d38d922dcc58c894316d218c40e287b5245e48623e5c0c51e6d1ee62cf859d169903fe07f87768f5f1ebc21184211a151ebe75984271a1d1e8633192bb0cc1127e22c849e8f3f122c5ad479da7a2084230cc5f70bf618623cdc33525624bac3304795a41e060c1548f688d6f208435b412b904204aa368c8210da11476410851c8443208411040b9904202e23c8c82126311e2e41088ea840f2084103478590424d3a3bbc82126951dce4108f068ebb20847d5475b90424ae23acc821257d0e7e410839e8d33208434c47579042442a3a6c8211e81036e41080da8073208401c474b90423c4a39fc1c522ad0ece25783b28e773d142a6471f850248f238dc6c9243109de1228b3d04ee198238cc4e526811c3e3058b5a8dfb17cc94881a521911be62b785048def17f437ac82120ed1bce2d993588daf074c91846c98c8a273a018c22300611ae62d988308d6b120435c46b181fa488a31ac595243115e66f384cf1c8511462288fa68abf191413e455d8b82197a296c5550a5914de7738e670a263b7a296c6090b2a16ac17e45278c8a1e8a283c55f1b5113d624583b2816b02d403b44d783420722263c59924310ff62d9924487ab157c6d343b189ae154427a43af8c0233f20c3c18724fa457a187c5fd061e4e7a1d6c6090c1a26821c1c27707050e4e71886351c710d362b4930a865f187c1ea42df89c6077428242d188461e82167c04f0109027e94a8986813b027404f41af8b96175c752413782ee3aa2095c093244d027604e818f0312331a087d2c30d6229f2085c96d091a25a203acd15031e380a036c06d0ab6478a036c55d13b101ae2688e26802701440ee8013010a031406391a900d60b7c84b873a80d701ac02881dd002601b404280bf018a46a431280750a6e14b41028e4b26764c3203ac1dd00a2004c0368085018a46a428680dd018e030c83e858710aa1c6c7d0810b05a204ac03a810f026e173c6c74137835e173c661410f998a06bc6d64075885a0f2c15b82f908f601d41d78fd10ea60b3c22b8137021d0b3e24384c119d606bc70f41378b9e115c6f8842719bd04ae009885520fa04ac68e85cf1a0d04ae0288013010a03148d481dd00da1c6c08582d120fa3e842c3812b1af236c409b84d10b9e0b3a168c48700a2004c0ee806d010a3e8405f832e859f364474a8147084e340c6a941378256004c83e8137033e173c6c88e711d2104de0288013010a03148d4806b017e0774036871b0a4e18942c38e4d1af104ae009907d0b0e04ac70d85cf1be504ae028801310aa07740368085018a46a438d8fa1056e037409581371ace056c761413780262154028808501ba077403682b720fa03148d4871b1f4204ac0ce8065011210c43a1868f026e173c6a9413780a2004c0ee806d010a03148d4871b1f42056c7f9824721c23ac2085c10b026e056c0ae8ebc826f042c0098855026e34640b38d0c826f042c09b80510026021406291a903ba01b438d85270c4a0adc06e858701120b3c6a48e1b020610c47df81a3035206ac6e28e07069a385a167c10b026e0194028801310aa07740368085018a46a438d8fa1056e03740ce812b1ace357c2188427008a1bcc498412b833a022408190f51f7e10c4095410b80a2004c0ee806d010a03148d4871b1f4204dc0288013010a03148d481dd00da143406e907d0b0e215408582cf05a20b6439e8f510726) (ReplayFast.packedGroup 6 0x2b9e2d98ae584ea4cd229cc59f0a712b8e31085b3059a1ae43308441067a1302478c60b11e11e662ff879895c315944544adf88820b3226cc4d909b6283256ec39b0add28a63228647145103fe07f836695b7153c863868095ab16842cf896a95a311fc8c443498c42139435c834905992b262d092e6958712e438b4ac1914a0ddc853400599a634d400242099e4a0824330465fa706197a556c185037206ec3314945928a2bca20bc417155316dc2c548a1953a16442c68023114100fe01f8f88952710649cd8a92918b123424788c48abb13042ae4aa38bbe2a5a545c55515a9221654587d911092a8630093ae881310242ec4a99a29e42142c5431f863e0c9c1918ade863f2a2418f8a98953f3b541eb83cb1da52a3e1c080d325e5144606c92508a1f14442878e62870f17cc2f8838695172c2c59f831d15a51f0606280c70b8905063e08141064e2a2c57047178c821c5a05bc0b7151d1b5e06380d70dad2a769e2826294733c4451c4a9b8b3e16745d14a978c024952549c5b70cc9239e2d588e6946f16842cf859d146d02de05b8bdf095e2f32547c0b717d5229e220865e8fdb025c04887af114d0d3e061834e87c32a3c1f087ec952322bc1644a8f8fda0f5c1f18c8c951b115422689de8fdb1fb41ec83db193928e65a9844f16dd06ce0d9834e93ab275451c4a879e8a463c8a14a8384ea08ac9ae4a2f945e317a53cc27f06c50f2685c83c894eb29d428885131d8529d672b850f1cc1297675c84271a29295678492c91a4239cc71181a1085e022403386de94733af41e78c7a945f0f3c72b48ab83163112007c00f0b1922a67a2852b2285221e64583c31925212607e933e8deb16342c780970de91fb677883e51911089e45588a7110e21243f682271151052681081488dbf038436f424d9c5633dc1268e4885773aac6ce82bb1cb9238e1af88e2943f238c1b246b59b363b1c6888ebd0d6a3ad24f5c7931039276612d92b68ecb09fc7f744378eca10dc3518b7093af00f401d8004937b4c4c4de496992d239aa4eac3e3079631e24e9c5fb08e506be0d78f0d0b9e3a8a4e7c3e318f926f663f83cf1d8126ae854918f24e10f261e48eb492d3375c63b495784e617021e4cc7b07923af24a2caf1095e2bd249dc6090c162cb2496c60b0916449225ac59f1571011e25a8047154624b45688ac1038a0ecc56445d59fee2a3225ac681008e175425a8ab309162aba25ac6430b3212d22eac681008e190c90c8599133112d62ff87a30f5a18b430592b3089e2aba0f2c62d0f561eb43c081e4825f025404891bc808f011c4b4893b0c1a1a042cf894d1732175480440478d0224ec4c693c303e2183431687ab0e02372c0908047089604bc228cb9908aa2d42097c681127626349e181f10c1a18b43d587011b960484023844b0f5a17fc293828d025e2f52225c499128904be22586c8808f24ec4b48ba10c1a1a0431687b30ef6011c4a68b99170a07142459385171d011e30686810c5a1eb42ff8527131a255c30686810c5a1eac380829d051a1eb42ff85271b964f0c02387a90e120a6416187b30ef61e045db916717b62374245812f269207940f984b5071611424b4c93b0c1a2c942cf8681166e09f24b2c85518bd256e0f893c28cdf1004135440d881a19ba4a7c48d146119be88e866f222125161cd8bd708e5250e42a90e504d50b0622d8616825f0c8409782c08ab30c742ac8189275524c63218930927f16543be493b8d02190c2ca828c926f17fc3d146358c8618d2498c59b0ef924be30193ce8df7039437d40c18bba0302487c0ef121d0ec62ce83b0870715a403742d586120e0a0cac2d5032900a63088028924f180c9dd413f827e16320f2c60103c924960318fb68dc3019c370434181aa0d02491c59d2241030632480c08427108c10940ed81da320a008c1a10021185e3018616921f10b48594905a57a4de23fac6470fe9240e8ab8a1e920317cc30c48ff8d0209f247ecb11243123e619a85968a8b18842a2430188b612e418048e382e2238c81048f18c1a266a2a2c5bb0a891a06340898d0b2a190c4c391a513051a062aa806d0f3e153c47c88f110461a0247cc8f123be01b2478c55b1742283c50186430f49083619a820c8d030e6c4788681134123c6322864317b91a062ff864b05321c1c34082ae91d7182c3068abe91cf16b45fa48e382e604340b848df9c0233846fd8dfd0d6a35d2466c60d0c122b52464d26717c923062fd8e50913b227446440e39a5a2d0c0718db89173183452a40b7816e12c491c43b5876a1302415c6410c862b6a2a3c1750a8d01b6036887880af015c131406d8ac201b42a784dd0a0a07c4960882b117122f607a8266905720ac618479583761e5245cc79f132d224e2ca85a1145d01b6314806c905b13fc416487391260e6c43988789167182c3048a78914b4d7485388a18b6e106210dd1b70435213e1cc884e8d0307c4285451b8d02146a449c54f0a1521062d0859f1471208e2ca859f174d1e7e420887910461e7a1cfc037073d220e2aa898a873f00d4011839e84df0314881421b843609bc131487d86ca03f414848798ac22752420c79f23be1e7c26e80250a9e210498185032676213a439c4dd0a9e1412427c4dd07421ffa420c79f0a9e39fc26e850300be18940ff8f8f05be4a8a41ec0c706fd)) (q (ReplayFast.packedGroup 6 0x1eac3b3937f0a86167c4a48af7171a4d545c0433984724f1c00f802305d617e492c9144848708542c4824285d7006436d84188487181c320827d002a150c5d0924f0f92090c91442c5a45a09f2137c0c5069e0d9a121c31b0b524a1210ac21504de090c162879f232a25da162c243132103060608aa304f909be00a8a130487005410a879f0485085600a821504de0a8e2ad8a1284df156c32085ff146e192c38387a504dd085600a85ff146e489410a426f813e2a049358acc848728dc9bf421592ee284c8ca899081974f444344015802a090c10a80cb09ba14241a5922b07321e42120c9690fd9085612184dd0a120d2c12184dd0b0a09bc1518215048207bc43f8a3b10e6213c13e860b1051085612184dd0a120d2c1e3833f04860a84312884f042a0bac91f929e854716148f793c9023a16cc42788a90e6909be43982a314760b1413783a6858b21cc1518a3b17c24862151c34b0486137443993c9023a213c1518215058a2c2419c894f074f09f49bf83438c1627d219cc24309ba0d2c08e93c9109e0a8c10a82c5161221cc56a9218866f167c51e42e19eae1ada054c0e5015109be320864325fd090e596826f0652090c43982e086531914321925322cd0b8613e860b0c1227ba137c8730c62090c59685ff05c21eb436e8527089e2f52121cb2d04de090a15ecb8309162e5a121cb2d10e618c41a582430c4600542cf859505790b9631182a1067e1c6c594832885c34b8c90c42bd8f6a1ca43d9877b17322c94410894c848721cc596824308fa09bc5f0827c84df005451d880307360af2121cb2d10e618c43d5824304de0e9c1cd801514760af628480cb0bee138c27086d084df2cb423e859f17c24a2a121cb2d10e618c43d58243074e16542284243965a21cc31887ab0bfe090c9e7844d16f5090e2cf921a8437493440f42098c8a29220f6c5950b3e2e120d2c58b034a199a00ac0150b0a00541a582ed09320e6c22585090252049c2fc85f109c607b4547814707fd07b62fb82bc81a315f43fe8343098102ee8ad9269236e0b8204ac50907ea141200ac34b002a1ff48fd8b1f012a255c26e86f90ffa15f481e84c0812b0d2c00a83390ffa15f41768f3f06d1005604a8b1f069618a405d828b2496440c30c80d1102a15bc199850505da005205dc0bb163e089c104887326fd025658f834b0c5207b4131826b043639fc04a84dd0ae248ac1cc9103048648842a64227a54e12345b841ed86962c7c05d862903da0bb4172822704de492a172c6290696121c2b7850b07420b92113c8c5044d0b96925856f1f2214141728b2710690826525848f112507b619b82ed054249a45988f172251034614482690c3215bc0f640bb84122c7c1a580d109ba02ec37cc28b0a12440c30cc269012a1374284862524560e64121934708ce46ba05dc0d109ba082458f834b0c5202ec99981ef23761be2068c209163e0d2c314861905160a24925856f22060e84282930304d217c4122809501a21e2a30cc209163e0d2c30c8b1085c348fc17046198672188c8fd82731a9509be26e884f048207ba104c34b04de137458f820904c609ac2848f49220601641cc8243244215347ab857c8a9b18940638ff1076e1532121c2350ffd08261a5826f09ba090c3128b1f017608240f78a3b10e618a430c86f9909e492a30cc67d2431090e1a5826f10e62c7c05d86f883df0a8c0f742418c4a3d941208f250486036430c426f963e0d2c31488fd0437098c10d826e91fb23f41a58b1106720d8a588c629163e28ec47e834b10e62cc458848fd85da0d2a37cca3b11f9086e37c821a96232c4423e912496630ccc94786f98be21be2137c56f24964c0c13742e585ca141210dd15b046a0ccc150821b0e3512362468bc4963f04741cc93c906960e8426f8b2d0f23119c3c843fd89be2b841fe49e3940e113c4f14a738b2a29ca14fc29f060929ce2cf8afa94434b1413e44b58b2a12d2497c5950b3e2532364c5a10b3e28821a5c34b090e1b241cd8b3d023a21cc1d6862d0f5629cc59b892f0e020e6c28485f7250518d631a898c925f266449789a286971b241cd8b310a1217dc27084e306962c7c3684b37889e2602598c8730d920e6c08e8b31166d2cf62b292cc966f17fc31887ab12c624c44d14b318d920e6c08e887316611b4624c86d09663183451d827d163319144fec64313f929ce4c389df125e281a364c873151a1b244e5859f14e528d62cf85a1146929ce90c828d154d24865398177124125fe4c0844d12fd200e2ca859f16a2123c5cc46dd8dba1eaa1d3c5ff0efa200c3218bac86a72dc42268b9c83a3073c0e88b18827f08e409f428786a60a1a0f4c14103d20e9c44e4b2f82e605bc0d8814282db1b9c07c816c945b1774900494f8b42167c4a78a2c965b47bc08e862915b91c6e38d831284df4d1c1378244965346dc96c4a258b2a2892513c5a10b3e289a593c0bf010a1e4c11340cb812a024405f80cb1fb12c7e04a8a9c8687188c06a83430b2d2c762d9935c96334f242dc4b15884e108467a4b0f80f6487a585c91b13ca028c4ba471f89ca1c7a583c54f09ce1b2a581c96b089e25ba2dcc5b90b6e036a56fc6210b661ae43308adf2119150e2cf8b94876b188441886610a8607041da4aef89ca18842d98ae7059a130c2a64277a35e09da574c33b2699) (ReplayFast.packedGroup 6 0x992290c74b08e5147e1388f748a33307c1e7817e89f334cc15a42c38c020b0a278c28312e107be11a81ee89d71efc337443b910e0f3c1ed8eea881b138c0fd8508881717dc915874a87bf306438b43c7917a015a1dac641125a172478d42c59e8e0b12007c4df001d0e363058a768717101c94b434f8c1618245df434987be3e4428143218c06262218ec5af17ed02ee05d86250fad07ce2d281f2859b18042ce82cc860b0a8489142d79fba0ec2166c6410b5e146a0fbc62303ed0b168d78a9c8587171c27c93af131a07d452742bd88e6467c1ff41f38c8207ca156c189203d07ce0fa860103e50a762d29272851b16b44c6416d82da05ba104d257131907de19f91fe83e71e8c4048a9683cb1114223866483af00dc91a41818402075a09bccfb0a32346a091cedd0a323992088d09f04ea139a060c111055500a62778028817b19043228a008053156c014801b03e24ef2014c981003607c42d1854122b2168c00d81f10181006e00a8029003625245ca81d7164207145c083b3171900a600a801b0b3e00a43cf80bd0c16060413e40bd802a006c4f640298036005405e8123026e00a40c0c645089e2f42014c015003623ac0eb80470b3e497413e91a516d2153c5668bd10532116c01490eb17ce13542aa8be30b660ed209bc0150036113c5404123802a075c00d80bd008e167c2ff8bbd12a22afc0e28bb30c8a0dec205831d05022bfc8e887d3148102f60eb80150036167c5958b39234a191459a40298bfe190490d83230f763c643848028803702f400d8123026e4b8c0fb413780361e7c05e81e5232a048c0c08339026d0796091818103ae02f400d879f14c6247c53681c503ca08244c6864303e5082619c890283cb17fc3918725145a1df2091c0151742060400a8122830302f400d859d0302079432381f78f3e09f430589da83cb2bec57a8643234a2bc20c0c79f26fe07dc10481810c8e0b5c0f2921909d20e24243812108e60af437e82cc84132bf45ce8647234a2e220fbca5914da191c0f9d1a514d50606161864515e504de518860b0a99048e19c8a36817b04dc00d8123067e0a842d18181017a0c4c0ba81f3234a1e344fe41f383e619143218bb683e7168c3cf85ff04fa1eec2f08f7313e23c7c4f440bd8b461e7c19f82a10bfe459c13e83130bc2182c05e854713e106062d1801b0f3e06048ca81370672113c51f8a470c16157a0c0c5a300361e7c0c08645053a09f20c0c44f14f9048e00d81370f3e060400d879f0b464dfc17b85ff232a1c1427481e503ee0e2c0f9833917c209f43dd860b0f0e25544688bcf1776048c20641f3a32a4dfc10482ac8303168c9bf82c50c8a29fa09bc1370b46006c3cf85ff10fe09f42f0860b13e226bc489881913d104de14685a303e6060400d879f03ca13a41c48121060a191c16b827d2432182c24384730bee2b7c4508953176a088c09b43058f3e0b0c32289b0858713a409081e5071209f490c89270c16121c23985fb06922c02146c01b0b461e7c9bf83c683e7006c3cf81f30b4617fc146864704fa192c2f1860b0e2622cc84f822312420c12146c5e50f3e09f43058a5a83e7168c0f9864726fe0b120c0c01b0f3e060414685a315be13aa146c79f0b4646541468647055b46549bf8a4504f90a369bf8a2a830306042d185ff051a191c3258729120e258439f8986853b182c4c1428d889e297a0f9d37f14c106060eb801b1352191c3cf85a326fe09f4305893b15be2cca00dc55b0036266430681d7008e17fc31687ab030226048ca896b067246c44d641818036266430681d7137e18b43d587111222011c00a8a3713023c3c19c85591359006e2ad829d0b460c8438281f303ee4dfc0f284e9071a0e2c27882ad069e006c306828d0c5a191432387a90e120b0c0c089f6803707dc0eb8047134e2bbc00d89a0869f2424146864512290c860eb829d008e26540eb85a3232a0a344b38647067226a214ec5a3069d0606306862d0f6a1ca43d587010d820a7488c8f7b0ce60c8435e8181084e445a00dc1f3232a075c023860924c2249c3d587b10f6a191432386c10f121ca42b8892b038a048c88c8f7b0dc2148428f8069087619d400d871d0e8221dc27a83a88ae3191c3228a2306722c120f2c5ff03ca177c2ee8dba8a9b46542af8a328a8719043d1450b8f3e2a2a20bc59d082d13ae8ca8a29124e09f43058a4289d3164c2ee85e71f05105e2cf8a6e83df13a40f7438389d6105a1a6c3830699123630885d088fb180437144538346114a228c42d0ae90d2e256867083af00540eb834b0c521e7c34093a715ce2c1a1a5c1d7002a0d2c22885390a16123423e450b8f8e088223ed1fb0b521e641408f49044111461a581d7002a14e4228847d091b191432389b088a314e419a83a708a2268c321847d91e209f2228c53916320a32225c19909810e9e11c8ccf24050d2e00a834b074e465458143a7946e030459b809e869f25e4306855f13090d2e00a82439406085622789e083af075c2ad801503ae0a8c00a8629042a075c34082430f3e280c4da8919133e08644fc4243a78e008c9d384e505d5075e1a58243002a279c5f08a0b03ae0e9a1a5c34b048616741a783c79376191c50583a7925a27d21a7c33904290d2e1218215002a2f9c2c18339161a191c4968bca8487005412185891ff6))) (q (q (ReplayFast.packedGroup 6 0x3d7c72e40f79e8a3962054c499015103d685e8cf6815311bc72a80a91cae05747a28c5f1cb203ce1ed8041017f4eb421083711a8902a62378e5500020f0c1b7815d217a317c67b8041275a109c6a240a787a64174264407d8b96398203cc2470151009e0a78d82802310c42178e610ee63972001c427049d00060008cf701e6317c03180f71c9e3d5c72e80271bda0684267842f00060f3406e80c300f23924008824700fa0a1c3418e5306161acc6e9407980c606842178c730d0e01f2008c00119ee03cc62f806301ee393c7ab8e5d004e37b40d084cf085e000c2fc85f50bf6037406281eb047a0c3c1848dd31ca6022c33640019eae39740138ded099e10bc1e680dd011202fc22b87510e9e1a4403c80a70002004203cc0791a9a009c6f680c30df102fe21380bf1ca901e67ab8e5d004e37b4267842f079a0374021818f00f2395405f92fb014d02fe06384230405009e7ab8e5d0006031c06180c50eae03f467b8e4f02aa353405f86bb01ea091c12580271c92374c0d381eb047a0634082817c81eb02fc34980c3018a031c3ab8cf701f2317c87082d101e9080e4578e58817f030c06280c70eae33dc07c80bf18bd05567ab8e5d02aa374c0d380c3018a031c3ab8cf7011203e462f803b1eae397421783cd101901e621392fb213900fe0cf819d1ca606546c14027800617e42fa85fb018a091c125830f1c9100369cd8e588013175c72740039eae031c72e8003099e132c6f68e5b01fa393c0048e57001a0fbc2c183bd12023d32006c5d71cbd002672e844f0012396406180c5018e133c6f6875719ee03f4727800d048e094c1258e2b1c9209e4013400d8186031406384cf1bda1d5c67b80f918be0f3440e4009899e37b407e8e4f01860314063875719ee03e462f842f079a0dcc211800905a21a4c3478fd10e564d9c257840e8013108c1e680c5048e094c1258e2b1c92447c2b9841100f21d1a001ce5d0006395c0048cf7001a37b407c803f0e0a396201fc0f918be00ec21783cd11b2031c213803e801b00340448069085e0f3406e80c7034200447eb869b0e9e02fc7e7845718be108c21380fb1cb2395472780530bae397c1fc83a281eb00fc72c40bf879a01e2006ce610b9e393c07d80fd00d2003203cc687099100fe4578e54801b37b404483cd00221a0c37140098006395c72e80f71c9e002400680278b9e3982006ce5901e6317c72e83cd004e003472a4027885e010421088d8801b39641b980f51bda068407b8e4f01e6317c034842f079a037406380c5001a392463986771fa214342eb83a90f82170472f8477214e396c1fa82b0801b016472c80f51bda03cc062800d004e097c88f82030a024c42013cc5f007e38aa006c06901ba009c341400981ea37b40d080f71c9e01a421780dd00121a0c343873718e600342e78e4906da08a4730400981ea37b40d080f71c9e01a421780dd0bae173c72f8e6100f2392463980091fa2003203cc2291c8214a4434400981ea37b40798c5f079a00241be400d879a03dc72785cf1cc210bc42980f318be031c06183a90f4e12042868d830f824a4420c85fd006a188c0a140039cba003467b80f301ee03d462f8e4f0006173c2eb80bf1cc2397c72c80790ae23952001cc5f1bda0f3406e80630ea61d3c3438011000601da05fc5cf0bae39842988e5e801b397421783cd01ba02240068d8300ca06ac3a183d8801b397421783cd018e031405f800d1bda03e47a58c5f1c9e00ec46c84271caa173c2eb8e6100f2397a382cc5f007610bc1e6842311b100360448e5d085e0f3406287050e5600440318001001a317c07d8e4f0e12396421180a90822091c129824b0ae638ac88f8e488e13018c62f80831e891c161e680dd07b31a0c3a78457084e108c72a8e591e8a0fb49ca8c5e879b031c1e083cd1cb60f5c1e58e55212e395a1e6c0c7079a1c1472f83d90e111c161e683c10b060f340638e610e0a1c268838e548e0b0f6c62f80fb0dbb173c72743cd878203745178e5701f603cc07c8069085a0f0c1e68e4f19ee37b472a8e5f01121b7434886fd8d36067420fc1531b050e8e1bb8229083e0e8c72485730a02458c71546dd80a61c142118e5906ee1bf436e4705a1de05746a646fd874642b42808e2a8df3062c0e38dd28dc7132462f46e18986396236ec46f1a990b7e16f92d08d7b18048a9467583e221ca339d33100ad12f681f84bd0b1d12ee11c800e881345543e8867f097616742048eae8c27184c193873a8a0f190479542e385e60b8a1eac50707a90cde8c28ec501523452199c5f70bf2047a177c18b1a290bb631687ad0bfe09f4177833681770ccc17680ba8ce340f4919466fa6ba450c261920c827f192c93b827c823b137c09f811c890b121411746678b3e1c5a182c31b0609193e34093c2879f0f3c2f044f189e2271230cc0f91e5d17960fe81fb007117864eb8076866312dc198407d81ce01f21e8c069011e10cc7eb42d98d261cc47e8836f05b20e4428683d08ba309a4135826d23c91726340860704f9171e19a83a685af0b5c3074593a28a17e400c45898f3a0eda2c2c60321d10d1606280c30689160e295918e8aeb07c400a45718856108458d455f8d561cdc24084390fc646fa283c64f0a0d15664c991268a9b25b414189c08a8f16cc38f454181b24132132c27523f2) (ReplayFast.packedGroup 6 0xdcc21980ef084200341fd8c5f275a361c34186870e5610442d58e610892112c1e8400d9caa0f0472b8e5f001a374c0dd8027804a00042eb85cb1c9e1f9c730400d804a002472c842101de029c6a6804906e610cc034808f000204140c4800d19ee175c2e580271c9e398471582730e9a35042798e530e5a23547d486690ae639240ea825d047d009e00085d70b96393c7308273200900460e180091cb2023c0538d4d240e395402480ef085600441f88c5f01ea374c0cd8924802311141db80230002029c7aa84c1015e05a40dd8cf71096093a004c01119ee002404c4011801237b40538d4d000203bc01380d70882397400881a1099e07240c480af1ba6007c0c1402780024d82008c0651caa010c3668687275a317c00881e71cad00460328e550d9a1a1c9d68c5f1fa239740be84fc8013019472a800101d2317c03180eb275a1a0c0138e57087e002405c812b1cba374c21786b28013025c02180e9004e395c21f8f4507de053c6c180651caa317c9d6868701aa317c0758063000201ec72981a90012004434c8c731c9100260048e5e80f7397c13f807c804f010c013842d008604040328e5501d2317c9d686830d561a1c0758063237e397403d8dd30116068c7eb4101814e3534081802681d3058c02140658086029c6a6804d19ee080c72b800d01ca063c6f6816318be28bc2f08683029e360c2af80e8809b0004881404380ca33dc021804d0201010e08c8e5d080e010a08cc44126be019467b8101800202ba07bc7310ea6243a021cc5f01d6010a032c065013301e46f64065880e026403280e98656397204cc4c30131037e0008c1c8133396c72b83cb013102969b68f530989026672b8e5b014e3534072814b1b060cac72e84cb08f6040c21681ab0abe04cc0c8874f0ebe115c249855501d101e60538d4d031e0032032cc5f01be010e72d8e59014e353462f803d07c601dc34186890e6e1d8402188af1caa13140d340438996396421f8e5708ee124200bd05d00ed0036114801700be01e462f800d1c9e3e6c123824a801b01e41148119048e00341e08a2f06ea415c1db400d80f204641238c5f0452005c02f80a71a9a0194005810101ca010c07b84c908461a1c72c83770eba4e0c0ef8e5d1c9210bc0068ded21b2394c0d68c7280f308a400b805f014e353403281031b0604146e981b70086000483f8e5f010a052c1e083f71bda396c26885cb0bae3984727832d04e6396403c8290802f02640008e2b002e091c1268253231a393a00bc0e5014e353402180a50d263f440c38e5f045204940298065020a374c04981031b06005c000808502960f041fb83ed1bda396c72b84d121ce10b41d5819f034229d4729874d1cb9061e092822900023cba092c1eb050e046662f80a71a9a01940818d83020a374c11487c5078228bc1ba83bb076e457c31281870a8101960538d4d0086019472d82790232049462f86a50991092e12590271c910a1e1238099000207ac8c6824c824b08a40008c1d0452019472d82790232029c6a680431cae049435487632736397423b84cb092104661e581191cad09e607280a71a9a010c72c84231ce9019607280a71a9a010c0328c5f04f239647ef917a84f3019462f822901ca029c6a680430132080c72b86a5079d019607280a71a9a058c6f681531b06093c72b842d04f2396403280431b9901962678e5d00f6374c2278065014e353402186d884f3108c673424f8452058c6f681531b0606740538d4d240e397410184cf1cb208f62118d028453029c6a680431caa433484e8c5f0d261a9c11e83d71cb608a4092423d9caa029c0018d4c8453029c6a68103083d000e84e86930d4e03948bb80170005080e1f48f4483ef0dd423281390bf907ae62f8e2b25fa393a006c0a71a9a063c267800c834f130c72b41918206120486d91be82fb11dc240841f1cb505c69d690370ae10516020837c801b037c264800d0d12397436784d681ef132406f90ca801b03bc26486850d2245ec00640f5888a06ec26040a9a066317a053c1210152396c05380f51cae05146c1817d034e317c07580f706ea07dc0b88a691282070c0f584910ebe1d84355868907ce13249d28f6d032107ae23c81ea83ef03d472b80f706ea02a472d80a7099607ae8518e5c81ef069c62f80a91cb6029c07a8e571caa05549d6868d0eaa15c407b41a7814e0004167417d80020f5c1f18e5518be017404241458152396c0a283d708e239520a2c0a91cb6029c07a8e571eaa39742658f451cb239745b1923f221903d60548e5b0796029c09089cd08ee11ec23a8e5d1b0605140df90af1bda13445348941097e2d8c0fb857715d5029e0548e5b02fa029c72a81a71cae0ffc07a847b028e360a0d3c3f318be4eb4346875502aa15c437040f58152029c72a817d0782396c07a8e5707e6317c9d686890ec2055424840f5814e39541e080a91cb60e9427e83ff0e7a1d8424884d102ae37b2053c17d078202a472d8001072a0fe41f58c5f1cae03d4264868d0eaa029c23b847b1cba360c0a28ded121e108c9c18e58814f13243448761014e124472c84cb270639720bec0a91cb605f472b840302ae051c6f682f91b0505f6054863f024e04a472f802502fa0e6c41d417d8152396c238840502ae37b4268907509861ebc5cd80291729055626884cb1bda)) (q (ReplayFast.packedGroup 6 0x471a077cacf17d60c8c59d40318c5a1eac3d886ef0cfe095401882ca807b16cc31091fd007903b61cb87de81d70a0c4e440e980160ae206fc95b0029036e4ad8b2c817f0ec43c087970efe3c642ce85af2332183c876937d0bb102d68fc827b06c502be09b8d22815b191490c40a987362b6a053c39b0aca431a04cc56305d1025e0f8801a812709d47ca8262812300bc00e8f4903fd01f6997850480f737841778e0280f3182c350406b8b4e1e8a032ca7505a5018e4bc896303ea267a026c66b142501262df809f038a1dc2021c5ad081100fe2278aba807b16cc57486b90c42137458e87191cda3c8c9cf91890a662402013c3eb1f2100961248208802f3b1468a8de11b3e10ac0728452801b0d2c03592c8801716bc2d68a14801324bc48f87f51265001e06481bb066600e2000c0251caa002472c8001084600fa000c00d18be001c1e080a71a9a00f400080251caa03ac03b868d0eaa002472c842b07d6397c00b8e5b001637b422b84cb1cba06d40134025814e35340068c5f00123964003803d078202fa00bc007014e35340068c5f007a00040058ded0012396404783ef07d2397c72a93ad02e21a0c39591db1ebe39742598196800f002472c80071caa0dc40538d4d001a317c01e80eb07b64eb40b884211c5a1a0c34284ef0e56009415891db0d463972003c00d18be00041ba83b70852111472e80071cb60f8c265804c800f00041ba8017076e4a847c8800b1bda053c00084451cba3984214850d1b06010c00386dc808706ac0068c5f01d6398403180091cb2023c0538d4d1c921fc4639868710de1a6c98b87750e8a154c25c844d0825001e00084451cba360c0d5800d18be03ac73080630012396404780070d0e1b52003c001088a39746c181ab001a317c07580a71a9a00f40319317089a415c003824723ba33da00bc001002e003462f8f91139a14bc29283e303ee396a00bce5f001a317c1f289cc801b000406f800d1cb600040048e59014e353472a804906e20f5c210838f0e5a1ccc39587610a2e15cc00b83f31cbe1a040aa8494802f39540048e59001a396c1eb8421000205545a5400d8016058c6f64001801a000472b800b1bda002472c80a71a9a052c62f8a2f007a03ac00b400d9cae003472d8001001637b40a58c5f07a6029c6a6803d08ee39740048e5900ca03ac72a80770d0a1a4403c915f1ba61bec02140799cae003472d8001001637b40a58c5f07a6029c6a6803d01d601dc342869108ee39740328e55027a010c0058ded000206c40048e59014e353437d81831ba501360058ded001239640538d4d007a03ac0b880771caa1a343aa84570846010e2008cf6801b002c6f6814f0003395c0058ded1b06010c000847b02c6396a000c043001a360c0048e591cae00049b3800b1bda058c1e58e5a8003029c6a68103001239641b9843300021ce439e87451ea2104409a91bf07ce4ecc2b982b71cba374c72980930e9a1fc40968ff5061a196c13b40439b06395c0048e59014e353462f803d009a28bc0219366809b317c0068d831cae120472e8a2f001637b40da80a71a9a00f40048e591cae0dcc21980eb00ee1a0c39b872b272e01342084065801637b40da80091cb210cc9d680eb0d06361c3958517009b16ac9758e6080871cf43a08f510d1a02d4993400d801239640058ded0846108467b84011ca9002e03c8cf7001a010c03c8cf70016133c0048e5902e22592021c00b099e03bc0048e59086a029c6a683c1008639540248371084244ca021c079007f013467b4011884a340a005c0091cb210ac005807919ed002e005800d809a3952005c0111ca6067c0068e5b0012396404780a71a9a00fc62f80650016010c2128ce680cb002472c808f001a396c0088e53033e00fc62f80a71a9a019403d8cf701c210949db869a80f70f0442a4065801a396c0088e5301de002472c808f033e00fc62f8371014e35340248fd70e620e3c2128043a0ea33da01fc06307ba039c7cb81448023003472d8e5d001239640538d4d000201e42688cf701221d34730801118be00f40b883e306fa395434185cf00b21b9472780ad233a3f6c1238e491c560764991401180f233dc0068e5b1cba002472c80a71a9a004472b803f1caa108407b8042807f000472e807919ee02443a68e610b96397c1fc803e808710849b1403f80f2010a008c00101221d3473081c1088a036c13886dc801b3974008800d007e01e4517804390aa33da01fc0a71a9a39740328c5f007a039c03b8683001239640088e57086601a4047803f1b0606743a1403f9cba010c03c8cf700b2024400689cd0022395c0048e5908660dcc0538d4d00ca317c01e80e700ee1a0c39b83ab0c2a01a4243808f00023044609807b033600fc0cf8dd31ca604548af874d05ba39841bc8515007207543348107021217bc22e407b801239642198069011e1d0a032c043001a00043734043801239640088e5708660dcc0068e5500861a14034808f275a03bc37e8c5e8087029c6a6804900123964012c72f08420e4427782b1097d003600683c1001239640088e5706e610cc034808f014e353400083f707ea317c72f80ef007a01dc01280a90d061aec39b86ab075629d43a68e53033e03b46398e490d6e06ec0df8dd31b0604140c490791fd21c84098400d9caa002472c80111cae) (ReplayFast.packedGroup 6 0x16bc301863f0a9e18142f88f331e76142405f84b5001e08cc9988a78801f12ec007918b06d606cc1b140bf8c821ee43be87f8817b0d8c12d831080c30f0403040b78c7e02dc31f8569007f00fc79d82430b3a02f496740b79e6a010c31d85f11e663cec05b80bf20fa142205fcf3b1e66010c05b863b0be214242c3836a816f04941e4918f150e464407483d71d75010e31f863b0be23ccc79d8f81016e010c2b480bf0382033c07c80fb06d507065b58bbf079242a41dd83bd231e2a1c01a919101ae07040a189cf08f23682067c69f0a1102fe22a8f811e7618fc799803f017e02dc0218569019e18ec2f885f5155627340fb831b064e07cc57641f78caa1f3438082b30a1107ce188836306ca03f418c8508819f2fac22a8b76808702fc01f8f330c7e3cec7c08043048e08040f98ad917ea013414c85a5019d07ce2a781f31419010e05f86031e663cec7c08a051432268450680430b3a184c4fd40438c7e18ec3028f33140a3cec50c897313de12dc7c089a10a9e17c42fa8351136e07dc50a84d900861dac25041f78db644ac847912282674f2c2c840cf981a3dda05bcf33007e3cec05b4043943228540218a0c816f12fc05b84711ab102fe799898a807f02fc799803f130e113c538403f8c0602fc7998f3b019e257c4a5859f007d033e05f8f331e76033c5f5844f1751033e301863b0be604842398133017e17c47998f3b007e2104411859f15221b6c5cb80cf15f100fe05f8f331e76048431d85f3016e11cc01f863f0c0a3e047a7831b064e0d8c8728b2f02de00cc00f8035120a2be422789b2826702fc7998bbf089e2e0a05fcf33017e048431d85f30c7e04cc2398f91139a27540f3d0e50c320daa05fc63f0ad204cc01f863b0242153c2f98f3b08e60e240f389f5017e2ef42278b8083cf29ec53b810f05ad04ce31d81210c0a17cc31f8473071204cc2d781e7130e277c4fb86030b3e2b0a0f3c4b708aa0b5c0928569042904ce31d85f3024211cc1c48f3b097e18fc5058a01095e3b1c2448125026615a450940619e66018431f40bf8c820a744128827017d00fe7998f81007e2adc2278ace807f18ec2f981211f0211cc0fb8603007e181431f81e7157a2b1455984b90b5e199a0f3c3891e76113c55781e708aa0b5c4cb8569156907de7c08987089e294201fcf3b1f0200fc56941e7896e12bc565419b8c020c82016c0290336122c0168be50c86182c0f388fe805b00540f8802d0336122c4ce864f130d066e0f3802d0d0207dc194819b1441079e0f3848b03d9079e0168681130e26749e181f1002a080a016c681005a04840f3898d0432025c104421982421a040f684e883cf1a040f3809724ad079e0f38643005a0484340859504fa13a41c641e78c86079c340801503e2165410c42098916182c27c898683cf00b40908681043638bc2ca84e8805b025c0168229130e0ca43408203021100b61148987090e082405d82a106521a0400a81f10212292c3e381fd03f6079c290884f04360d3c17285990c5a089c5bf802d171508a6194848f09162734115801503e208a2115c48b03ef0ca4340801b03e207da104c3290d020824247848b139a006c0f8822903ef08ac08481f724ae4a02115c98d24ae29da114c68103da086613e810923be22ca104c3290d02261c4d9801b03e204247fb87070f6a18b430581ec8407232493385a3173107de5e485a3170907ae230845f0bca00520f3c39b025e14820e4c623253e0cfc94e925f03760b8433041b18ab6142a0bcc2730a3d04de2158e128203113455940cf819e04040e440cf826e12dc320818903ee033c0f381790f9a06c41718b9e83cf0b8c55b849d1f01033e0c481f7026e0bdc25b861103ce1c0c117831f1646159c06741e78c821f343ea81b10e5214f459041c9826e07ac0e48455162507260f382f70c9a0b6c0e441eb869a04de09b81eb03ea28e209bc1f517462a6c3008137172107d6320848d076907ae0fb82f70c8207d40bb93550ca21da42d687ad03d6285c0538baa83eb19340fa8b910f3e0ed20fbc64125c21f343e787670f5a4d540f58b91059a4b843e6876726aa0d345c641e7840607dc0f3420388aa24f20fbc1770ca216bc22a8b4e839307d425b84bf161207dc494832702f21f34388876703620bfc58b81c90446101c853892f129a1df42d68c190eca305a0fbc1f5161205dc10c93550ca23dcc2d485af0b5a1af455b8ab90392187433741f5896e2c245588af302f21f343e781b10f5a072498081eb069a2e420f5c6110916123431541e788aa2d220ecc4df0b1a003c3e08672839325245c68ba5156a086457b41c1a51a2fa20dbc61d1f0d06c6300904a83570ab49c241a98f3e18b20d3cf6b0f5a49ac33a862c834b00547b592648347190c49f419b8aea04220cbc3270ca506461d0856c81eb19043be87cd0e461e8c38683230a0e0d5c14280f4831f1134092418988aa04920c3c1bf02d63cbc460847282fb08ac16f4149a3e20992086c10d029105c61cf81d682d31e542d8415581121b7a0a2c5f3034904fe1fc8942827b2a4c20e41378c8a0c0209ac6410a3504ce2a8847c82630ff4273412d8b4244ba092c9d1089e272a08cc2a103b504563799027163904262ff813e820f169c8a54101838a121207bd1f7030503d614c924724221a5c7b1843d0342)))) (q (q (q (ReplayFast.packedGroup 6 0x18b42a78555116a1394046887300fa045441f80871026023c046808901161f340c992470b521974405408d8112061c0438813011e1eac306862d0aaa22d42ad808b0f9a064c42886f326b249bc47d4089830e204c04787ab0c1a18b42ad8197030e021c4098089011a04b437881a5101d022e0e48817011e1eac3858193030e021c045860d057e18b4105854f107e139c2aa88b48117023c3d58187011603b4316408b90b202340458f7903e2061c439855b10f5072604787ab030e07247fd808b011a021c0c386070606023c39185cd2035072604787ab030e021c4368ffb0f9a491c39185cd06a9065e4748231118d023e10a87112416205c3b387010dde022c04781c9042207c415785ed042e065c25488ac842f022c04784a91099084600d81868393061c04b81930e02061c11b8767055e17ac2f685e31246022c04784a911b5065e044808d0e91064e0c9821911d9064e0c38681032e1e3c3d68192832f190c0c3808706a2011c2ff808f011a16542c085df1ffe06a20b8c4dd0c4603642dd82170a8a49142b28210810f061c0148833030e021c0cb862d0ac2155445a880f0d02153c045808d23de07c47bc81870d0213942a7807d23de04940b8881703820bac8134197830e182445a86070c16021c40d81970f3e18c40168fcd11a5065e0c3860d01db182c43840878f561c4440d8187039200a410d821d010e03b40cb85c70e22022c046823310b20a7c42d41978ece2374045808f0952116c46540ed91ee219c90585c7111d021e0c38029010e21ec3d58701030e219c04b926a810f086c3d5821d0f523c6404382290b5208bc4c6885910d6065c42d822b023a4f3443085e5089a03b442f422f84361eac10e87ab0e02061c11c822f110108e63d582330e0208de08e81f1254a076a115c22b0b7908ce388920b0e02061c436822f8aea49aa115c23903b108a6117821b0f5608743888229045508be3d5821d09be20e2114c7ab04521c44905859f111244ac45b422b811602344c6885910d61974183885a84531eac38887ad030e17fc9058229089e150c45f422991da19744d9421d8c8616541dc81868437061c014821b10a2211400a87ab0e0207c49358842843716840c380290f561bbc044808d04b207c410d8187002a236a10dc1870f5617fc322877c8393206c0e48215930e113c43041c98f561c4490581c90176085210cc44f116d0856388920b0ece022c04789b3227622320e4c7ab0ece022c04780bb112a15f425684a71119064e0168630830f061c10a881a830f061c40581c9032607144174193850607241ac808b01121b040c941c98fee08543f58187045e1f720c3c08f0436061c3fb87fb0fc21fcc30184af162e116c3b4876f1ed61c4c90587e903921f943f7926b1e5207c419c8800830f086c10c82150456087446b88992232071436186bf0d8a3dac7f18727241622340e488751b960d5c090831b0936487497b92d5200e3d5c79f8186843b0854114821d113508a610d8645042a086411586030116023c11988c308b608a425442338116023c88c81c50d7e1b147b9872725be129a115c08b011e0224432885d130e218c0e2845b093d086e10d88f30436022c46b808f045612ac461422b8436261c301920504533dcc31e88b08437086410a808b011e023410d87eb100e1fdc89d84b104561dbc3f2871304660a8411b88010472448c25e8228846f08dc3fb421b842a022c04780890436239445181c5093e116c469421ba40a022c047823f22321afc3638f7322762194301864b0436165446e421b8116023c10a823f22321afc7b9913b10ca086c3618f6b0d8e4814301864b115a0ce42d181f111b649ac08c8874847f085410e4237811e0a52119c215011602343f491490fd508be044808d025a08bc7b986ec8433201410a889f11c2086488c88ee8433022c04786bf1ee60862117c6450116023c11785db095108be044808d0b42095a115c3230116023c89d8f7d268908a61788e80843b113c44b421b811602347f1821b113223948a4888c84373f8c7b9808b011e023489d84a9226e225210cc4a908b6233a10ac219042a113c45d421991de085624d800e805f1e3458b8175080e164a00ec01d005d0826815826a84073c142118d2083ef0ad42bf41e7806e07da017c02f2792079a0d8c64b04fa1c1c0d8926b150907de2768237038107ce77983db193d079e10291c0838304cc2c641b3855e261a0a4c2af0c6904d627d85fc8203191416040a381462602007c2f3001d03a60338742817f087410f8149004220da030c4e50a56130c2c540438f263e441f0403f84d6014420a400f801e3cec4c8863f007e15a400789831312010c030860f0fa219fc2d7863f0a9e18ec2f9859d054a0b5c2ec83a507120a041ff836b02ae11ca030c00f096e261a01fc125001e11544c3400f8c7e3e0401f800f0ad2265c22a8100801f003c01f80bf00863e044cd85af0712180c4ce84b705ae2ad42cf8134807f003c31f81e70c7e00fc2b48061024902fe79d8a0b016f113c4f340619e66003c7c889d4801f3cec7c080b7134e02dc301863f1f0202fc2b48997001e018205fcf81016e180c07480430b5e18fc2a7863b0c0a02fa074c59d019f167c55a4061808616bc31f854f0c7618147c086c9017d003e7c0863b016e010c22a8061159a) (ReplayFast.packedGroup 6 0x1eac04680110c8a006c0f887010bfe1df420b8ff70af502b600d81f1015a2b7c01480110c8a18a42ff88cd274e06c420b93c3019d02b60168681174202b4008408d83020cd41d380f70c4208343cd808d03760c544ec801a81ef0cd41d381150bea3d7434e801b13b2023407b4115868223e204bc0972785042e20b8c31019d0426541856f0c42151a03cc933128e01e448f41078afe30c45124103a4d63fdc54440f587aa27bc07a853681fb260c257898481f71a04016921881eb143c09140ed8d0200b47118d69001a080c0e68d2081c3117c83d407d81f6137431282a10bfa01f43e38103081501f607a801503e21e7c08391df0c4a03ec26e801501da0a842fe845f2386038422c84ef0a1a07040ef90272052213c03e805115c2118c03980fc820f28ec06d40ed854203b40b8911f2539040e0fd81ee81fb273421b84bf1dde347c0e5912c81c3038401693c901f6137431282a10bfa477c0f5810a81c3038407a40fb81ea005407d80e90f561c040f88ff70f3e289c06d40fb81ea03a43d5870109ba00540f88ff701f618940fd840b254a17f207dc79f279219f4448888b005a131a07ad1df12fd03b62d984dd05420cfc0a2912881d712e42a640e98352182430589ef01d203ac0d4860b13d903a63cf8631005a03a42d99143163a08b424381a90c16181400a80a703be27342a38f45109e004c03940eb80361e7c0d485df0b3a07c427b87830bba24da074c79f1ff60d0c0d440e181c20052072c1fd002903860f885a101bb1e7c06dc1090bba179c7f04087810e03d206cc0871f4d02f607589768173261c14d89b2816b12c425c8abc814b06e40dd921c811f215401f408da426301a03fc7ab0e02019203dd26b0ba901d62cf91a4808b17d434e847f0c420cd42e086651ca20c92010c8af218d00464ee844f13ed000e06584188003215468a80010186031c07d80f91d1e008403f801102ba051c0018e031b3e3b242688d15008a071c03d4045833a439c02290971d710046000807f004203e470180fb10aa34548c28d5b002201d487986930d4e023489c8d9e811b34546ad90f30d2a1b3c0a98ec909a2382c0d08ecd214a3d1475c83d7066d008676080211d920f2c0924021810e000403f842d00d203e470180fb01ba215468a815302ba367c6ad819d002219ec87940119d1e3454001c24704a605ec8138e448003021c42a8d15010a1b9c0278eb91ab6000c76680011d8210e40088ec902a6058c6cf868b1c06040c24080e11f8500461b783c5014a083c6cf814b1c0500060018ecd010a013c00f86e710aa00046ad8ec91a2a00440a58d9f26da1ab47cf909b242a3782008ceb91ab63b2468a8e030342133400884c31d8900060018ecd010a013c6ad86e71d72008c01088551a2a058c03a83b71e8a000476288f51bc1000e42a8085003e013c0018d5b1a2a01d40c681b503063782001c0850046023400183b71d8102362228ec100071b9c75c8085009e356c42a8d150786000a000c0870852036475c8d15087e111c2228ec51da23b3452e837101ca427434787150e5610442b98ce9048a0c3417b8ead035a21dc07482b704ea0002045c2090dd5007619e828b003a1ddc2dc858d0b1e17c445340898ad615bc28083fe80d71a8453984a480cb261c98481b2802f188431183630502186c032806b0052005c4c38a03133a2814296855501b6281a00bc08b0c46188430d80b500ca01ac01484ad0cca0d941b180fd038602240e785b9005a1a0400b856b011a053c7644017895a199431086230112073c3c2844303ca186c2fa808f017a07ec1308185012a3b240a78016812b17cc2b7850101d9005e9318016811b4e9c2b59263158e0ecc55f408b80ca0d8c256866504e621f2035c9ff141212bc4f940658c3602344c78623134a0d941b18621016a01944ba8605038601ac04589ff012a49b4508845b01fa2c2c058891b1a26211c0bb8f3f0cae11040ba89b922863dba04ac61b131e188c4d2845b0c8a17c437f861709b6212450d408d8c461814310861b06ca070c1b180b500ca01ac27a899d130e0d941b186210c4602d403286050386186c035802909ea280c4b789f70c8a17fc00a89df03e2041a045c61b0c42285c50283b313f501ae4f4864513e617fc01489ed12da260c4cd81a700d6276a032c621011a00a404a806501162f1a032c62113de18142fa80650a9e18b400a87ab03e202f438089831fee26ba04ac08d0386025427a89f6812b023401481c30c420ecc04a808b17c502560e1808d0766261c31086050bea02540328a04812b153c00a81f1017a096c4d98ff70d421bfc0168f730716429a046c61b0c42285c04580650ade0a2412380fd0c460224046808f03f6096c7ed8501012a04ac8328f3f05763aac7408ddf05f62a5204ac3c10c42188c044861b0be6079404a80b901db0e1c36840959d6e344c75f90e1008a109c16c4065800218842f8850301da07940328657012903b679f908b012b3b342898ebe8117186c31093a70ad6022c76681e51e7d023e30d86210be2142456e8504811b0a2407e861b0c4618842f885f5062602f4909915f038e04ac0f2808b0a12141430c856f012a05ba045c61b0c424e9c2b58ecd0cae0192044d2bd0141021e0c3808f0f56021c0d4860b104d021e04787ab0326061c04588130c1a)) (q (ReplayFast.packedGroup 6 0x2d625f80110bfe10ec08780b524d61f0c55d4091824e14740698091076e18e412040a180da2b6c0a6862d0f561c0404b81f1024a004425f864505da02d406580a103e5033e04b81f100da04941d081fd15b6004432280c10006053425f82ed0c5a1eac38080cb016a431c050c0a1087502d6008810f24d602d2065c0110c8a28ec2e440c180da18a4092804705ea431c4b480a195c22a1a04bc01500d902562f186070c1a0abc52b4031932a00c44b1409381d602f2036c02900da049422a8acc80db01144bf8029024a006c0f88093091e2b3403693c28127006c0f880030052024c6188ad68127190400d81f1005217fc89a87ab02161df2046c17d15c902262ab8124810f477c092407f81be158403ec0a90249011601480450036299459081f10bfe49ac7b587c316690116022807f054601f203fc07d0a9e0adc02381110d9501f604b802913110116014807d008a4504501404580521ca432085ff008a278203ec029123101ee2d5831c80df239c5f9406b81364ba456440698c06094404340458b3e192a01ec883117225f4018896080771df4324864301ba263201ac7ab0e021eb42ff81030f8601ea00ec003008d005e5468124801319148be400380060114046803d002a07ec0fe801720fa02142c3800700120d9c7ab93250d7221e200bc08d007a00540fd8017008a01f48ef839b0142102c24c86d109c200d2004c003011a00f400a801303fa07ec83a8009008a01f4314835120fa02142c3800706d60d9c7ab932502ce042452a4009802e011403e808d007a121c01684df279200240f881fb15c6007401ac1eb073617f40608472803b2a9c7178879278500260468ae31659001e42a907d04cd000e0038003007a0a2c01a8319003a1a0419d901103e20d7c1ad8017008a01f4556802d0c621eac3808065089e0024425846d143d00d600a808c8007023400a808d00d2137c03e803d006a3d2400b80450076000c853825f01fd01a601e808d03f607c47a48007067a0cec00b868100d2102c2ae802d09ba18c42fe87ab052e1c040a44069807a0234003804503f64c940638056807716dc1c1865f155100d6046803d000e01f404980350a9e1a0427380a910f100d60228007007a02340fd8035264a0f1a01ac03b008a070c0f8807d006a011403e8ae3075a18ac3d5870100ca03f42278ff7128900ee003835d011a00f40fd8f49002e011403e8487005a137c20585fd032a0aac089816e800f005c00387a106cd00d607b807f0c61001e01a846b011a0054046803d090e2b6c31887b10cfe1eac380807d002e1e841b2815f0cc602b4260828b050219842d4804503e207f418c806508aa113c2ec8595000e4f44065838101c1001e2068663037e18a4003850300d22c743ef8b50806b005c33180ad0f4213040df816b08e2005c3d0807d011a00f433180ad098206fc0b5812101920a0433085a9008a2b6c2068035005a255c3188e770fbe1eac0f885890e0207dc0398aa505f900d601e828b002e011403e808d09be2b8c59680e502260c6401c80cb214d005e046803d0c5217cc2f88621002a00d414583190076140c2b7806b090e00b42c6801d01f2005c1ff8487012901ae03e803b0be601ac037810d08e501be03e808d007a01143108035051617c400a83190c5200ec281856f00de01ac008808906b6033c0b580d10cca0ffc07cd38f03ca429c4ab40d195b618c43d581210e0219142f8801503e2195c2c681f72431033e2f9809582b611ca044c07d011a00f402280350be2005414490110076140c037806b01ca091c00b8a1f0cb61edc35a406fa30e033a035c08d0c5218842f8803b0a0601a624c856e807702341cd808d007a188400a8501006a0a24808828b063201f4123887920fa3e4423580891a423bec64e806f00d201ac01d86572736033c7718f0d0406388c0cf91dc81132b04016406f811a00f43108015006a41f443c8289202201f41a88d211df63c24034843900d6033c771800d1c46067c0aa406b86b6238a01ac03d011a00d413380150c5e17c401a86590b1a1a040168635011a17c401a86590b1a1a040168045002a07c4302806a806b18a4046803d00fa01142f88621002a11fc7d6806f02121404091858b271e07ec05080e50be600d401c8383093211cc044815b07fd02260378621011a01142f8801508fe3eb4091858b271e01f40508629002e0dac3bb80f9011100d6046803d0c42005403785010c5201f4022847f1f5a04240fd80a10be600d4368406f811a00f402285f10c42005423f8fad0246162c11181f101ca140c1c28419027a031c18d846b00de021402189cd0172122c0d74045811a00f41238629066a4af42e38681005a03442fa8621008a005c34e8f5d03ca08d4587801504b6097c603816102ca0254690820313d63272068c08d066a4ac43d0879b1eae0d9c0dd83150632005203ec08d01f601f406840fb811a4f24110403d807a023400a8ad11f1e229443f8a3b01f500f60468015020e0cd433092b1257a18a40b48f5d1ede3d842fd82a9007a081c8638f8f0da215ba083c115011a041c3108b2d1f1e2b4445241238cb202340e88366822b023408386210bea0cd47ae8b2d221219c40c141078c4600b4302808d16324a2c2ba810681ef1de426940cf86c2005a056c66308921982046c0ad01d2) (ReplayFast.packedGroup 6 0x3c090804720ea051c0ab88df004a161429a4007800218ec30f861d0bea3cec25f81f1001e010c34f8157000e030c06392e5024e088c0c183bd062602d40008f3b001e38240a081e900523af2011c001003207c423981210022003c0ad8047098600b402e85830c66078c2c593a10132056419790a913560ef42a08511007201142bf8023132101160008645001e16140f68029095e388402240398c8a261c15a85850dfe07b425a88230202136c503402d800211cc1a684050c664e8200cc00108e600b431f86370c3a00640ad84048033056c00c402d800200b400f80390be2187430f86330a12010c798808e8087000400780470dae0ef201cc001005a11cc31d815b008e00e47a681bc8073000401684730c76056c02385831e8a004409082970bf214242c5864517423ddc4bf402d8002007c54e80110c8a11cc09081b7069a00e485e907520e6031406180c7008e13041df832f246218cc1c082c7052e4f1c18480431742170c0164039800206dc00f8a9d002211cc007826b04da479480985410d62011c26083bf00020d340db86450242003c19792310c660e041638297278e0c240218ba100da00b67bb8991130e008e2588a53051a0f7a00fc001001e008c00f81b7073a11cc027805b00aa09ac2a083bf008d007e0008023001e007c239804f00b6015401c826b04d20edc136904c803f000402f805904d209ac136805308e2004400f8023001e0174039850d202615048078183076e130420c802d00ee01d448e40778002487477a883105aa148a03ac917096201d4014891280eb387477c8c9b0426347a039c0530322017600086370c3a006201cc05d008d005622f803880030054227800080df130405684be80db3fc4357826a80cb27bc25c82e6806700cc1538f6103be4962030c3930cf2245a026c771013e01340318049062d00b62a4802d183d01162cf89be80131914301864b2492002201cc039047604cc37a4043a43a4bdc8608596807b254449a895912ba0cc449c403b8aa2267a018c3c1071d00be1e08076805b0f8c092402989120492010ca1314063c544f6401d813e1dc41bd85be8037261c4d9809f0fe90066021812480030004504401580022792005c07b00dd000e42a907d011500062ff801b00320004001801d01d228ec00a87ab03e200ea001c01900021a0400585ff17c228744bb859b126209f43d5860d01d2269a000c0190bfe000c00080e90f5a2b5403040038016000c05b806c8007006c00a81f1003217fc05480a715aa000c07487ad00c1000e00d801900060eb4018807f0079006600d807500da17fc00c811d03e20044322802f0232266c03c914b130500664f186810bfe00b431881a30f55002e00d802900ea01b400884b1003201940058455010d006600884b109be197436d80190b5248a42a78020805301b401485a103ea25b2014c01b00da181c320937f044a01f200dc029008a267c0428a13003607c42ff898924d614e47b58542808b011405d8074808b00a40428a130c0e246403689e100ea271402281c5133e1e7c9bf9131146e16640394085803607c401480031312011429c80dd133d01d601485d300da0624042807500da02a400a863103e21eac3d9854b0e021d9c3bd80111fee242c0d589ae810b01d4036848f0916049400a80a903e2036c03cc59f13b501d64c0897b0c8e01b403a898280db261c00d81f100da03a43d587010f5a17fc15785e7228e277a039c305141d01b60148987140601fc4ce40658d0248a2030c527002101463b88995138a25f46b789c6808f01cc1ff8124806f0d1c07a8141110a22742578d3e806b16149678062805f08c47b8802e800300dc04b806500a2011c83e81f1024a158442a81ff0da600042438631006a25fa000c09700ca0144042804710aa41f401b81ff0da601b409285612792161c0468079068a18a4000856f0a02091c0098521026201840a390610d6a2a7c24787bd0fb2089a046c62905ea000c1374047806e025c032907d00a201b4023801d06a221540ff8587010a3d24063906100f2056c0b385210836140407640798b0e41f41b54037812e0194009907d00a207c403681250066077c0f081fb0ac2161c04280c5018600dc00e804717c2060c8ec8a3b06d2036c0a8921704f900de04b81df00da138c01b81c080cb019401680b900ca000c04b81f112fe1a0431887ab0e0230c404a882b096a09f2032c06d012e033c04880b900060304314850109fe07c40928561011a2a6494489bd0f261eac243846f08ca059438086270bfa3d1c03282ab0fb6113c08d81d904be146403c408d824a01b404b80910a020e6404680cb014211ac3c940cb8a020e6427f92a281834f241cc84ff0eb6076c81381c0817301b404b80910a020e643148125008e02e406580cd01420302066c06d008e18a404b850109fe049454c80c0819718a42808399105a04e4060c2f5137902e60368047012e0244280839909fe04943c98a99014216d484b40b5910a02e2050c3b70a7610fc8a14091818201b456d809703e20494001809109c2053431687ab0f5a1c0428180b50c5215bc0368adb029a18b43d5870108be025c0f88f4d052e0abc4bf4091800601b456d80cf012e07c4092814d0c5a1eac3d68701014207ec04880b507760edc26e80cd0a06102c29081391e99))) (q (q (ReplayFast.packedGroup 5 0x5602485bf1eee01c40518960800b0004001834d000e003c147832f036e153c83a808102b605841f9815108e600ac2fb80150192035406b81990a42087c20c81d50016029400e80490b7e04dc00280e302fe02ac2a4804b00ce03c41b7854d08f6036469281051ad900760008201051e027400dc0610eda2432005c201146e0a3c0088645009a1714164802509e2002c71f4015800211842fd863300060d340038201146e0cbc2a78011001e060c00a84bf009a454400d809d068e14fc7044015802211840c185fb0bee28dc322801f19fe00543ac831b0052066c00e4029840202740128918803f07e403790590981001e000832f00060d340db854f00221914007812f000e18cc00485fb08c2119c234801f20ea02040b08083007e17443a58293202607c401981e703062e840bc828125a60094241803c803f00640b5814301ae0af200cc001001e074c9798046800f00041978003069a003c31d85f3000e11c41fc8b2f02e647dc275400380020064197800f0052002422f846708d2007c0014029803e3cd2001c02920ea000c2e840298002003c02383b701ae074c011c85702d5007e0008019001e04bc197801f000e0024238850102da04fc27591e902762cba00fc5f708c2117c23385e50a110066000854f001e00640c489c2803306240008019065e261c30180110c8a28d400f809b06a6063c996401f944601a452640198002004432280190312261c301806b12dd0066000800f1386113c4df400d8022191430087bb1ee60b0c3878aa10b1617a403284a28013000400f80070022003c1978009003213ac00640198002003c8fb82051e8e42540ee81df0066186c30e8633097e006413390130a824e1c0a1908b006d0066881907510790036000801f000e11c41978009001a00441c48023220641d406180c7003205aa011c001003e001c1978471001200340088389001e1744135816b2026150400cc143202a06dc1bf854f0c6600642fe400d8002003c2fa82c50c6e081409f84eb02d6045c0a180c320263022004c001065e007c003800f025e11c41cc80090bea1d6c16286370556140408b813f09d605aa004c001065e001c04c80bf069a3e441cc800f025e11c400880230c6e401c8a6805d0be212fc0f8869f0bca41d40b08151018e1f04972811f115e0b2407a8175001200e407780891a7e02bc69e86e9034208f2004c001200e12fc006808900ca208c0048a668047000431981348033135412186450a721c3a003c00100221914239801f048e003c00c81f100463cec31d863f097e18742a78007069a08140eb81e703be2e8401483bf018e150402b40298002) (ReplayFast.packedGroup 4 0x11cc0908157009a00d42bc898680170004002863b0be23cec003832f00060d340db854f001e003400a923101aa035c00540158002001431d800d0be23cec001834d000e003c19781b70a9e1f2c0e9800b808e130c005400d8002001431d86050be217d4001800f1e76001c1a68a37065e06dc2a7838908e205bc597817322be04ec3e581d322a21714006819b0ab20082002c001001e001c001834d146e0cbc0db80110c8a18cc002838908ce11c401383f901664ddc00a81c303360144325872922ae2c0a00ac001001e0a3c0b5915f003a01242df80e3183e02ac0bf84f1075e1142002c0010c66000c1a68007146e003c19781b70022191400280290032008c090812908d2049c0c190230036018c02680150532007c14b88110dee46b200dc2010056006c012402b8986011a00cc15913a60062011c02308e5006e000800f04020a3c2a7801b005638dc62b80f31c6900ae0008a370c8a003c278802b0492261a015c001001e0714124897c80370004100828f003500a600080050c66003c0038003069a080451b828f065e06dc2a780110c8a035406180d70162011c26192f3077e0a5c2fc836d0056002c0908159014a0054012801b005200b4679818b1ba100b60738041005e1a143978b15006100a64558c22804b37a462880f31bd5)) (q (ReplayFast.packedGroup 2 0x470c34f8207002605443e08033006d001614784bf0c8a013451b8201000a001c05e8c0b1c76192c0328707007649ac4c84007851e001c4e0899b0a9a302c2834007851e12e471d8c0f0b9a1c5a002c28f1c7a024c723400380020044322800f00060d341978007146e08040028f3b0c7612fc2f9800b07f2) (ReplayFast.packedGroup 1 0x3002e125c00040038002000c31f8011200e12fc31b861f0c3a18142f885f3001e0024002834d0a0645341a4805d2212))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28615 : (runProg 6 (evenMask 217) (s28615,get4 s28615 0) p28615).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 46] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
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
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h23 h28 h30 h40 h56 h64 h76 h84 h90 h106 h107 h110 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u109 := (R u126 (R u110 (R u106 Z2380 106) 110) 126)
  have u112 := (R u126 (R u110 (R u106 Z2386 106) 110) 126)
  have u102 := (R u126 (R u110 (R u106 Z2391 106) 110) 126)
  have u78 := (R u126 (R u110 (R u106 Z2393 106) 110) 126)
  have good : Claims4 f s28615 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4107 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5171 u20 20) u84 84) u109 109),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1867 u104 104),Z6031,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7450 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 Z182 76),Z4355,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1182,(R (R Z5397 u90 90) u112 112),Z1182,Z1182⟩,⟨Z2207,Z6849,Z2207,Z2207⟩,⟨Z3341,(R Z7649 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z387,Z4708,Z387,Z387⟩,⟨(R Z1470 u30 30),(R Z5554 u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2602,Z6976,Z2602,Z2602⟩,⟨Z3564,Z7831,Z3564,Z3564⟩⟩,⟨⟨Z625,(R (R (R (R Z5077 u20 20) u84 84) u90 90) u102 102),Z625,Z625⟩,⟨(R u65 Z1701 65),(R (R Z5719 u102 102) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2744,Z7201,Z2744,Z2744⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R (R Z4146 u20 20) u84 84) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z969,(R Z5211 u102 102),Z969,Z969⟩,⟨(R u40 Z1925 40),Z6716,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u121 Z3055 121),Z7483,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z266,Z4464,Z266,Z266⟩,⟨(R u121 Z1274 121),Z5438,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2313,Z6882,Z2313,Z2313⟩,⟨Z3388,Z7727,Z3388,Z3388⟩⟩,⟨⟨Z440,(R (R (R Z4943 u78 78) u90 90) u107 107),Z440,Z440⟩,⟨Z1559,(R Z5602 u102 102),Z1559,Z1559⟩,⟨Z2637,Z7032,Z2637,Z2637⟩,Z3614⟩,⟨⟨(R u7 Z714 7),(R (R Z5097 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u106 Z1758 106),(R Z5739 u102 102),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7256 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4188 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1073,(R Z5279 u107 107),Z1073,Z1073⟩,⟨(R u71 Z2018 71),Z6761,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7525 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4592 u107 107) u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1364 u28 28),(R Z5477 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2449 u107 107) u109 109) u112 112),Z6900,(R (R (R Z2449 u107 107) u109 109) u112 112),(R (R (R Z2449 u107 107) u109 109) u112 112)⟩,⟨Z3452,(R Z7752 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z531,(R (R Z4995 u78 78) u112 112),Z531,Z531⟩,⟨Z1594,Z5642,Z1594,Z1594⟩,⟨Z2659,Z7071,Z2659,Z2659⟩,Z3651⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1818,(R (R Z5798 u107 107) u112 112),Z1818,Z1818⟩,⟨(R Z2874 u120 120),Z7298,(R Z2874 u120 120),(R Z2874 u120 120)⟩,Z3876⟩⟩,⟨⟨⟨Z87,(R (R Z4271 u90 90) u102 102),Z87,Z87⟩,⟨Z1114,(R Z5339 u90 90),Z1114,Z1114⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6809,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7596 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4643 u109 109),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1388,(R Z5512 u107 107),Z1388,Z1388⟩,⟨(R u121 Z2541 121),(R Z6936 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3505,Z7791,Z3505,Z3505⟩⟩,⟨⟨(R u76 Z589 76),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1649,(R Z5679 u107 107),Z1649,Z1649⟩,⟨(R u56 Z2683 56),Z7148,(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3729⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5142 u20 20) u84 84) u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u40 Z1835 40),(R Z5834 u109 109),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u57 Z2940 57),(R Z7360 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4059 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4120 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5176 u20 20) u84 84) u112 112),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1873,Z6281,Z1873,Z1873⟩,⟨(R u57 Z3020 57),Z7457,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4379 u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1210,(R Z5420 u102 102),Z1210,Z1210⟩,⟨Z2247,Z6859,Z2247,Z2247⟩,⟨Z3355,Z7684,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4906 u20 20) u78 78) u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1484,(R Z5565 u109 109),Z1484,Z1484⟩,⟨(R (R Z2611 u118 118) u122 122),Z6988,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3572,Z7849,Z3572,Z3572⟩⟩,⟨⟨Z653,(R (R (R Z5082 u20 20) u84 84) u90 90),Z653,Z653⟩,⟨Z1712,(R (R Z5724 u102 102) u107 107),Z1712,Z1712⟩,⟨Z2764,Z7237,Z2764,Z2764⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4156 u20 20) u84 84) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1041,(R Z5227 u109 109),Z1041,Z1041⟩,⟨Z1977,Z6720,Z1977,Z1977⟩,⟨Z3071,Z7488,Z3071,Z3071⟩⟩,⟨⟨Z270,(R Z4484 u109 109),Z270,Z270⟩,⟨(R u121 Z1280 121),Z5448,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2320 u46 46),Z6887,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3420,(R Z7737 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R (R Z4955 u78 78) u102 102),(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨Z1569,(R (R Z5618 u107 107) u112 112),Z1569,Z1569⟩,⟨Z2644,Z7044,Z2644,Z2644⟩,Z3619⟩,⟨⟨(R u7 Z722 7),(R (R Z5102 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1787,(R Z5746 u102 102),Z1787,Z1787⟩,⟨Z2825,Z7262,Z2825,Z2825⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4208,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1077,(R Z5291 u109 109),Z1077,Z1077⟩,⟨(R u71 Z2023 71),Z6767,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z3181 62),(R Z7568 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4600 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1372,(R Z5484 u109 109),Z1372,Z1372⟩,⟨(R (R Z2453 u107 107) u109 109),Z6919,(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,⟨Z3469,(R Z7764 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5006 u78 78) u102 102),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1602,(R (R Z5655 u102 102) u109 109),Z1602,Z1602⟩,⟨Z2663,Z7075,Z2663,Z2663⟩,Z3666⟩,⟨⟨(R Z780 u12 12),(R (R Z5126 u20 20) u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1822,(R Z5803 u107 107),Z1822,Z1822⟩,⟨(R u56 (R u40 Z2881 40) 56),Z7306,(R u56 (R u40 Z2881 40) 56),(R u56 (R u40 Z2881 40) 56)⟩,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4308 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5356 u90 90) u112 112),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u110 (R u106 Z2169 106) 110),Z6815,(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨Z3317,Z7612,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z340 7),(R Z4651 u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1392,(R Z5523 u107 107),Z1392,Z1392⟩,⟨(R u121 Z2548 121),Z6942,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3521,Z7799,Z3521,Z3521⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z5061 u20 20) u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1657 u128 128),(R Z5687 u112 112),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2706,Z7168,Z2706,Z2706⟩,Z3737⟩,⟨⟨(R u65 Z853 65),(R (R (R (R Z5157 u20 20) u84 84) u107 107) u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1846,(R Z5843 u112 112),Z1846,Z1846⟩,⟨(R u57 Z2945 57),Z7403,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4067 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4128 u20 20) u84 84) u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z942 u20 20) u23 23),(R (R Z5181 u20 20) u84 84),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨Z1894,(R Z6409 u28 28),Z1894,Z1894⟩,⟨(R u57 Z3030 57),Z7467,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4408,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5425,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z2264 u12 12) u42 42),Z6865,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3373,Z7698,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R (R Z4910 u20 20) u78 78) u84 84) u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5583,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2620,(R Z6997 u28 28),Z2620,Z2620⟩,Z3591⟩,⟨⟨(R Z673 u30 30),(R (R (R Z5087 u20 20) u84 84) u90 90),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1735,(R (R Z5730 u102 102) u109 109),Z1735,Z1735⟩,⟨(R (R Z2770 u118 118) u125 125),Z7241,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4164 u20 20) u84 84) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1049 u23 23),(R (R Z5259 u102 102) u107 107),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z6732,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7512 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R (R Z4527 u102 102) u112 112),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5456 u102 102) u109 109),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2404,(R Z6891 u28 28),Z2404,Z2404⟩,⟨Z3427,(R Z7741 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z514 u12 12),(R Z4966 u78 78),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1579 u23 23),(R Z5623 u107 107),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨Z2648,(R Z7058 u28 28),Z2648,Z2648⟩,Z3635⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5107 u20 20) u84 84) u109 109),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1791,(R (R (R Z5789 u107 107) u109 109) u112 112),Z1791,Z1791⟩,⟨(R Z2851 u23 23),Z7277,(R Z2851 u23 23),(R Z2851 u23 23)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4231,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1086,(R (R Z5316 u90 90) u102 102),Z1086,Z1086⟩,⟨(R u40 Z2045 40),Z6779,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R Z3232 u64 64),Z7581,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4617 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1377,(R Z5490 u112 112),Z1377,Z1377⟩,⟨(R u40 Z2472 40),Z6923,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3473,(R Z7768 u28 28),Z3473,Z3473⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z5023 u78 78) u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1606,(R Z5659 u102 102),Z1606,Z1606⟩,⟨(R u56 Z2667 56),Z7120,(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3690⟩,⟨⟨(R u76 Z801 76),(R (R (R Z5131 u20 20) u84 84) u112 112),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1826,(R (R Z5817 u109 109) u112 112),Z1826,Z1826⟩,⟨(R u56 (R u40 Z2890 40) 56),Z7312,(R u56 (R u40 Z2890 40) 56),(R u56 (R u40 Z2890 40) 56)⟩,Z3884⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4335 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5368 u90 90) u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u110 (R u106 Z2180 106) 110),Z6822,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨Z3322,Z7622,Z3322,Z3322⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4668 u112 112),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u76 Z1430 76),(R (R Z5533 u102 102) u107 107),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2570,Z6950,Z2570,Z2570⟩,⟨Z3530,Z7813,Z3530,Z3530⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z5067 u20 20) u84 84),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u1 Z1666 1),(R Z5692 u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2718 u84 84) u120 120),Z7179,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3753⟩,⟨⟨Z864,(R (R (R Z5161 u20 20) u84 84) u107 107),Z864,Z864⟩,⟨Z1853,(R Z5852 u112 112),Z1853,Z1853⟩,⟨(R u121 Z2955 121),Z7436,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4080 u78 78) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4136 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z964 u84 84),(R (R Z5186 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1919 u102 102) u109 109),Z6705,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u57 Z3034 57),Z7472,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z247,(R Z4439 u109 109),Z247,Z247⟩,⟨(R u57 Z1239 57),(R Z5432 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 (R u76 Z2283 76) 106),Z6871,(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,⟨Z3382,Z7711,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4915 u20 20) u78 78) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1499 u125 125),Z5592,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2632,Z7018,Z2632,Z2632⟩,Z3609⟩,⟨⟨Z705,(R (R (R Z5091 u20 20) u84 84) u102 102),Z705,Z705⟩,⟨(R u106 Z1746 106),(R (R Z5734 u102 102) u112 112),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u62 Z2780 62),(R Z7250 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4175 u20 20) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1058,(R Z5263 u102 102),Z1058,Z1058⟩,⟨(R u7 Z1995 7),Z6755,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3119 u122 122) u128 128),Z7518,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4540 u102 102),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1352,(R Z5460 u102 102),Z1352,Z1352⟩,⟨Z2413,Z6895,Z2413,Z2413⟩,⟨Z3443,(R Z7746 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z519,(R Z4985 u78 78),Z519,Z519⟩,⟨Z1586,(R Z5632 u112 112),Z1586,Z1586⟩,⟨Z2655,Z7064,Z2655,Z2655⟩,Z3644⟩,⟨⟨(R u71 Z745 71),(R (R Z5113 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1814,(R (R Z5794 u107 107) u109 109),Z1814,Z1814⟩,⟨Z2866,Z7294,Z2866,Z2866⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4255 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1101 u30 30),(R (R Z5329 u90 90) u102 102),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2083,Z6797,Z2083,Z2083⟩,⟨Z3255,(R Z7591 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4624 u109 109) u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1384,Z5502,Z1384,Z1384⟩,⟨(R u57 Z2512 57),Z6932,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3498,Z7778,Z3498,Z3498⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z5036 u78 78) u112 112),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5673 u107 107) u112 112),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2674,(R Z7134 u28 28),Z2674,Z2674⟩,Z3718⟩,⟨⟨(R u1 Z817 1),(R (R Z5136 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u40 Z1830 40),(R (R Z5822 u109 109) u112 112),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R (R u56 Z2900 56) u64 64),Z7342,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,Z3966⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4344 u112 112),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1171 71),(R (R Z5385 u90 90) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2196,(R Z6841 u28 28),Z2196,Z2196⟩,⟨Z3327,Z7634,Z3327,Z3327⟩⟩,⟨⟨(R u71 Z365 71),Z4688,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1458,(R Z5537 u102 102),Z1458,Z1458⟩,⟨Z2586,Z6964,Z2586,Z2586⟩,⟨Z3547,Z7827,Z3547,Z3547⟩⟩,⟨⟨Z615,(R (R (R Z5073 u20 20) u84 84) u90 90),Z615,Z615⟩,⟨(R u65 Z1694 65),Z5703,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2735,Z7195,Z2735,Z2735⟩,Z3760⟩,⟨⟨(R Z887 u20 20),(R (R (R Z5166 u20 20) u84 84) u109 109),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1860,Z5864,Z1860,Z1860⟩,⟨(R u121 Z2962 121),Z7443,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4092 u78 78) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4108 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z913 u84 84),(R (R (R Z5172 u20 20) u84 84) u112 112),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1869 u104 104),Z6041,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7451 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u76 Z185 76),Z4356,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u56 Z1197 56),(R (R Z5402 u90 90) u112 112),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2210,Z6850,Z2210,Z2210⟩,⟨Z3351,(R Z7650 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z389 1),Z4716,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1471 u30 30),(R Z5558 u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2607 u118 118) u122 122),Z6983,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3566,Z7837,Z3566,Z3566⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u65 Z1703 65),(R (R Z5720 u102 102) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2757,(R Z7217 u28 28),Z2757,Z2757⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z4148 u20 20) u84 84) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,(R Z5215 u112 112),Z1023,Z1023⟩,⟨(R u40 Z1928 40),Z6717,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u121 Z3057 121),Z7484,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z267,Z4467,Z267,Z267⟩,⟨(R u121 Z1276 121),Z5439,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2316 u46 46),Z6884,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3390,Z7728,Z3390,Z3390⟩⟩,⟨⟨Z446,(R (R Z4946 u78 78) u90 90),Z446,Z446⟩,⟨Z1560,(R Z5603 u102 102),Z1560,Z1560⟩,⟨Z2640,Z7036,Z2640,Z2640⟩,Z3615⟩,⟨⟨(R u7 Z716 7),(R (R Z5098 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1761 u102 102),(R Z5741 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u62 Z2789 62),Z7257,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3839⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4191 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1074,(R Z5280 u107 107),Z1074,Z1074⟩,⟨(R u71 Z2019 71),Z6764,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7528 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4595 u107 107) u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1365 u28 28),(R Z5480 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u112 112),Z6906,(R (R (R Z2450 u107 107) u109 109) u112 112),(R (R (R Z2450 u107 107) u109 109) u112 112)⟩,⟨Z3454,(R Z7753 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R Z545 u107 107),(R Z4996 u78 78),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1598,Z5646,Z1598,Z1598⟩,⟨Z2660,(R Z7072 u28 28),Z2660,Z2660⟩,Z3661⟩,⟨⟨Z758,(R (R (R Z5120 u20 20) u84 84) u112 112),Z758,Z758⟩,⟨(R u40 Z1819 40),(R (R Z5800 u107 107) u112 112),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R Z2875 u120 120),Z7299,(R Z2875 u120 120),(R Z2875 u120 120)⟩,Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4279 u90 90) u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5341 u90 90) u102 102),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u110 (R u106 Z2163 106) 110),Z6810,(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7598,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4644 u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1389,(R Z5514 u112 112),Z1389,Z1389⟩,⟨(R u121 Z2542 121),Z6937,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3506,Z7792,Z3506,Z3506⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z5058 u20 20) u84 84),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5680 u109 109) u112 112),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2694,Z7149,Z2694,Z2694⟩,Z3732⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5144 u20 20) u84 84) u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u40 Z1836 40),(R Z5838 u112 112),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u57 Z2941 57),Z7382,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4060 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4123 u20 20) u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z917,(R (R (R Z5177 u20 20) u84 84) u112 112),Z917,Z917⟩,⟨Z1876,Z6357,Z1876,Z1876⟩,⟨(R u57 Z3021 57),Z7458,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4380 u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1222,(R Z5422 u107 107),Z1222,Z1222⟩,⟨Z2248,Z6860,Z2248,Z2248⟩,⟨Z3357,(R Z7689 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4907 u20 20) u78 78) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1485,(R Z5571 u112 112),Z1485,Z1485⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z6993 u28 28),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3574,Z7850,Z3574,Z3574⟩⟩,⟨⟨Z654,(R (R (R Z5083 u20 20) u84 84) u90 90),Z654,Z654⟩,⟨Z1718,(R (R (R Z5725 u102 102) u109 109) u112 112),Z1718,Z1718⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7238 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4160 u20 20) u84 84) u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1044 u23 23),Z5234,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z6722,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R Z3092 u64 64),(R Z7491 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z271,Z4500,Z271,Z271⟩,⟨(R Z1282 u90 90),Z5449,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2321,Z6888,Z2321,Z2321⟩,⟨Z3422,(R Z7738 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z493,(R (R Z4958 u78 78) u109 109),Z493,Z493⟩,⟨(R Z1574 u23 23),(R Z5619 u107 107),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2645,Z7054,Z2645,Z2645⟩,Z3620⟩,⟨⟨(R u7 Z723 7),(R (R Z5103 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1788,(R Z5748 u102 102),Z1788,Z1788⟩,⟨(R u56 Z2826 56),Z7264,(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4212 u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1079,(R Z5294 u112 112),Z1079,Z1079⟩,⟨(R u40 Z2041 40),Z6770,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7571,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4607 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1373,(R Z5487 u109 109),Z1373,Z1373⟩,⟨(R u40 Z2459 40),Z6920,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3470,(R Z7765 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z5007 u78 78) u102 102),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1603,(R (R Z5656 u102 102) u112 112),Z1603,Z1603⟩,⟨Z2664,Z7078,Z2664,Z2664⟩,Z3668⟩,⟨⟨(R Z783 u12 12),(R (R (R Z5127 u20 20) u84 84) u102 102),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u40 Z1823 40),(R Z5806 u107 107),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u56 (R u40 Z2884 40) 56),Z7308,(R u56 (R u40 Z2884 40) 56),(R u56 (R u40 Z2884 40) 56)⟩,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4311 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R (R Z5364 u90 90) u102 102) u107 107),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u110 (R u106 Z2173 106) 110),Z6817,(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨Z3318,Z7615,Z3318,Z3318⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z4655 u112 112),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1393,(R Z5525 u112 112),Z1393,Z1393⟩,⟨(R u121 Z2550 121),Z6943,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3524,Z7800,Z3524,Z3524⟩⟩,⟨⟨(R u76 Z594 76),(R (R (R Z5062 u20 20) u84 84) u102 102),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5688 u112 112),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7169,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3738⟩,⟨⟨(R u65 Z854 65),(R (R (R (R Z5158 u20 20) u84 84) u107 107) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1847,(R Z5846 u112 112),Z1847,Z1847⟩,⟨(R u57 Z2946 57),Z7405,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4071 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4131 u20 20) u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z943 u23 23),(R (R Z5182 u20 20) u84 84),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1895,(R Z6411 u28 28),Z1895,Z1895⟩,⟨(R u57 Z3031 57),Z7468,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4416,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5426,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2267 u12 12),Z6866,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3375,Z7701,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z4912 u20 20) u78 78) u84 84) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5587 u102 102),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2623,(R Z6998 u28 28),Z2623,Z2623⟩,Z3596⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5088 u20 20) u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1736 u42 42),(R (R Z5731 u102 102) u109 109),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2771 u125 125),Z7244,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4167 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1053,(R (R Z5260 u102 102) u109 109),Z1053,Z1053⟩,⟨(R u7 Z1990 7),Z6733,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3106,Z7513,Z3106,Z3106⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4532 u102 102),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R Z1312 u28 28),(R (R Z5457 u102 102) u112 112),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2405,Z6892,Z2405,Z2405⟩,⟨Z3428,(R Z7742 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4968 u78 78) u102 102),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1580,(R Z5624 u107 107),Z1580,Z1580⟩,⟨Z2649,Z7059,Z2649,Z2649⟩,Z3637⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5108 u20 20) u84 84) u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1792,(R (R Z5790 u107 107) u109 109),Z1792,Z1792⟩,⟨Z2862,Z7289,Z2862,Z2862⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4232,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1088,(R (R Z5318 u90 90) u107 107),Z1088,Z1088⟩,⟨(R u56 (R u40 Z2046 40) 56),Z6793,(R u56 (R u40 Z2046 40) 56),(R u56 (R u40 Z2046 40) 56)⟩,⟨(R Z3233 u64 64),(R Z7588 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4619 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1378,(R Z5493 u112 112),Z1378,Z1378⟩,⟨(R (R Z2477 u46 46) u64 64),Z6924,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3488,Z7769,Z3488,Z3488⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z5024 u78 78) u107 107),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1614,(R Z5661 u102 102),Z1614,Z1614⟩,⟨Z2668,Z7121,Z2668,Z2668⟩,Z3691⟩,⟨⟨(R (R Z808 u78 78) u112 112),(R (R Z5132 u20 20) u84 84),(R (R Z808 u78 78) u112 112),(R (R Z808 u78 78) u112 112)⟩,⟨Z1827,(R (R Z5818 u109 109) u112 112),Z1827,Z1827⟩,⟨(R u56 Z2891 56),(R Z7322 u28 28),(R u56 Z2891 56),(R u56 Z2891 56)⟩,Z3885⟩⟩,⟨⟨⟨Z141,(R Z4336 u107 107),Z141,Z141⟩,⟨(R u71 Z1165 71),(R (R (R Z5382 u90 90) u107 107) u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R u106 Z2186 106) u122 122),Z6826,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3323,Z7628,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z361 71),(R Z4671 u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u76 Z1439 76),(R (R Z5534 u102 102) u109 109),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2576,Z6951,Z2576,Z2576⟩,⟨Z3531,Z7815,Z3531,Z3531⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z5068 u20 20) u84 84),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u1 Z1672 1),Z5696,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2719,Z7191,Z2719,Z2719⟩,Z3754⟩,⟨⟨Z873,(R (R (R Z5163 u20 20) u84 84) u107 107),Z873,Z873⟩,⟨Z1854,Z5853,Z1854,Z1854⟩,⟨(R u121 Z2956 121),Z7437,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4087 u78 78) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4139 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z966 u84 84),(R (R Z5188 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1921 u102 102) u109 109),Z6713,(R (R Z1921 u102 102) u109 109),(R (R Z1921 u102 102) u109 109)⟩,⟨(R u121 Z3045 121),Z7473,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z261,(R Z4443 u112 112),Z261,Z261⟩,⟨(R u57 Z1242 57),(R Z5434 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 (R u76 Z2284 76) 106),Z6878,(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨Z3384,Z7714,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4919 u20 20) u78 78) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1553,Z5596,Z1553,Z1553⟩,⟨Z2633,Z7020,Z2633,Z2633⟩,Z3610⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5093 u20 20) u84 84) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u106 Z1752 106),(R (R Z5736 u102 102) u112 112),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u62 Z2781 62),(R Z7253 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4176 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1067,(R Z5264 u102 102),Z1067,Z1067⟩,⟨(R u7 Z1996 7),Z6756,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3120 u122 122) u128 128),Z7519,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4547 u102 102),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1358,(R Z5463 u102 102),Z1358,Z1358⟩,⟨Z2426,Z6897,Z2426,Z2426⟩,⟨Z3445,(R Z7747 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u76 Z520 76),(R Z4990 u78 78),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1588,(R Z5633 u112 112),Z1588,Z1588⟩,⟨Z2656,Z7068,Z2656,Z2656⟩,Z3645⟩,⟨⟨(R u71 Z746 71),(R (R Z5114 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1815 u107 107),(R (R Z5795 u107 107) u109 109),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2869,Z7295,Z2869,Z2869⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4259 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1103,(R (R Z5331 u90 90) u107 107),Z1103,Z1103⟩,⟨(R u57 Z2095 57),Z6799,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3256,(R Z7593 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u71 Z333 71),(R Z4627 u109 109),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1385,Z5505,Z1385,Z1385⟩,⟨(R u57 Z2518 57),Z6933,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3500,Z7779,Z3500,Z3500⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z5041 u78 78) u112 112),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1637,(R Z5674 u107 107),Z1637,Z1637⟩,⟨(R u56 Z2677 56),(R Z7135 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3719⟩,⟨⟨(R u1 Z823 1),(R (R (R (R Z5139 u20 20) u84 84) u102 102) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u40 Z1831 40),(R Z5824 u109 109),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u57 Z2936 57),Z7346,(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R (R Z4052 u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4347,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u71 Z1172 71),(R (R Z5389 u90 90) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2198,(R Z6844 u28 28),Z2198,Z2198⟩,⟨Z3328,Z7636,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z366 71),Z4691,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1461,(R Z5538 u102 102),Z1461,Z1461⟩,⟨Z2589,Z6969,Z2589,Z2589⟩,⟨Z3548,Z7828,Z3548,Z3548⟩⟩,⟨⟨Z618,(R (R (R Z5074 u20 20) u84 84) u90 90),Z618,Z618⟩,⟨(R u65 Z1695 65),Z5704,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2738,Z7198,Z2738,Z2738⟩,Z3762⟩,⟨⟨Z897,(R (R (R Z5167 u20 20) u84 84) u109 109),Z897,Z897⟩,⟨Z1864,Z5868,Z1864,Z1864⟩,⟨(R u121 Z2963 121),(R Z7445 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4095 u78 78) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4115 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5173 u20 20) u84 84) u112 112),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1870 u104 104),Z6043,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z3018,Z7453,Z3018,Z3018⟩⟩,⟨⟨(R Z190 u84 84),Z4364,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u56 Z1202 56),(R Z5403 u90 90),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2212,Z6855,Z2212,Z2212⟩,⟨Z3352,Z7666,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4904 u20 20) u78 78) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1472 u30 30),(R (R Z5559 u109 109) u112 112),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2608 u118 118) u122 122),Z6984,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3568,Z7838,Z3568,Z3568⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R (R (R Z5080 u20 20) u84 84) u90 90) u109 109),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u65 Z1704 65),(R (R Z5721 u102 102) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2758,Z7227,Z2758,Z2758⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R (R Z4153 u20 20) u84 84) u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1028,Z5218,Z1028,Z1028⟩,⟨Z1931,Z6718,Z1931,Z1931⟩,⟨(R u121 Z3059 121),Z7485,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z268,(R Z4469 u102 102),Z268,Z268⟩,⟨(R u121 Z1277 121),(R Z5445 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2318 u46 46),Z6885,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3413,Z7729,Z3413,Z3413⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R Z4952 u78 78),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨Z1565,(R Z5604 u102 102),Z1565,Z1565⟩,⟨Z2642,Z7038,Z2642,Z2642⟩,Z3616⟩,⟨⟨(R u7 Z719 7),(R (R Z5100 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1765,(R Z5742 u102 102),Z1765,Z1765⟩,⟨(R u62 Z2790 62),Z7258,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3840⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4195,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1075,(R Z5284 u107 107),Z1075,Z1075⟩,⟨(R u71 Z2021 71),Z6765,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7529 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4596 u107 107) u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1369,(R (R Z5481 u109 109) u112 112),Z1369,Z1369⟩,⟨(R (R Z2451 u109 109) u112 112),Z6916,(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,⟨Z3456,(R Z7757 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u76 Z573 76),(R Z5000 u78 78),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1600,Z5652,Z1600,Z1600⟩,⟨Z2661,Z7073,Z2661,Z2661⟩,Z3663⟩,⟨⟨Z774,(R (R Z5121 u20 20) u84 84),Z774,Z774⟩,⟨Z1820,(R (R Z5801 u107 107) u112 112),Z1820,Z1820⟩,⟨(R Z2876 u120 120),Z7300,(R Z2876 u120 120),(R Z2876 u120 120)⟩,Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4283 u90 90) u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1125 u118 118),(R Z5346 u90 90),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u106 Z2164 106),Z6811,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7603,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z4647 u109 109),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1390,Z5515,Z1390,Z1390⟩,⟨(R u121 Z2544 121),Z6938,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3517,Z7793,Z3517,Z3517⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z5059 u20 20) u84 84),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5681 u109 109),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2695,Z7154,Z2695,Z2695⟩,Z3733⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5146 u20 20) u84 84) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u40 Z1837 40),(R Z5839 u112 112),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u57 Z2942 57),Z7400,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4063 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4124 u20 20) u84 84),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z938 u20 20) u23 23),(R (R Z5178 u20 20) u84 84),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨Z1879,(R Z6363 u28 28),Z1879,Z1879⟩,⟨(R u57 Z3022 57),Z7464,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4391 u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1229 u84 84),(R Z5423 u109 109),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2250,Z6861,Z2250,Z2250⟩,⟨Z3359,(R Z7693 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4908 u20 20) u78 78) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1487,Z5576,Z1487,Z1487⟩,⟨Z2613,(R Z6994 u28 28),Z2613,Z2613⟩,⟨Z3575,Z7851,Z3575,Z3575⟩⟩,⟨⟨Z657,(R (R (R Z5084 u20 20) u84 84) u90 90),Z657,Z657⟩,⟨Z1724,(R (R Z5726 u102 102) u109 109),Z1724,Z1724⟩,⟨(R (R Z2767 u118 118) u125 125),Z7239,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4162 u20 20) u84 84) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1046 u23 23),(R Z5247 u102 102),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z6724,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7502 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4523 u102 102) u109 109),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1296,Z5453,Z1296,Z1296⟩,⟨Z2401,Z6889,Z2401,Z2401⟩,⟨Z3424,(R Z7739 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z506,(R Z4962 u78 78),Z506,Z506⟩,⟨(R Z1577 u23 23),(R Z5620 u107 107),(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨Z2646,Z7055,Z2646,Z2646⟩,Z3632⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5104 u20 20) u84 84) u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1789,(R Z5749 u102 102),Z1789,Z1789⟩,⟨(R u56 Z2827 56),Z7271,(R u56 Z2827 56),(R u56 Z2827 56)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4223 u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1082,(R Z5297 u112 112),Z1082,Z1082⟩,⟨(R u56 (R u40 Z2042 40) 56),Z6772,(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨Z3211,Z7577,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z326 71),(R Z4608 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1375,(R Z5488 u112 112),Z1375,Z1375⟩,⟨Z2461,Z6921,Z2461,Z2461⟩,⟨Z3471,(R Z7766 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z5008 u78 78) u102 102),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1604,(R Z5657 u102 102),Z1604,Z1604⟩,⟨Z2665,(R Z7097 u28 28),Z2665,Z2665⟩,Z3670⟩,⟨⟨(R Z784 u12 12),(R (R (R Z5129 u20 20) u84 84) u107 107),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u40 Z1824 40),(R Z5810 u107 107),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u56 Z2885 56),Z7309,(R u56 Z2885 56),(R u56 Z2885 56)⟩,Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4315,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5366 u90 90) u102 102) u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u110 (R u106 Z2175 106) 110),Z6818,(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,⟨Z3319,Z7617,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z342 7),(R Z4659 u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u76 Z1426 76),Z5527,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u121 Z2551 121),Z6945,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3527,Z7802,Z3527,Z3527⟩⟩,⟨⟨(R u76 Z595 76),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1659,(R Z5689 u112 112),Z1659,Z1659⟩,⟨(R (R Z2715 u84 84) u120 120),Z7173,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3739⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1848,(R Z5848 u112 112),Z1848,Z1848⟩,⟨(R u57 Z2947 57),(R Z7413 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4076 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4132 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z958,(R (R Z5183 u20 20) u84 84),Z958,Z958⟩,⟨Z1897,(R Z6555 u28 28),Z1897,Z1897⟩,⟨(R u57 Z3032 57),Z7470,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4419,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5429,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R Z2268 u12 12) u42 42),Z6867,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3376,Z7705,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z4913 u20 20) u78 78) u84 84) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5589 u107 107),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2625,(R Z6999 u28 28),Z2625,Z2625⟩,Z3606⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5089 u20 20) u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u106 Z1740 106),(R (R Z5732 u102 102) u112 112),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z7245,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4168 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1054,(R (R Z5261 u102 102) u112 112),Z1054,Z1054⟩,⟨(R u7 Z1992 7),Z6748,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3117,Z7514,Z3117,Z3117⟩⟩,⟨⟨(R u7 Z304 7),(R Z4535 u102 102),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5458 u102 102),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2406,Z6893,Z2406,Z2406⟩,⟨Z3430,(R Z7744 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R Z517 u12 12),(R Z4973 u78 78),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1583,(R Z5626 u109 109),Z1583,Z1583⟩,⟨Z2651,Z7060,Z2651,Z2651⟩,Z3641⟩,⟨⟨(R u71 Z740 71),(R (R Z5109 u20 20) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1797,(R (R Z5791 u107 107) u109 109),Z1797,Z1797⟩,⟨Z2863,Z7291,Z2863,Z2863⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4240,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1098 u30 30),(R Z5322 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u56 (R u40 Z2047 40) 56),Z6794,(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨(R Z3234 u64 64),(R Z7589 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4620 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1379,Z5494,Z1379,Z1379⟩,⟨Z2507,Z6925,Z2507,Z2507⟩,⟨Z3489,Z7772,Z3489,Z3489⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z5028 u78 78) u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5662 u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2671 56),Z7124,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3696⟩,⟨⟨Z811,(R (R Z5133 u20 20) u84 84),Z811,Z811⟩,⟨Z1828,(R (R Z5819 u109 109) u112 112),Z1828,Z1828⟩,⟨(R u56 (R u40 Z2894 40) 56),Z7325,(R u56 (R u40 Z2894 40) 56),(R u56 (R u40 Z2894 40) 56)⟩,Z3886⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4339 u109 109),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u71 Z1167 71),(R (R (R Z5383 u90 90) u107 107) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2191,Z6830,Z2191,Z2191⟩,⟨Z3325,Z7630,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z362 71),(R Z4672 u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5535 u102 102) u112 112),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2581,Z6953,Z2581,Z2581⟩,⟨Z3545,Z7821,Z3545,Z3545⟩⟩,⟨⟨Z599,(R (R Z5071 u20 20) u84 84),Z599,Z599⟩,⟨(R u65 Z1689 65),Z5698,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2729,(R Z7192 u28 28),Z2729,Z2729⟩,Z3756⟩,⟨⟨Z882,(R (R (R Z5164 u20 20) u84 84) u107 107),Z882,Z882⟩,⟨Z1858,Z5856,Z1858,Z1858⟩,⟨(R u121 Z2957 121),Z7440,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4088 u78 78) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4140 u20 20) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z967 u84 84),(R (R Z5189 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1922 u102 102) u109 109),Z6714,(R (R Z1922 u102 102) u109 109),(R (R Z1922 u102 102) u109 109)⟩,⟨(R u121 Z3046 121),Z7475,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z263,Z4452,Z263,Z263⟩,⟨(R u57 Z1245 57),(R Z5436 u112 112),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u76 Z2288 76),Z6879,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3385,Z7715,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4920 u20 20) u78 78) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1554,Z5597,Z1554,Z1554⟩,⟨Z2634,Z7021,Z2634,Z2634⟩,Z3611⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5095 u20 20) u84 84) u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u106 Z1753 106),(R (R Z5737 u102 102) u112 112),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7254 u28 28),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4184 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1070,(R Z5267 u102 102),Z1070,Z1070⟩,⟨(R u7 Z1997 7),Z6758,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3121 u122 122),Z7520,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z4548 u102 102),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1359,(R (R Z5474 u107 107) u112 112),Z1359,Z1359⟩,⟨Z2427,Z6898,Z2427,Z2427⟩,⟨Z3446,(R Z7750 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4991 u78 78) u102 102),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1589,(R Z5636 u112 112),Z1589,Z1589⟩,⟨Z2657,Z7069,Z2657,Z2657⟩,Z3647⟩,⟨⟨(R u71 Z748 71),(R (R Z5115 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1816 u107 107),(R (R Z5796 u107 107) u112 112),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2872 u120 120),Z7296,(R Z2872 u120 120),(R Z2872 u120 120)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4263 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1105,(R (R Z5332 u90 90) u109 109),Z1105,Z1105⟩,⟨(R u57 Z2099 57),Z6806,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3257,(R Z7594 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z334,(R Z4635 u109 109),Z334,Z334⟩,⟨Z1386,Z5509,Z1386,Z1386⟩,⟨(R u121 Z2535 121),Z6934,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3501,Z7780,Z3501,Z3501⟩⟩,⟨⟨(R u76 Z587 76),(R Z5046 u78 78),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1638,(R Z5676 u107 107),Z1638,Z1638⟩,⟨(R u56 Z2678 56),Z7144,(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3722⟩,⟨⟨(R u65 Z840 65),(R (R (R (R Z5140 u20 20) u84 84) u102 102) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1833,(R Z5828 u109 109),Z1833,Z1833⟩,⟨(R u57 Z2938 57),Z7349,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4055 u78 78)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4348,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u71 Z1174 71),(R (R (R Z5390 u90 90) u109 109) u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2200,(R Z6845 u28 28),Z2200,Z2200⟩,⟨Z3333,Z7639,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z368 71),Z4696,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1464,(R Z5541 u102 102),Z1464,Z1464⟩,⟨Z2590,(R Z6972 u28 28),Z2590,Z2590⟩,⟨Z3550,Z7829,Z3550,Z3550⟩⟩,⟨⟨Z620,(R (R (R Z5075 u20 20) u84 84) u90 90),Z620,Z620⟩,⟨(R u65 Z1698 65),Z5707,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2740,Z7199,Z2740,Z2740⟩,Z3763⟩,⟨⟨Z909,(R (R (R Z5168 u20 20) u84 84) u109 109),Z909,Z909⟩,⟨(R Z1865 u104 104),Z5871,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7446 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R (R Z4096 u78 78) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4119 u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z915 u90 90),(R (R (R Z5174 u20 20) u84 84) u112 112),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1871,Z6245,Z1871,Z1871⟩,⟨(R u57 Z3019 57),Z7454,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z194,Z4376,Z194,Z194⟩,⟨(R (R Z1203 u20 20) u23 23),Z5419,(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨Z2242,Z6856,Z2242,Z2242⟩,⟨Z3353,Z7672,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R (R Z4905 u20 20) u78 78) u84 84) u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1473,(R Z5562 u109 109),Z1473,Z1473⟩,⟨(R Z2610 u122 122),Z6985,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3570,Z7842,Z3570,Z3570⟩⟩,⟨⟨(R Z651 u109 109),(R (R (R (R Z5081 u20 20) u84 84) u90 90) u112 112),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1706,(R (R Z5723 u102 102) u107 107),Z1706,Z1706⟩,⟨Z2761,(R Z7228 u28 28),Z2761,Z2761⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4155 u20 20) u84 84) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1032,(R Z5224 u102 102),Z1032,Z1032⟩,⟨(R u40 Z1937 40),Z6719,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R Z3069 u107 107),Z7486,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z269,(R Z4472 u102 102),Z269,Z269⟩,⟨(R u121 Z1279 121),(R Z5447 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2319 u46 46),Z6886,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3415,(R Z7734 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R Z4953 u78 78),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨Z1566,(R (R Z5617 u107 107) u109 109),Z1566,Z1566⟩,⟨Z2643,Z7042,Z2643,Z2643⟩,Z3618⟩,⟨⟨(R u7 Z720 7),(R (R Z5101 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1773,(R Z5743 u102 102),Z1773,Z1773⟩,⟨(R u62 Z2792 62),Z7261,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4196,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1076,(R (R Z5285 u109 109) u112 112),Z1076,Z1076⟩,⟨(R u71 Z2022 71),Z6766,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7564,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4599 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1370,(R Z5482 u109 109),Z1370,Z1370⟩,⟨(R (R Z2452 u107 107) u112 112),Z6918,(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,⟨Z3458,(R Z7763 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u76 Z574 76),(R (R (R Z5003 u78 78) u102 102) u107 107),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1601,(R (R Z5654 u102 102) u107 107),Z1601,Z1601⟩,⟨Z2662,Z7074,Z2662,Z2662⟩,Z3665⟩,⟨⟨(R Z779 u12 12),(R (R Z5122 u20 20) u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1821,(R Z5802 u107 107),Z1821,Z1821⟩,⟨Z2877,Z7303,Z2877,Z2877⟩,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4291 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5352 u90 90) u102 102),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u110 (R u106 Z2167 106) 110),Z6812,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨(R Z3263 u125 125),Z7604,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4648 u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1391,Z5516,Z1391,Z1391⟩,⟨(R u121 Z2547 121),Z6939,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3519,Z7796,Z3519,Z3519⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z5060 u20 20) u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5686 u109 109),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2700,Z7157,Z2700,Z2700⟩,Z3735⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5147 u20 20) u84 84) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1838,(R Z5842 u112 112),Z1838,Z1838⟩,⟨(R u57 Z2944 57),(R Z7401 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4064 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4127 u20 20) u84 84) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z940 u20 20) u23 23),(R (R Z5179 u20 20) u84 84),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨Z1893,Z6389,Z1893,Z1893⟩,⟨(R u57 Z3029 57),Z7465,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4399,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5424 u112 112),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2259,Z6863,Z2259,Z2259⟩,⟨Z3372,(R Z7695 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4909 u20 20) u78 78) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1490,Z5580,Z1490,Z1490⟩,⟨Z2619,(R Z6995 u28 28),Z2619,Z2619⟩,⟨Z3589,Z7852,Z3589,Z3589⟩⟩,⟨⟨Z663,(R (R (R Z5086 u20 20) u84 84) u90 90),Z663,Z663⟩,⟨(R Z1734 u42 42),(R (R Z5728 u102 102) u109 109),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7240,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4163 u20 20) u84 84) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1047 u23 23),Z5254,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z6731,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7503,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z4524 u102 102) u109 109),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5455 u102 102) u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2402,Z6890,Z2402,Z2402⟩,⟨Z3425,(R Z7740 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z512,(R Z4965 u78 78),Z512,Z512⟩,⟨(R Z1578 u23 23),(R Z5621 u107 107),(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨Z2647,Z7056,Z2647,Z2647⟩,Z3633⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5106 u20 20) u84 84) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1790,(R Z5752 u102 102),Z1790,Z1790⟩,⟨(R u56 Z2830 56),Z7274,(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4224 u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1083,Z5303,Z1083,Z1083⟩,⟨(R u56 (R u40 Z2044 40) 56),Z6778,(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨Z3231,(R Z7578 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z327 71),(R Z4615 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1376,(R Z5489 u112 112),Z1376,Z1376⟩,⟨(R u40 Z2463 40),(R Z6922 u28 28),(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3472,(R Z7767 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z5011 u78 78) u102 102),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1605,(R Z5658 u102 102),Z1605,Z1605⟩,⟨Z2666,Z7119,Z2666,Z2666⟩,Z3689⟩,⟨⟨(R u76 Z790 76),(R (R (R Z5130 u20 20) u84 84) u109 109),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u40 Z1825 40),(R Z5813 u107 107),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u56 (R u40 Z2888 40) 56),(R Z7310 u28 28),(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩,Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4328 u102 102),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5367 u90 90) u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u106 Z2177 106),Z6820,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3321,Z7621,Z3321,Z3321⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z4667 u112 112),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1427,Z5531,Z1427,Z1427⟩,⟨Z2560,(R Z6949 u28 28),Z2560,Z2560⟩,⟨Z3528,Z7812,Z3528,Z3528⟩⟩,⟨⟨(R u76 Z596 76),(R (R (R Z5066 u20 20) u84 84) u112 112),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u1 Z1663 1),(R Z5691 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7178 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3741⟩,⟨⟨Z859,(R (R (R Z5160 u20 20) u84 84) u107 107),Z859,Z859⟩,⟨Z1852,(R Z5849 u112 112),Z1852,Z1852⟩,⟨(R u57 Z2948 57),Z7421,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4079 u78 78) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4135 u20 20) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z961,(R (R Z5185 u20 20) u84 84),Z961,Z961⟩,⟨Z1909,Z6589,Z1909,Z1909⟩,⟨(R u57 Z3033 57),Z7471,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4427 u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1235,Z5431,Z1235,Z1235⟩,⟨(R u106 Z2282 106),Z6868,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3380,Z7708,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R (R Z4914 u20 20) u78 78) u84 84) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5591 u112 112),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2629,Z7012,Z2629,Z2629⟩,Z3608⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5090 u20 20) u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1741,(R (R Z5733 u102 102) u112 112),Z1741,Z1741⟩,⟨(R u62 Z2777 62),(R Z7248 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4172 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1056,(R Z5262 u102 102),Z1056,Z1056⟩,⟨(R u7 Z1993 7),Z6751,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3118 u122 122) u128 128),Z7516,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4539 u102 102),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1341,(R Z5459 u102 102),Z1341,Z1341⟩,⟨Z2407,Z6894,Z2407,Z2407⟩,⟨Z3441,(R Z7745 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R Z518 u12 12),(R Z4978 u78 78),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1585,(R Z5628 u109 109),Z1585,Z1585⟩,⟨Z2652,Z7061,Z2652,Z2652⟩,Z3642⟩,⟨⟨(R u71 Z742 71),(R (R Z5110 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1813 u107 107),(R (R Z5792 u107 107) u109 109),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2865,Z7293,Z2865,Z2865⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4248,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1100 u30 30),(R Z5326 u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u40 Z2052 40),Z6795,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z3254,(R Z7590 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4623 u109 109) u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1381,Z5498,Z1381,Z1381⟩,⟨(R u57 Z2509 57),Z6928,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3495,Z7775,Z3495,Z3495⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z5032 u78 78) u109 109),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5672 u107 107) u109 109),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2672 56),(R Z7129 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3716⟩,⟨⟨(R u1 Z814 1),(R (R Z5134 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u40 Z1829 40),(R (R Z5821 u109 109) u112 112),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u56 (R u40 Z2897 40) 56),(R Z7333 u28 28),(R u56 (R u40 Z2897 40) 56),(R u56 (R u40 Z2897 40) 56)⟩,(R (R Z3903 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4340 u109 109),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u71 Z1169 71),(R (R Z5384 u90 90) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2194,(R Z6840 u28 28),Z2194,Z2194⟩,⟨Z3326,Z7631,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z363 71),Z4679,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1447,(R Z5536 u102 102),Z1447,Z1447⟩,⟨Z2582,(R Z6961 u28 28),Z2582,Z2582⟩,⟨Z3546,Z7822,Z3546,Z3546⟩⟩,⟨⟨Z609,(R (R Z5072 u20 20) u84 84),Z609,Z609⟩,⟨(R u65 Z1692 65),Z5701,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2731,Z7193,Z2731,Z2731⟩,Z3757⟩,⟨⟨Z884,(R (R (R (R Z5165 u20 20) u84 84) u109 109) u112 112),Z884,Z884⟩,⟨Z1859,Z5859,Z1859,Z1859⟩,⟨(R u121 Z2961 121),Z7441,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4091 u78 78) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4144 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z968 u84 84),(R (R Z5197 u90 90) u102 102),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1923 u109 109),Z6715,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u121 Z3048 121),Z7476,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z265,Z4463,Z265,Z265⟩,⟨(R u57 Z1248 57),Z5437,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2310,Z6881,Z2310,Z2310⟩,⟨Z3386,Z7717,Z3386,Z3386⟩⟩,⟨⟨Z436,(R (R (R Z4941 u78 78) u90 90) u102 102),Z436,Z436⟩,⟨Z1557,(R (R Z5599 u102 102) u107 107),Z1557,Z1557⟩,⟨Z2635,Z7031,Z2635,Z2635⟩,Z3613⟩,⟨⟨(R u7 Z713 7),(R (R Z5096 u20 20) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1754,(R Z5738 u102 102),Z1754,Z1754⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7255 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4187 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1072,(R (R Z5278 u107 107) u112 112),Z1072,Z1072⟩,⟨(R u71 Z2016 71),Z6760,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3123 u122 122) u128 128),Z7521,(R (R Z3123 u122 122) u128 128),(R (R Z3123 u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4551 u102 102),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1363 u28 28),(R Z5475 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u112 112),Z6899,(R (R (R Z2448 u107 107) u109 109) u112 112),(R (R (R Z2448 u107 107) u109 109) u112 112)⟩,⟨Z3451,(R Z7751 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4993 u78 78) u107 107),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1592,(R Z5637 u112 112),Z1592,Z1592⟩,⟨Z2658,Z7070,Z2658,Z2658⟩,Z3649⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5116 u20 20) u84 84) u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1817 u107 107),(R (R Z5797 u107 107) u112 112),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2873 u120 120),(R Z7297 u28 28),(R Z2873 u120 120),(R Z2873 u120 120)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4267 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,(R (R Z5333 u90 90) u112 112),Z1108,Z1108⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6808 u28 28),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7595 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4636 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1387,(R Z5510 u102 102),Z1387,Z1387⟩,⟨(R u121 Z2538 121),Z6935,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3503,Z7781,Z3503,Z3503⟩⟩,⟨⟨(R u76 Z588 76),(R Z5050 u78 78),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1640,(R Z5678 u107 107),Z1640,Z1640⟩,⟨Z2680,Z7145,Z2680,Z2680⟩,Z3725⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z5141 u20 20) u84 84) u102 102) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1834,(R Z5831 u109 109),Z1834,Z1834⟩,⟨(R u57 Z2939 57),(R Z7359 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4056 u78 78)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4352,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u71 Z1175 71),(R (R Z5396 u90 90) u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2206,(R Z6846 u28 28),Z2206,Z2206⟩,⟨Z3335,(R Z7646 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R Z386 u104 104),Z4704,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R Z1469 u30 30),(R Z5553 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2596,Z6973,Z2596,Z2596⟩,⟨Z3563,Z7830,Z3563,Z3563⟩⟩,⟨⟨Z621,(R (R (R Z5076 u20 20) u84 84) u90 90),Z621,Z621⟩,⟨(R u65 Z1700 65),(R (R (R Z5718 u102 102) u107 107) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2741,Z7200,Z2741,Z2741⟩,Z3775⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5170 u20 20) u84 84) u109 109),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1866 u104 104),Z6029,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7449 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4100 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28615 ok28615)
