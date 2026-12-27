import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s30264 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473785) (lf 57349) (lf 57349)) (node (lf 8265006124671490523280) (lf 918817893981454360) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 8412670170696942895236) (lf 7114014772) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1071984270166999238) (lf 8781316788803793485836) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 95118293049477) (lf 94561490010123) (lf 95118293049477) (lf 95118293049477)) (node (lf 90068884532267569981440010) (lf 954848888547131420) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1062963875027697860) (lf 7822338321638029361206) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1859795) (lf 7010483408616565243930) (lf 1859795) (lf 1859795))) (node (node (lf 117108257235091) (lf 954868679756480523) (lf 117108257235091) (lf 117108257235091)) (node (lf 97318457409680) (lf 126450682724392) (lf 97318457409680) (lf 97318457409680)) (node (lf 1728711) (lf 8043735284817523802176) (lf 1728711) (lf 1728711)) (node (lf 3277077) (lf 1044949475108126800) (lf 3277077) (lf 3277077))) (node (node (lf 88521223397525) (lf 864774695634141208) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953575599) (lf 1008900880973856812) (lf 12953575599) (lf 12953575599)) (node (lf 1843423) (lf 9150566961834990714964) (lf 1843423) (lf 1843423)) (lf 3522881))) (node (node (node (lf 1597587) (lf 83566776221703) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 9150611964845915668504) (lf 1351717) (lf 1351717)) (node (lf 1477237857751474244) (lf 109958276907060) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 66527500738601) (lf 828752500785184780) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1302667) (lf 100064886702132) (lf 1302667) (lf 1302667)) (node (lf 130304007577771) (lf 8265042150715703230492) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027448523) (lf 9150593966940080570422) (lf 14027448523) (lf 14027448523)) (node (lf 16712016057) (lf 6494019613846566944800) (lf 16712016057) (lf 16712016057))) (node (node (lf 100615582834835) (lf 1117004865827602443) (lf 100615582834835) (lf 100615582834835)) (node (lf 11437512784544503578662) (lf 125351036928040) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1843353) (lf 1116998268758081600) (lf 1843353) (lf 1843353)) (lf 3244321)) (node (node (lf 2080595991) (lf 8412490000317058220056) (lf 2080595991) (lf 2080595991)) (node (lf 106115557171377) (lf 7822284272944942678060) (lf 106115557171377) (lf 106115557171377)) (node (lf 123710025113761) (lf 9150621008329054142554) (lf 123710025113761) (lf 123710025113761)) (lf 3342667))) (node (node (node (lf 11074183301) (lf 900805692213133323) (lf 11074183301) (lf 11074183301)) (node (lf 125355399856260) (lf 6715389547731715719196) (lf 125355399856260) (lf 125355399856260)) (node (lf 15638077641) (lf 1026940568519524404) (lf 15638077641) (lf 15638077641)) (node (lf 1630363545428901930) (lf 5903633724897170210836) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 11879456909) (lf 136347495333899) (lf 11879456909) (lf 11879456909)) (node (lf 4228259887) (lf 954848890023739420) (lf 4228259887) (lf 4228259887)) (node (lf 101553310987325458780586000) (lf 981896874993221690) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2105569) (lf 8560054952304818077732) (lf 2105569) (lf 2105569))) (node (node (lf 10805780629) (lf 1035951066443415563) (lf 10805780629) (lf 10805780629)) (node (lf 855784546461073558) (lf 1117002666804314152) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6107586587) (lf 981894677043822664) (lf 6107586587) (lf 6107586587)) (lf 3260715)) (node (node (lf 1318945) (lf 7084369463003828371480) (lf 1318945) (lf 1318945)) (node (lf 5033746499) (lf 8043735273822407524396) (lf 5033746499) (lf 5033746499)) (node (lf 55531981545509) (lf 1103509462121775126) (lf 55531981545509) (lf 55531981545509)) (lf 3244383))) (node (node (node (lf 352267) (lf 94560953106443) (lf 352267) (lf 352267)) (node (lf 126456052375714) (lf 954848888547082268) (lf 126456052375714) (lf 126456052375714)) (node (lf 5436448843) (lf 1008906378532044854) (lf 5436448843) (lf 5436448843)) (node (lf 7047094321) (lf 1044936278552674324) (lf 7047094321) (lf 7047094321))) (node (node (lf 14161191059) (lf 1116992772475125814) (lf 14161191059) (lf 14161191059)) (node (lf 16040452263) (lf 900814488306286632) (lf 16040452263) (lf 16040452263)) (node (lf 14295916739) (lf 123152416636986) (lf 14295916739) (lf 14295916739)) (node (lf 3383707) (lf 7231916403891613597738) (lf 3383707) (lf 3383707))) (node (node (lf 120407060603027) (lf 702645108243398680) (lf 120407060603027) (lf 120407060603027)) (node (lf 11584834533905444192282) (lf 1117012562409111592) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 794709) (lf 9150539935839179931724) (lf 794709) (lf 794709)) (lf 3408183)) (node (node (lf 106113677910169) (lf 7379562404179991855128) (lf 106113677910169) (lf 106113677910169)) (node (lf 117111478853827) (lf 9150620983040286703660) (lf 117111478853827) (lf 117111478853827)) (node (lf 1892455) (lf 1103512766159634536) (lf 1892455) (lf 1892455)) (lf 3457387)))) (node (node (node (node (lf 286739) (lf 3219847) (lf 286739) (lf 286739)) (node (lf 2886000675) (lf 8412670144302153367576) (lf 2886000675) (lf 2886000675)) (node (lf 12027736542807803314182) (lf 954868679756480564) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1071983720075411622) (lf 6051225687487578062860) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 6346382602072256233604) (lf 94567328596012) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 95668988559498) (lf 1116978477548388380) (lf 95668988559498) (lf 95668988559498)) (node (lf 1062963875027648652) (lf 8043735279319965663286) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2040053) (lf 6493992588950267789338) (lf 2040053) (lf 2040053))) (node (node (lf 117108525670533) (lf 1116998268757737483) (lf 117108525670533) (lf 117108525670533)) (node (lf 3691421747) (lf 864791188308672552) (lf 3691421747) (lf 3691421747)) (node (lf 1630359) (lf 954868681233039424) (lf 1630359) (lf 1630359)) (lf 3277079)) (node (node (lf 88521223348365) (lf 1008889885857480728) (lf 88521223348365) (lf 88521223348365)) (node (lf 864796144030826654) (lf 7527091331768779194412) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1827035) (lf 9150593983432754987092) (lf 1827035) (lf 1827035)) (lf 3227973))) (node (node (node (lf 1409392645) (lf 1008889888743620632) (lf 1409392645) (lf 1409392645)) (node (lf 29140078370853) (lf 85765396955164) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027399367) (lf 1008918473160097844) (lf 14027399367) (lf 14027399367)) (node (lf 7047028777) (lf 828753600296828940) (lf 7047028777) (lf 7047028777))) (node (node (lf 1695903) (lf 109960491499572) (lf 1695903) (lf 1695903)) (node (lf 130304007577741) (lf 9150485866255372320796) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893198023) (lf 1116992771199942710) (lf 13893198023) (lf 13893198023)) (node (lf 2105533) (lf 8781442900588476366880) (lf 2105533) (lf 2105533))) (node (node (lf 819742003801809042) (lf 1008922874092453972) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 101717107957927) (lf 954868679756480552) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101239497) (lf 8412634141893413404744) (lf 15101239497) (lf 15101239497)) (lf 3260709)) (node (node (lf 6375596055) (lf 83566776451096) (lf 6375596055) (lf 6375596055)) (node (lf 141300197695665) (lf 864785693569187884) (lf 141300197695665) (lf 141300197695665)) (node (lf 1153045214564843680) (lf 9150612004428334268512) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3244369))) (node (node (node (lf 319495) (lf 954848892238331932) (lf 319495) (lf 319495)) (node (lf 56628003282983) (lf 7527046286976412385308) (lf 56628003282983) (lf 56628003282983)) (node (lf 99739700883462732043010058) (lf 1035951066443415604) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906480301) (lf 7010456383720266088468) (lf 15906480301) (lf 15906480301))) (node (node (lf 1712273) (lf 918834384642424843) (lf 1712273) (lf 1712273)) (node (lf 7449468971) (lf 9150566931048665137180) (lf 7449468971) (lf 7449468971)) (node (lf 123709085556881) (lf 981901273039798330) (lf 123709085556881) (lf 123709085556881)) (node (lf 3162371) (lf 1044936279626416164) (lf 3162371) (lf 3162371))) (node (node (lf 12416393365) (lf 1117015862219309152) (lf 12416393365) (lf 12416393365)) (node (lf 136902151184537) (lf 1026932871938015272) (lf 136902151184537) (lf 136902151184537)) (node (lf 122610245066907) (lf 9150593976835685220424) (lf 122610245066907) (lf 122610245066907)) (lf 3440941)) (node (node (lf 35736342732825) (lf 8412535036313332006936) (lf 35736342732825) (lf 35736342732825)) (node (lf 15235326147) (lf 954857686116761644) (lf 15235326147) (lf 15235326147)) (node (lf 1603336999258325028) (lf 1103496268921569316) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3490145))) (node (node (node (lf 1400971) (lf 109960491499560) (lf 1400971) (lf 1400971)) (node (lf 57727112241189) (lf 85769020932124) (lf 57727112241189) (lf 57727112241189)) (node (lf 5167996941) (lf 7822284278442500816950) (lf 5167996941) (lf 5167996941)) (node (lf 1657385142991847472) (lf 828747003898052630) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 12013756563) (lf 116553870163979) (lf 12013756563) (lf 12013756563)) (node (lf 3288719401) (lf 1026915279751708712) (lf 3288719401) (lf 3288719401)) (node (lf 1728659) (lf 136347495776314) (lf 1728659) (lf 1728659)) (node (lf 3260685) (lf 909828291207708714) (lf 3260685) (lf 3260685))) (node (node (lf 981871590655615114) (lf 7379400274593406222360) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 105565801250972) (lf 1117015860944044072) (lf 105565801250972) (lf 105565801250972)) (node (lf 696349) (lf 9150566957436944203852) (lf 696349) (lf 696349)) (lf 3440955)) (node (node (lf 123705863938201) (lf 8412580072309605793816) (lf 123705863938201) (lf 123705863938201)) (node (lf 125908377182403) (lf 918834384642424884) (lf 125908377182403) (lf 125908377182403)) (node (lf 108203214782563847118798918) (lf 6051198665889813790732) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3408241)))) (node (node (node (node (lf 1138821) (lf 702645106632753163) (lf 1138821) (lf 1138821)) (node (lf 12013838499) (lf 8412697165899917639704) (lf 12013838499) (lf 12013838499)) (node (lf 15503777987) (lf 1035933474257109044) (lf 15503777987) (lf 15503777987)) (node (lf 57731273498697) (lf 828747003226963980) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 385041) (lf 1008900880973791243) (lf 385041) (lf 385041)) (node (lf 24741897609229) (lf 8265006121918684200988) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376005711) (lf 9150539923744552026166) (lf 6376005711) (lf 6376005711)) (node (lf 8121147447) (lf 828755800259641370) (lf 8121147447) (lf 8121147447))) (node (node (lf 954848892909928580) (lf 109958276907019) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12282388627) (lf 1008906378532012072) (lf 12282388627) (lf 12282388627)) (node (lf 14966907031) (lf 981890278997311552) (lf 14966907031) (lf 14966907031)) (lf 3162395)) (node (node (lf 846764701413228684) (lf 1116976278524985368) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 175926223028256) (lf 819749697295401004) (lf 175926223028256) (lf 175926223028256)) (node (lf 1827023) (lf 9150621005030519259220) (lf 1827023) (lf 1827023)) (lf 3260743))) (node (node (node (lf 4630814725) (lf 774704900767711243) (lf 4630814725) (lf 4630814725)) (node (lf 29140078338053) (lf 900805692213231644) (lf 29140078338053) (lf 29140078338053)) (node (lf 15638012103) (lf 1117004865827602484) (lf 15638012103) (lf 15638012103)) (node (lf 1117020816129425608) (lf 8560054939110678544396) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 2214731789) (lf 119856096297012) (lf 2214731789) (lf 2214731789)) (node (lf 8707709976289488486564) (lf 8412634117704157593628) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040714439) (lf 1116998268757737530) (lf 16040714439) (lf 16040714439)) (node (lf 140753864851644) (lf 1044936279357980704) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 101715094462613) (lf 1117009263874179083) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107859607) (lf 105560230330408) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295834777) (lf 8265096218100487585864) (lf 14295834777) (lf 14295834777)) (lf 3309863)) (node (node (lf 12819112095) (lf 954846689523826712) (lf 12819112095) (lf 12819112095)) (node (lf 9445602264933595545776) (lf 8043681230626878980140) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7181492323) (lf 9150621013826612281444) (lf 7181492323) (lf 7181492323)) (lf 3391829))) (node (node (node (lf 10201727108) (lf 1008892087766876188) (lf 10201727108) (lf 10201727108)) (node (lf 88859811084653856798556166) (lf 8412490002516081475612) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410282221763) (lf 1117018059967332404) (lf 120410282221763) (lf 120410282221763)) (node (lf 7449960527) (lf 7010483405318030360596) (lf 7449960527) (lf 7449960527))) (node (node (lf 1204243) (lf 981884783653765174) (lf 1204243) (lf 1204243)) (node (lf 11879702699) (lf 9150593952646429409308) (lf 11879702699) (lf 11879702699)) (node (lf 941365585509941392) (lf 116555346772026) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3260675) (lf 882806693175001126) (lf 3260675) (lf 3260675))) (node (node (lf 1515673) (lf 1117018061242564708) (lf 1515673) (lf 1515673)) (node (lf 136351858475160) (lf 1026937269984591912) (lf 136351858475160) (lf 136351858475160)) (node (lf 122060489244826) (lf 1035937872572366920) (lf 122060489244826) (lf 122060489244826)) (lf 3244337)) (node (node (lf 53330676293657) (lf 900803493190123544) (lf 53330676293657) (lf 53330676293657)) (node (lf 8338874188302428700867) (lf 8486484153190006341676) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 125909316706469) (lf 1103509463463952426) (lf 125909316706469) (lf 125909316706469)) (lf 3424613))) (node (node (node (lf 80999653353768227677749252) (lf 119856096297000) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1333122667058085924) (lf 7379517370382741323804) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 114912724082885) (lf 864791191127326774) (lf 114912724082885) (lf 114912724082885)) (node (lf 974899) (lf 828753600967917590) (lf 974899) (lf 974899))) (node (node (lf 29139004465171) (lf 123154631229498) (lf 29139004465171) (lf 29139004465171)) (node (lf 4362477613) (lf 3892740136) (lf 4362477613) (lf 4362477613)) (node (lf 5704933445) (lf 8265042170506912530496) (lf 5704933445) (lf 5704933445)) (node (lf 3211535) (lf 8560226095687728234544) (lf 3211535) (lf 3211535))) (node (node (lf 18143888236565) (lf 8412417942723020161048) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356244511) (lf 136347495776296) (lf 35738356244511) (lf 35738356244511)) (node (lf 12913153249393756454942) (lf 9150593979034708475980) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3277119)) (node (node (lf 123705863905425) (lf 7822320290746845429784) (lf 123705863905425) (lf 123705863905425)) (node (lf 117111478853765) (lf 1026920777309929524) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108608643239) (lf 828743704692031500) (lf 128108608643239) (lf 128108608643239)) (lf 3539313)))) (node (node (node (node (lf 1204363) (lf 83566373568523) (lf 1204363) (lf 1204363)) (node (lf 15235080355) (lf 1008889886529028120) (lf 15235080355) (lf 15235080355)) (node (lf 57729259987013) (lf 954873077803057204) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121032805) (lf 828750301761896460) (lf 8121032805) (lf 8121032805))) (node (node (lf 1187979) (lf 94565113888779) (lf 1187979) (lf 1187979)) (node (lf 1351106279510458380) (lf 9150449837458353291292) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449731147) (lf 981884781439172662) (lf 7449731147) (lf 7449731147)) (node (lf 206716307161192) (lf 999900282681540634) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10256524826167014998022) (lf 1008918476045942860) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1387137825643986964) (lf 109955995090984) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 2040021) (lf 9150593972437638709312) (lf 2040021) (lf 2040021)) (lf 3293467)) (node (node (lf 2214846491) (lf 7084324427007554584600) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389089) (lf 1008900880973905964) (lf 106115691389089) (lf 106115691389089)) (node (lf 6510223393) (lf 1008926170412744794) (lf 6510223393) (lf 6510223393)) (lf 3457353))) (node (node (node (lf 1613957) (lf 819740903416971292) (lf 1613957) (lf 1613957)) (node (lf 125905692565667) (lf 1008892084880736284) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646789) (lf 1035944469373550644) (lf 1646789) (lf 1646789)) (node (lf 136355080077512) (lf 909828289194442764) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 5436088337) (lf 125353654517812) (lf 5436088337) (lf 5436088337)) (node (lf 8707709976289488437388) (lf 8043735265026314502172) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436448841) (lf 1008916274136809530) (lf 5436448841) (lf 5436448841)) (node (lf 17181687998) (lf 6272640672762163413028) (lf 17181687998) (lf 17181687998))) (node (node (lf 10805780631) (lf 119856096428122) (lf 10805780631) (lf 10805780631)) (node (lf 855785096552530086) (lf 981894675969933352) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 16711753881) (lf 9150539933640156676168) (lf 16711753881) (lf 16711753881)) (lf 3457321)) (node (node (lf 14966579355) (lf 1035911484024455192) (lf 14966579355) (lf 14966579355)) (node (lf 9445602263833815416992) (lf 7822338316140471222316) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15504007363) (lf 1103472078054785036) (lf 15504007363) (lf 15504007363)) (lf 3178845))) (node (node (node (lf 13423018128) (lf 85769020735499) (lf 13423018128) (lf 13423018128)) (node (lf 127005875298467) (lf 85765799706652) (lf 127005875298467) (lf 127005875298467)) (node (lf 981896882577490058) (lf 864791188308705334) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 131407076245678) (lf 6493992585651732906004) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1812127763) (lf 1026920777309929483) (lf 1812127763) (lf 1812127763)) (node (lf 11745452199) (lf 1116978477548781596) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 119853881704506) (lf 1728595) (lf 1728595)) (node (lf 3449251) (lf 999900283486847014) (lf 3449251) (lf 3449251))) (node (node (lf 85232590831888008332066826) (lf 1117019160754192486) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414164371814629418) (lf 1008926169741606952) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 794715) (lf 8265096220299510841420) (lf 794715) (lf 794715)) (lf 3473717)) (node (node (lf 87046201075363972919787536) (lf 1008889885857628184) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 55531042054213) (lf 8486511174787770613804) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074085041039229092) (lf 134704134553680) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3457383))) (node (node (node (lf 81000834017453136196747268) (lf 126453166161960) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 58826892337187) (lf 8264961085922410414108) (lf 58826892337187) (lf 58826892337187)) (node (lf 130306155323589) (lf 8265042165009354391606) (lf 130306155323589) (lf 130306155323589)) (node (lf 1666396739890462770) (lf 1044936278686892054) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 46732801187861) (lf 7114014731) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751783085) (lf 116553870114856) (lf 106114751783085) (lf 106114751783085)) (node (lf 117112149942421) (lf 7822338327135587500096) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326223) (lf 1044942878038360132) (lf 3326223) (lf 3326223))) (node (node (lf 18143888187405) (lf 774702701744554008) (lf 18143888187405) (lf 18143888187405)) (node (lf 11732417495893667069982) (lf 900814488306352172) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101321435) (lf 8265123246295321624660) (lf 15101321435) (lf 15101321435)) (lf 3408193)) (node (node (lf 8264866511433774596240) (lf 900803495471939608) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 125907840311429) (lf 112155286782004) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143526599) (lf 7453151215494289850380) (lf 131407143526599) (lf 131407143526599)) (lf 3375481))))) (node (node (node (node (node (lf 155659) (lf 3506553) (lf 155659) (lf 155659)) (node (lf 1335331) (lf 9150503878454858579992) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 136347495383092) (lf 1630279) (lf 1630279)) (node (lf 1071984270166999206) (lf 5682272791614206427148) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 112710479093893) (lf 819749693805658119) (lf 112710479093893) (lf 112710479093893)) (node (lf 783720904639398026) (lf 981870486714007580) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 936861435992506508) (lf 8043699250522946633782) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1859763) (lf 7674566195271317061658) (lf 1859763) (lf 1859763))) (node (node (lf 117108525670547) (lf 954868683447631936) (lf 117108525670547) (lf 117108525670547)) (node (lf 105564995960976) (lf 7113965608) (lf 105564995960976) (lf 105564995960976)) (node (lf 1728663) (lf 8265096213702441074752) (lf 1728663) (lf 1728663)) (node (lf 3162391) (lf 1044957171689521246) (lf 3162391) (lf 3162391))) (node (node (lf 88521223397517) (lf 918817891967893528) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953575583) (lf 1035922479140732972) (lf 12953575583) (lf 12953575583)) (node (lf 15101321423) (lf 8412724220483030745172) (lf 15101321423) (lf 15101321423)) (lf 3547567))) (node (node (node (lf 1597603) (lf 83566776221707) (lf 1597603) (lf 1597603)) (node (lf 55528088969251) (lf 9150620972045170425880) (lf 55528088969251) (lf 55528088969251)) (node (lf 13490512069) (lf 1117002666804314164) (lf 13490512069) (lf 13490512069)) (node (lf 57731139051561) (lf 7010501415318493364236) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1433739) (lf 9328607284) (lf 1433739) (lf 1433739)) (node (lf 130303739125901) (lf 8412616103305648078876) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027448519) (lf 8486529194683838267446) (lf 14027448519) (lf 14027448519)) (node (lf 1153058410180968632) (lf 828759099197227040) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 12282175639) (lf 1117004867103031372) (lf 12282175639) (lf 12282175639)) (node (lf 11437512784544503578646) (lf 7114014760) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2040009) (lf 7822338331533634011208) (lf 2040009) (lf 2040009)) (lf 3277089)) (node (node (lf 4228112411) (lf 774702705905336344) (lf 4228112411) (lf 4228112411)) (node (lf 106115557171361) (lf 8043645201829859950636) (lf 106115557171361) (lf 106115557171361)) (node (lf 17248821457) (lf 1117012562409242714) (lf 17248821457) (lf 17248821457)) (lf 3391821))) (node (node (node (lf 13221666949) (lf 918820090991050763) (lf 13221666949) (lf 13221666949)) (node (lf 1026915284114751620) (lf 774704901707366428) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1908937) (lf 119853881704500) (lf 1908937) (lf 1908937)) (node (lf 1630361895557480490) (lf 6125012668180596998164) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 14026940557) (lf 136348770959412) (lf 14026940557) (lf 14026940557)) (node (lf 7449485359) (lf 9150539909450900865052) (lf 7449485359) (lf 7449485359)) (node (lf 123709085573325) (lf 1008918473160097850) (lf 123709085573325) (lf 123709085573325)) (node (lf 2105537) (lf 828759099465662500) (lf 2105537) (lf 2105537))) (node (node (lf 10805780629) (lf 123152416636935) (lf 10805780629) (lf 10805780629)) (node (lf 106115288719513) (lf 954875276826345512) (lf 106115288719513) (lf 106115288719513)) (node (lf 6107521051) (lf 9150566955237920948296) (lf 6107521051) (lf 6107521051)) (lf 3309867)) (node (node (lf 35736342749209) (lf 7379517368183718068248) (lf 35736342749209) (lf 35736342749209)) (node (lf 13356277955) (lf 8265096202707324796972) (lf 13356277955) (lf 13356277955)) (node (lf 57731139018789) (lf 1103509462792863776) (lf 57731139018789) (lf 57731139018789)) (lf 3277151))) (node (node (node (lf 614411) (lf 9328558120) (lf 614411) (lf 614411)) (node (lf 126456052433063) (lf 981870486713958428) (lf 126456052433063) (lf 126456052433063)) (node (lf 44535388921869) (lf 1026920777309962294) (lf 44535388921869) (lf 44535388921869)) (node (lf 202317522337872) (lf 7674755343157132083220) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 10403111059) (lf 105557411708939) (lf 10403111059) (lf 10403111059)) (node (lf 16040583343) (lf 954857684640038952) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 1117015860944044090) (lf 14295916691) (lf 14295916691)) (node (lf 3178765) (lf 7453277332776530870314) (lf 3178765) (lf 3178765))) (node (node (lf 120407194820755) (lf 6715317487938654404632) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953559213) (lf 1026943867054456872) (lf 12953559213) (lf 12953559213)) (node (lf 794701) (lf 8265123241897275113548) (lf 794701) (lf 794701)) (lf 3522871)) (node (node (lf 123708011454623) (lf 7527136356769936703512) (lf 123708011454623) (lf 123708011454623)) (node (lf 125907571876035) (lf 1116987273641803820) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029942616135) (lf 5534689831825006821388) (lf 61029942616135) (lf 61029942616135)) (lf 3539307)))) (node (node (node (node (lf 548883) (lf 3416479) (lf 548883) (lf 548883)) (node (lf 3422871587) (lf 954846691000483864) (lf 3422871587) (lf 3422871587)) (node (lf 12027736546106405347334) (lf 981890277923356724) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1908841) (lf 6125012663782550487052) (lf 1908841) (lf 1908841))) (node (node (lf 7526974222789667537028) (lf 954857684640038923) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1417261) (lf 7379562406379015110684) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 8265096208204882935862) (lf 1695823) (lf 1695823)) (node (lf 2007269) (lf 828752501724708890) (lf 2007269) (lf 2007269))) (node (node (lf 702645114753925252) (lf 954873081494143048) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3959857203) (lf 900819985864507432) (lf 3959857203) (lf 3959857203)) (node (lf 14967005383) (lf 9150539929242110165056) (lf 14967005383) (lf 14967005383)) (lf 3293463)) (node (node (lf 103914654638221) (lf 1026904284635398168) (lf 103914654638221) (lf 103914654638221)) (node (lf 1581121) (lf 7822239236948668891180) (lf 1581121) (lf 1581121)) (node (lf 14967070879) (lf 8486529211176512684116) (lf 14967070879) (lf 14967070879)) (lf 3162439))) (node (node (node (lf 2483134469) (lf 1026904287253135384) (lf 2483134469) (lf 2483134469)) (node (lf 24741763391493) (lf 819740897712603164) (lf 24741763391493) (lf 24741763391493)) (node (lf 14027399367) (lf 1026932871938015284) (lf 14027399367) (lf 14027399367)) (node (lf 66527500509225) (lf 6494019602851450667020) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1695919) (lf 112159514787892) (lf 1695919) (lf 1695919)) (node (lf 103915460010125) (lf 7822338307344378200092) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972619) (lf 954868679756480570) (lf 14966972619) (lf 14966972619)) (node (lf 2007277) (lf 855785095008075808) (lf 2007277) (lf 2007277))) (node (node (lf 1253401) (lf 1035944469373550603) (lf 1253401) (lf 1253401)) (node (lf 101717107957911) (lf 981890277923356712) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711950549) (lf 8486421118188385828936) (lf 16711950549) (lf 16711950549)) (lf 3211559)) (node (node (lf 6375858207) (lf 864774695634239512) (lf 6375858207) (lf 6375858207)) (node (lf 141300197695649) (lf 9150449846254446313516) (lf 141300197695649) (lf 141300197695649)) (node (lf 1859683) (lf 1035951066711900256) (lf 1859683) (lf 1859683)) (lf 3260753))) (node (node (node (lf 581639) (lf 981870486713761803) (lf 581639) (lf 581639)) (node (lf 56628540153895) (lf 7822194192156302082076) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291179273090748661770) (lf 123152416636980) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130307430383788) (lf 7674539170375017906196) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 11879587985) (lf 954863182198259723) (lf 11879587985) (lf 11879587985)) (node (lf 4228243495) (lf 8412724189696705167388) (lf 4228243495) (lf 4228243495)) (node (lf 123709085524113) (lf 1008922871206674490) (lf 123709085524113) (lf 123709085524113)) (node (lf 3195139) (lf 828755801064947750) (lf 3195139) (lf 3195139))) (node (node (lf 12416458905) (lf 1035953265466703883) (lf 12416458905) (lf 12416458905)) (node (lf 105565532897432) (lf 1117004865827602472) (lf 105565532897432) (lf 105565532897432)) (node (lf 122610245001371) (lf 8486529204579442917448) (lf 122610245001371) (lf 122610245001371)) (lf 3457325)) (node (node (lf 53328528777241) (lf 8486322012608304431128) (lf 53328528777241) (lf 53328528777241)) (node (lf 13624729795) (lf 9150539918246993887276) (lf 13624729795) (lf 13624729795)) (node (lf 1603338648727093284) (lf 1103509463061299236) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3514795))) (node (node (node (lf 1663115) (lf 112159514787880) (lf 1663115) (lf 1663115)) (node (lf 57727649128487) (lf 1116978477548339228) (lf 57727649128487) (lf 57727649128487)) (node (lf 5436448837) (lf 8043645207327418089526) (lf 5436448837) (lf 5436448837)) (node (lf 202317119488048) (lf 8560009908611962896406) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 14161240211) (lf 116557561364538) (lf 14161240211) (lf 14161240211)) (node (lf 4362477615) (lf 94565113888808) (lf 4362477615) (lf 4362477615)) (node (lf 14698569923) (lf 7527172407557188288576) (lf 14698569923) (lf 14698569923)) (node (lf 3293453) (lf 1044936280029069354) (lf 3293453) (lf 3293453))) (node (node (lf 981870491076804746) (lf 7822122132363240767512) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1564735) (lf 1035953265466703912) (lf 1564735) (lf 1564735)) (node (lf 630813) (lf 8412724216084984234060) (lf 630813) (lf 630813)) (lf 3473723)) (node (node (lf 106113677893777) (lf 864774698452910104) (lf 106113677893777) (lf 106113677893777)) (node (lf 117111747322053) (lf 954863182198259764) (lf 117111747322053) (lf 117111747322053)) (node (lf 108203214782563847118798886) (lf 6124985642184786214924) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3441009)))) (node (node (node (node (lf 1204357) (lf 83565568262155) (lf 1204357) (lf 1204357)) (node (lf 15235063971) (lf 9150566928849641881624) (lf 15235063971) (lf 15235063971)) (node (lf 1035941177416278210) (lf 105560230330420) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 8121032807) (lf 7010456379322219577356) (lf 8121032807) (lf 8121032807))) (node (node (lf 385031) (lf 1008900883859898412) (lf 385031) (lf 385031)) (node (lf 26941055082509) (lf 8412580074508629049372) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747535) (lf 8265123229802647207990) (lf 7449747535) (lf 7449747535)) (node (lf 7986798647) (lf 8560054946807259938842) (lf 7986798647) (lf 7986798647))) (node (node (lf 954848893111279748) (lf 1117002668079775816) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 100067571941522) (lf 1026920777309929512) (lf 100067571941522) (lf 100067571941522)) (node (lf 122059885166742) (lf 9150566950839874437184) (lf 122059885166742) (lf 122059885166742)) (lf 3195163)) (node (node (lf 846763051944411276) (lf 774702702281457688) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 175926222913568) (lf 918828887084318764) (lf 175926222913568) (lf 175926222913568)) (node (lf 1826975) (lf 1117009263874359380) (lf 1826975) (lf 1826975)) (lf 3293511))) (node (node (node (lf 1155205) (lf 774704907143184412) (lf 1155205) (lf 1155205)) (node (lf 55528894341157) (lf 918820090991149084) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027399365) (lf 981901273039798324) (lf 14027399365) (lf 14027399365)) (node (lf 136355080093924) (lf 8560081960708442816524) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 3288473613) (lf 123151745187847) (lf 3288473613) (lf 3288473613)) (node (lf 8707655931444491223180) (lf 8486421093999130017820) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040845519) (lf 918844280247222330) (lf 16040845519) (lf 16040845519)) (node (lf 16040845503) (lf 8560226086891635212320) (lf 16040845503) (lf 16040845503))) (node (node (lf 10268893333) (lf 1117009265149542484) (lf 10268893333) (lf 10268893333)) (node (lf 105015642841239) (lf 1116998268757737512) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711852185) (lf 8412670170690432434248) (lf 16711852185) (lf 16711852185)) (lf 3326247)) (node (node (lf 14966595743) (lf 981868287690702872) (lf 14966595743) (lf 14966595743)) (node (lf 9445602264933595545760) (lf 8265042159511796252716) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15504023779) (lf 1117018059967381604) (lf 15504023779) (lf 15504023779)) (lf 3391835))) (node (node (node (lf 109961364504708) (lf 1026906483658555403) (lf 109961364504708) (lf 109961364504708)) (node (lf 88859811120685952419553286) (lf 774704904928591900) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8043708269824413548682) (lf 126450951569460) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449960495) (lf 7453205263087864905748) (lf 7449960495) (lf 7449960495))) (node (node (lf 1543675923) (lf 1008906378532012039) (lf 1543675923) (lf 1543675923)) (node (lf 11879702695) (lf 1026906484061798428) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229322190992) (lf 1117009263874179130) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3293443) (lf 891813892429758502) (lf 3293443) (lf 3293443))) (node (node (lf 1269787) (lf 126450951569419) (lf 1269787) (lf 1269787)) (node (lf 1116998273120780440) (lf 1035944469373550632) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 122060489179290) (lf 9150620998433449492552) (lf 122060489179290) (lf 122060489179290)) (lf 3375413)) (node (node (lf 87045020344130017658339344) (lf 918817891968040984) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1613893) (lf 981879283881033772) (lf 1613893) (lf 1613893)) (node (lf 128108474179749) (lf 134702523875376) (lf 128108474179749) (lf 128108474179749)) (lf 3457381))) (node (node (node (lf 81000833945388945089052676) (lf 123151745089547) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1333122667527872550) (lf 7527091322972686172188) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 130306155323595) (lf 7527172402059630149686) (lf 130306155323595) (lf 130306155323595)) (node (lf 811091) (lf 8560036930209727168534) (lf 811091) (lf 811091))) (node (node (lf 29139004497941) (lf 125351036928011) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362477609) (lf 105557411659816) (lf 4362477609) (lf 4362477609)) (node (lf 5704933397) (lf 8412616123096857378880) (lf 5704933397) (lf 5704933397)) (node (lf 3244303) (lf 909831590682116158) (lf 3244303) (lf 3244303))) (node (node (lf 18143888236557) (lf 8486204919017992585240) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356211759) (lf 819749693805723692) (lf 35738356211759) (lf 35738356211759)) (node (lf 12913153249393756454942) (lf 9150611993433217990732) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3309887)) (node (node (lf 123708011454617) (lf 8043681219631762702360) (lf 123708011454617) (lf 123708011454617)) (node (lf 125907571875973) (lf 100062672109620) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407277777095) (lf 7010429357724455305228) (lf 131407277777095) (lf 131407277777095)) (lf 3359091)))) (node (node (node (node (lf 1335435) (lf 83572212269080) (lf 1335435) (lf 1335435)) (node (lf 12013887651) (lf 9150593950447406153752) (lf 12013887651) (lf 12013887651)) (node (lf 57729796874311) (lf 981894675969933364) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258185) (lf 7010483400919983849484) (lf 7047258185) (lf 7047258185))) (node (node (lf 1302673) (lf 1116987273641295883) (lf 1302673) (lf 1302673)) (node (lf 1351104630041640972) (lf 7527172387765978988572) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6375989319) (lf 8412724203990356328502) (lf 6375989319) (lf 6375989319)) (node (lf 25233924214) (lf 1044936278955327514) (lf 25233924214) (lf 25233924214))) (node (node (lf 10256632912558071889926) (lf 1026932874555457612) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 169328347742228) (lf 116553870164008) (lf 169328347742228) (lf 169328347742228)) (node (lf 1745049) (lf 1026926275271098432) (lf 1745049) (lf 1745049)) (lf 3490077)) (node (node (lf 2214846487) (lf 7379472332187444281368) (lf 2214846487) (lf 2214846487)) (node (lf 106115691323553) (lf 1026915279751823404) (lf 106115691323553) (lf 106115691323553)) (node (lf 1585320401457250336) (lf 9150593986731289870426) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3162443))) (node (node (node (lf 10000375941) (lf 85765799510027) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565637) (lf 1026906483658653724) (lf 125905692565637) (lf 125905692565637)) (node (lf 15638012101) (lf 116555346772020) (lf 15638012101) (lf 15638012101)) (node (lf 61030076604459) (lf 936849886958714892) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5436219409) (lf 126450682724363) (lf 5436219409) (lf 5436219409)) (node (lf 1433647) (lf 8265096193911231774748) (lf 1433647) (lf 1433647)) (node (lf 6510223437) (lf 1026930672914726970) (lf 6510223437) (lf 6510223437)) (node (lf 140753462083774) (lf 828753601907441700) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 12416393367) (lf 1117012562409111563) (lf 12416393367) (lf 12416393367)) (node (lf 855785096552530070) (lf 1008916274136809512) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1117015867118911640) (lf 8265123239698251857992) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 3522857)) (node (node (lf 12819095703) (lf 83569997676568) (lf 12819095703) (lf 12819095703)) (node (lf 4765294659) (lf 8043699245025388494892) (lf 4765294659) (lf 4765294659)) (node (lf 15504007331) (lf 1103472078591655956) (lf 15504007331) (lf 15504007331)) (lf 3342685))) (node (node (node (lf 109961364504708) (lf 85771235967004) (lf 109961364504708) (lf 109961364504708)) (node (lf 127005875364007) (lf 864776894657495068) (lf 127005875364007) (lf 127005875364007)) (node (lf 981897982089117834) (lf 918834384642457654) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449944145) (lf 828753600833699860) (lf 7449944145) (lf 7449944145))) (node (node (lf 10134659219) (lf 1035927979182309430) (lf 10134659219) (lf 10134659219)) (node (lf 12819226795) (lf 94561490010152) (lf 12819226795) (lf 12819226795)) (node (lf 12470404363979179180050) (lf 1117012562409111610) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 3482023) (lf 1044936279760633894) (lf 3482023) (lf 3482023))) (node (node (lf 85232590957989897410068490) (lf 136347495776267) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414164371814629402) (lf 1026940568519524392) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 745557) (lf 8412670172889455689804) (lf 745557) (lf 745557)) (lf 3506485)) (node (node (lf 88521357631641) (lf 1026904284635545624) (lf 88521357631641) (lf 88521357631641)) (node (lf 55531042086981) (lf 1008900881645305900) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003056068993060733092) (lf 134705745166440) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3359083))) (node (node (node (lf 95118293082253) (lf 9329000488) (lf 95118293082253) (lf 95118293082253)) (node (lf 58827831877675) (lf 8412535038512355262492) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724033677) (lf 8412616117599299239990) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007267) (lf 6125039693076896153626) (lf 2007267) (lf 2007267))) (node (node (lf 83417800140907063963435012) (lf 9329000506) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 106114751766673) (lf 119852807651368) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295802005) (lf 8043699256020504772672) (lf 14295802005) (lf 14295802005)) (node (lf 3178773) (lf 1044943977549987910) (lf 3178773) (lf 3178773))) (node (node (lf 2214830101) (lf 83566373699608) (lf 2214830101) (lf 2214830101)) (node (lf 11732412989545260630046) (lf 918828887084269612) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123710025195727) (lf 8412697198885266473044) (lf 123710025195727) (lf 123710025195727)) (lf 3440961)) (node (node (lf 8265006124671624773784) (lf 9150485864056349065240) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 125908377182341) (lf 116553870164020) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407143526567) (lf 7674512144379207122956) (lf 131407143526567) (lf 131407143526567)) (lf 3408249))))) (node (node (node (node (node (lf 286731) (lf 3539321) (lf 286731) (lf 286731)) (node (lf 2617548835) (lf 8043735262827291246616) (lf 2617548835) (lf 2617548835)) (node (lf 12027628456416746422278) (lf 900825483422728244) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1044962122311188646) (lf 5903633720499123699724) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 112711552835717) (lf 819749693805658123) (lf 112711552835717) (lf 112711552835717)) (node (lf 95669055742090) (lf 1008892084880883740) (lf 95669055742090) (lf 95669055742090)) (node (lf 1062963875027697804) (lf 8265060179407863906358) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1728691) (lf 6125057707475405668378) (lf 1728691) (lf 1728691))) (node (node (lf 117108525703317) (lf 981890281211904064) (lf 117108525703317) (lf 117108525703317)) (node (lf 105564995944592) (lf 136347495333928) (lf 105564995944592) (lf 105564995944592)) (node (lf 1827015) (lf 8412670166292385923136) (lf 1827015) (lf 1827015)) (node (lf 3211543) (lf 1071984267011932264) (lf 3211543) (lf 3211543))) (node (node (lf 86322065875085) (lf 954846689523728408) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819292335) (lf 1116987273641361452) (lf 12819292335) (lf 12819292335)) (node (lf 15101321375) (lf 8486511196778003169364) (lf 15101321375) (lf 15101321375)) (lf 3178821))) (node (node (node (lf 873787397950750852) (lf 900803497686532120) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 29140078338083) (lf 1116976278525526040) (lf 29140078338083) (lf 29140078338083)) (node (lf 128106595147973) (lf 954875276826345524) (lf 128106595147973) (lf 128106595147973)) (node (lf 8121032777) (lf 8560027917512914272268) (lf 8121032777) (lf 8121032777))) (node (node (lf 1695883) (lf 105557411659787) (lf 1695883) (lf 1695883)) (node (lf 97318390243469) (lf 8486403079600620503068) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966989007) (lf 1026920777712959542) (lf 14966989007) (lf 14966989007)) (node (lf 2105589) (lf 7674638256163890004000) (lf 2105589) (lf 2105589))) (node (node (lf 12282159251) (lf 981901273039798283) (lf 12282159251) (lf 12282159251)) (node (lf 11437512780695877238806) (lf 900825483422728232) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1646745) (lf 8043699260418551283784) (lf 1646745) (lf 1646745)) (lf 3326241)) (node (node (lf 6375596059) (lf 9150359763266782461976) (lf 6375596059) (lf 6375596059)) (node (lf 106115557105825) (lf 8265006130714777223212) (lf 106115557105825) (lf 106115557105825)) (node (lf 15101206689) (lf 8486529217773582450784) (lf 15101206689) (lf 15101206689)) (lf 3178833))) (node (node (node (lf 13221798021) (lf 918820095219302428) (lf 13221798021) (lf 13221798021)) (node (lf 125355869642884) (lf 7084324429206577840156) (lf 125355869642884) (lf 125355869642884)) (node (lf 1663051) (lf 1117012562409111604) (lf 1663051) (lf 1663051)) (node (lf 15906676941) (lf 6272586620770541846548) (lf 15906676941) (lf 15906676941))) (node (node (lf 1319057) (lf 100059450884107) (lf 1319057) (lf 1319057)) (node (lf 3154468903) (lf 8265123215508996046876) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573321) (lf 1026932871938015290) (lf 123709085573321) (lf 123709085573321)) (node (lf 17249018049) (lf 7010555471708161441828) (lf 17249018049) (lf 17249018049))) (node (node (lf 12416393365) (lf 123152416636939) (lf 12416393365) (lf 12416393365)) (node (lf 136902151184567) (lf 981896874993221672) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232909840411) (lf 8412724213885960978504) (lf 52232909840411) (lf 52232909840411)) (lf 3375405)) (node (node (lf 53328528793625) (lf 8043600154838469885976) (lf 53328528793625) (lf 53328528793625)) (node (lf 13624713411) (lf 8412670155297269645356) (lf 13624713411) (lf 13624713411)) (node (lf 1603338648727339076) (lf 134702523777060) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3318163))) (node (node (node (lf 1155211) (lf 9328607272) (lf 1155211) (lf 1155211)) (node (lf 1035927981531652258) (lf 1008892084880834588) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5167996997) (lf 100062672142390) (lf 5167996997) (lf 5167996997)) (node (lf 202317522337840) (lf 5903651740395191353366) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 12013723795) (lf 105562444922938) (lf 12013723795) (lf 12013723795)) (node (lf 1450033) (lf 981879282806915112) (lf 1450033) (lf 1450033)) (node (lf 1794259) (lf 1117018059967332410) (lf 1794259) (lf 1794259)) (node (lf 3195149) (lf 7674638261661448142890) (lf 3195149) (lf 3195149))) (node (node (lf 711654513434574986) (lf 702645108646051864) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12953559197) (lf 1035951066443415592) (lf 12953559197) (lf 12953559197)) (node (lf 794653) (lf 8412697194487219961932) (lf 794653) (lf 794653)) (lf 3359035)) (node (node (lf 88521223381137) (lf 7822284261949826400280) (lf 88521223381137) (lf 88521223381137)) (node (lf 117111747289283) (lf 864791188308672564) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731273252903) (lf 5682263784414951669772) (lf 57731273252903) (lf 57731273252903)) (lf 3285391)))) (node (node (node (node (lf 548899) (lf 3383707) (lf 548899) (lf 548899)) (node (lf 11208532131) (lf 9150539907251877609496) (lf 11208532131) (lf 11208532131)) (node (lf 12027736546106338197510) (lf 1008911876090232884) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7047274597) (lf 6272586616372495335436) (lf 7047274597) (lf 7047274597))) (node (node (lf 7527046280383705464964) (lf 954857688331354156) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055131685) (lf 7822284264148849655836) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465227) (lf 8412670160794827784246) (lf 5436465227) (lf 5436465227)) (node (lf 2007253) (lf 828753601236353050) (lf 2007253) (lf 2007253))) (node (node (lf 954848893111279762) (lf 1008916277022687304) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 3959873587) (lf 918834384642424872) (lf 3959873587) (lf 3959873587)) (node (lf 14967005335) (lf 8265123235300205346880) (lf 14967005335) (lf 14967005335)) (lf 3326231)) (node (node (lf 720662262378037388) (lf 1035911484024356888) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738356162593) (lf 8043600165833586163756) (lf 35738356162593) (lf 35738356162593)) (node (lf 14967070927) (lf 1026937270387376212) (lf 14967070927) (lf 14967070927)) (lf 3211591))) (node (node (node (lf 4630618117) (lf 85764591550475) (lf 4630618117) (lf 4630618117)) (node (lf 55528357437477) (lf 85765799608348) (lf 55528357437477) (lf 55528357437477)) (node (lf 15638012103) (lf 1035940071326974004) (lf 15638012103) (lf 15638012103)) (node (lf 136904835916005) (lf 828755799320117260) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 927837191354318986) (lf 116553870114827) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 130303739076749) (lf 8043699236229295472668) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714443) (lf 981890277923356730) (lf 16040714443) (lf 16040714443)) (node (lf 2007229) (lf 909828290536620064) (lf 2007229) (lf 2007229))) (node (node (lf 18143619768341) (lf 116555346771979) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015777091751) (lf 1008911876090232872) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101239449) (lf 9150503904843137646664) (lf 15101239449) (lf 15101239449)) (lf 3227943)) (node (node (lf 10805829787) (lf 900803493190074392) (lf 10805829787) (lf 10805829787)) (node (lf 141300197630113) (lf 7527172396562072010796) (lf 141300197630113) (lf 141300197630113)) (node (lf 6913040483) (lf 9150621011627589025888) (lf 6913040483) (lf 6913040483)) (lf 3342673))) (node (node (node (lf 10268844165) (lf 981870490002604060) (lf 10268844165) (lf 10268844165)) (node (lf 56628540203047) (lf 8043555121041219354652) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291233317385788735498) (lf 1117015860944044084) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 6272613642368306118676) (lf 1957999) (lf 1957999))) (node (node (lf 14027071633) (lf 954863185889493046) (lf 14027071633) (lf 14027071633)) (node (lf 7449468967) (lf 8486511165991677591580) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229322191048) (lf 1026937269984591930) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3227907) (lf 828759099599880230) (lf 3227907) (lf 3227907))) (node (node (lf 1319065) (lf 125351439925259) (lf 1319065) (lf 1319065)) (node (lf 136352328261814) (lf 981901273039798312) (lf 136352328261814) (lf 136352328261814)) (node (lf 120410684874907) (lf 1026930673317609544) (lf 120410684874907) (lf 120410684874907)) (lf 3522861)) (node (node (lf 53330676293661) (lf 819738702179123224) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161600707) (lf 8265123224305089069100) (lf 14161600707) (lf 14161600707)) (node (lf 128108474425541) (lf 134702523793446) (lf 128108474425541) (lf 128108474425541)) (lf 3375461))) (node (node (node (lf 1155085) (lf 116553870016523) (lf 1155085) (lf 1155085)) (node (lf 57727649128485) (lf 819740897981153308) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535388872717) (lf 8265006136212335362102) (lf 44535388872717) (lf 44535388872717)) (node (lf 974947) (lf 6272631657866327261206) (lf 974947) (lf 974947))) (node (node (lf 7748434236364146507923) (lf 119852807700491) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416605737) (lf 1116987273641295912) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698569875) (lf 7822320312737077985344) (lf 14698569875) (lf 14698569875)) (node (lf 3326221) (lf 909828291610361904) (lf 3326221) (lf 3326221))) (node (node (lf 981871590588432522) (lf 8043483061248158040088) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 35738356244535) (lf 1117018059967332392) (lf 35738356244535) (lf 35738356244535)) (node (lf 12839366270349736509468) (lf 8486511192379956658252) (lf 12839366270349736509468) (lf 12839366270349736509468)) (lf 3522875)) (node (node (lf 123705863938193) (lf 9150449835259330035736) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907840344261) (lf 981884780365135924) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407277777123) (lf 6272559594774731063308) (lf 131407277777123) (lf 131407277777123)) (lf 3457393)))) (node (node (node (node (lf 1335429) (lf 774702701744422923) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 8412724187497681911832) (lf 11476983971) (lf 11476983971)) (node (lf 1646665) (lf 1116998268757737524) (lf 1646665) (lf 1646665)) (node (lf 7047274569) (lf 7674539165976971395084) (lf 7047274569) (lf 7047274569))) (node (node (lf 647215) (lf 1026915279751708683) (lf 647215) (lf 647215)) (node (lf 11068262641749675245580) (lf 8486367050803601473564) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5302214727) (lf 8412697182392592056374) (lf 5302214727) (lf 5302214727)) (node (lf 2039929) (lf 855785094605422618) (lf 2039929) (lf 2039929))) (node (node (lf 1237015) (lf 954875280517398604) (lf 1237015) (lf 1237015)) (node (lf 169328347856932) (lf 1035927976698888232) (lf 169328347856932) (lf 169328347856932)) (node (lf 1843413) (lf 8412724209487914467392) (lf 1843413) (lf 1843413)) (lf 3244315)) (node (node (lf 846764701413179532) (lf 6715389545532692463640) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115691421873) (lf 954857684640153644) (lf 106115691421873) (lf 106115691421873)) (node (lf 1843297) (lf 8412724223781565628506) (lf 1843297) (lf 1843297)) (lf 3342663))) (node (node (node (lf 1220741) (lf 85765396856843) (lf 1220741) (lf 1220741)) (node (lf 55528894275589) (lf 954848888546983964) (lf 55528894275589) (lf 55528894275589)) (node (lf 14027399365) (lf 1008922871206674484) (lf 14027399365) (lf 14027399365)) (node (lf 128108541542600) (lf 855785093665898508) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5435957261) (lf 123154631229492) (lf 5435957261) (lf 5435957261)) (node (lf 8707709976289488486540) (lf 918820093004709916) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1712209) (lf 954873077803057210) (lf 1712209) (lf 1712209)) (node (lf 17181819102) (lf 8781587015776552484896) (lf 17181819102) (lf 17181819102))) (node (node (lf 10805780631) (lf 1008926172627337306) (lf 10805780631) (lf 10805780631)) (node (lf 100617327796375) (lf 918844280247222312) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101141145) (lf 8486457146985404858440) (lf 15101141145) (lf 15101141145)) (lf 3408169)) (node (node (lf 10671579287) (lf 1008889885857579032) (lf 10671579287) (lf 10671579287)) (node (lf 9445602264933595480224) (lf 8412616112101741101100) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15369789635) (lf 1117019159479009382) (lf 15369789635) (lf 15369789635)) (lf 3440987))) (node (node (node (lf 13422952580) (lf 1026906486276390940) (lf 13422952580) (lf 13422952580)) (node (lf 88859811120685952352403462) (lf 9150359765465805717532) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 927853687049044106) (lf 1117019159478976564) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16040911055) (lf 7674566191972782178324) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812111379) (lf 1008906378532012043) (lf 1812111379) (lf 1812111379)) (node (lf 12819243183) (lf 9150611967044938924060) (lf 12819243183) (lf 12819243183)) (node (lf 1008921229322158224) (lf 1008926169741606970) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3318163) (lf 909828290939273254) (lf 3318163) (lf 3318163))) (node (node (lf 50031738724379) (lf 126453166194790) (lf 50031738724379) (lf 50031738724379)) (node (lf 136352328261784) (lf 116555346772008) (lf 136352328261784) (lf 136352328261784)) (node (lf 120410617757850) (lf 1117002666804592712) (lf 120410617757850) (lf 120410617757850)) (lf 3391797)) (node (node (lf 87046200935750735069642768) (lf 954846689523875864) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 46734412161093) (lf 9150566939844758159404) (lf 46734412161093) (lf 46734412161093)) (node (lf 130307497435301) (lf 134703329247300) (lf 130307497435301) (lf 130307497435301)) (lf 3539301))) (node (node (node (lf 81000834017446539126980612) (lf 125353654517800) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1333122667527872548) (lf 7822239228152575868956) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 114912724082829) (lf 7822320307239519846454) (lf 114912724082829) (lf 114912724082829)) (node (lf 811059) (lf 882806692101259286) (lf 811059) (lf 811059))) (node (node (lf 46731190542357) (lf 125353654517818) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362477585) (lf 109955995041832) (lf 4362477585) (lf 4362477585)) (node (lf 5704818709) (lf 900825485704495168) (lf 5704818709) (lf 5704818709)) (node (lf 3260687) (lf 1044939579503476798) (lf 3260687) (lf 3260687))) (node (node (lf 2214830107) (lf 702645111867277336) (lf 2214830107) (lf 2214830107)) (node (lf 35738356211743) (lf 94561892728876) (lf 35738356211743) (lf 35738356211743)) (node (lf 1576312652513787934) (lf 9150621000632472748108) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3350935)) (node (node (lf 123708011454609) (lf 8265042148516679974936) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377247941) (lf 1116992771199516724) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407277777063) (lf 7231790286609372577804) (lf 131407277777063) (lf 131407277777063)) (lf 3391859)))) (node (node (node (node (lf 1597579) (lf 819738698689216519) (lf 1597579) (lf 1597579)) (node (lf 15235113123) (lf 8486529178191163850776) (lf 15235113123) (lf 15235113123)) (node (lf 57729796874309) (lf 1008916274136809524) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258153) (lf 7453205258689818394636) (lf 7047258153) (lf 7047258153))) (node (node (lf 1433745) (lf 1116987274916986924) (lf 1433745) (lf 1433745)) (node (lf 1351106279510409228) (lf 7822320292945868685340) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449731143) (lf 8486511180285328752694) (lf 7449731143) (lf 7449731143)) (node (lf 25233924200) (lf 828752502127362080) (lf 25233924200) (lf 25233924200))) (node (node (lf 10256632915856673923078) (lf 1035940071326973963) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1499191) (lf 119852807700520) (lf 1499191) (lf 1499191)) (node (lf 1843401) (lf 9150611986836148224064) (lf 1843401) (lf 1843401)) (lf 3178785)) (node (node (lf 4228128799) (lf 8043555118842196099096) (lf 4228128799) (lf 4228128799)) (node (lf 141300197744817) (lf 94565114003500) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101321425) (lf 1026940568922259546) (lf 15101321425) (lf 15101321425)) (lf 3195211))) (node (node (node (lf 11074117765) (lf 85771235573788) (lf 11074117765) (lf 11074117765)) (node (lf 94569074278532) (lf 85769020833820) (lf 94569074278532) (lf 94569074278532)) (node (lf 15638077641) (lf 1117009263874179124) (lf 15638077641) (lf 15638077641)) (node (lf 1630363545429098570) (lf 1044936278015803404) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1187981) (lf 126453166161972) (lf 1187981) (lf 1187981)) (node (lf 3288719403) (lf 8412670146501176623132) (lf 3288719403) (lf 3288719403)) (node (lf 6510223433) (lf 1117002666804314170) (lf 6510223433) (lf 6510223433)) (node (lf 15973728446) (lf 6494019616045590200356) (lf 15973728446) (lf 15973728446))) (node (node (lf 1253527) (lf 1117012563684425818) (lf 1253527) (lf 1253527)) (node (lf 828762948696850582) (lf 1026930672914726952) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1794139) (lf 8412697192288196706376) (lf 1794139) (lf 1794139)) (lf 3195179)) (node (node (lf 14966579351) (lf 1116976278525083672) (lf 14966579351) (lf 14966579351)) (node (lf 5033730115) (lf 8265060173910305767468) (lf 5033730115) (lf 5033730115)) (node (lf 1035953273856082082) (lf 134702523645972) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3162463))) (node (node (node (lf 106507) (lf 1116978477548142603) (lf 106507) (lf 106507)) (node (lf 100067236438178) (lf 900805692213329948) (lf 100067236438178) (lf 100067236438178)) (node (lf 1679437) (lf 954863182198292534) (lf 1679437) (lf 1679437)) (node (lf 7449944113) (lf 6494019607249497178132) (lf 7449944113) (lf 7449944113))) (node (node (lf 10403094675) (lf 100062672109579) (lf 10403094675) (lf 10403094675)) (node (lf 16040452267) (lf 819749693805658152) (lf 16040452267) (lf 16040452267)) (node (lf 1745107) (lf 1026943867054456890) (lf 1745107) (lf 1745107)) (node (lf 3514795) (lf 1071957877524906022) (lf 3514795) (lf 3514795))) (node (node (lf 87421711769747) (lf 136348770959466) (lf 87421711769747) (lf 87421711769747)) (node (lf 1414164371814563866) (lf 1035947767908483112) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 745549) (lf 8486457149184428113996) (lf 745549) (lf 745549)) (lf 3522869)) (node (node (lf 106113677910173) (lf 83569997725720) (lf 106113677910173) (lf 106113677910173)) (node (lf 97926090784102505085681668) (lf 9150593961442522431532) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074083391570215076) (lf 1103509465611436106) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3391851))) (node (node (node (lf 112710479126669) (lf 136347495235595) (lf 112710479126669) (lf 112710479126669)) (node (lf 90067113590792198824411146) (lf 819740901202378780) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130306155323533) (lf 900819988146356278) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007251) (lf 6272613645666841002010) (lf 2007251) (lf 2007251))) (node (node (lf 83418980732527781374738436) (lf 136347495383051) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 864788446912544912) (lf 123151745187880) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1098995421161226388) (lf 8265060184905422045248) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3195157) (lf 936859785516154954) (lf 3195157) (lf 3195157))) (node (node (lf 2214830093) (lf 819738698689347608) (lf 2214830093) (lf 2214830093)) (node (lf 106115691372703) (lf 954857684640104492) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101321435) (lf 8486484175180238897236) (lf 15101321435) (lf 15101321435)) (lf 3473729)) (node (node (lf 8265006124671624773776) (lf 8265060162915189489688) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 7822338331541218279556) (lf 119852807700532) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 127008828350631) (lf 8191020978444014092300) (lf 127008828350631) (lf 127008828350631)) (lf 3424633))))) (node (node (node (node (node (lf 548875) (lf 3187075) (lf 548875) (lf 548875)) (node (lf 2885984291) (lf 8265096191712208519192) (lf 2885984291) (lf 2885984291)) (node (lf 98531217785703672605851654) (lf 918839882200645684) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071984270166769830) (lf 6272568601973985820684) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 112711552966797) (lf 94561892663307) (lf 112711552966797) (lf 112711552966797)) (node (lf 94569476931722) (lf 85769020981276) (lf 94569476931722) (lf 94569476931722)) (node (lf 1062962225558880396) (lf 918834386655871030) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 134155586912434) (lf 6272631660065350516762) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 117108257235077) (lf 1008911876090232843) (lf 117108257235077) (lf 117108257235077)) (node (lf 1466419) (lf 100059450884136) (lf 1466419) (lf 1466419)) (node (lf 1826967) (lf 8486457142587358347328) (lf 1826967) (lf 1826967)) (lf 3227927)) (node (node (lf 103914386186389) (lf 981868287690604568) (lf 103914386186389) (lf 103914386186389)) (node (lf 12819292319) (lf 7084369473998944649260) (lf 12819292319) (lf 12819292319)) (node (lf 14967070927) (lf 1008922871877861460) (lf 14967070927) (lf 14967070927)) (lf 3195205))) (node (node (node (lf 1089541) (lf 1008889885857349643) (lf 1089541) (lf 1089541)) (node (lf 55528894275619) (lf 774704900767809564) (lf 55528894275619) (lf 55528894275619)) (node (lf 13490512069) (lf 981896874993221684) (lf 13490512069) (lf 13490512069)) (node (lf 8121032745) (lf 6272640659568023879692) (lf 8121032745) (lf 8121032745))) (node (node (lf 1433759) (lf 105562444922932) (lf 1433759) (lf 1433759)) (node (lf 130304007577765) (lf 900805694495195164) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040730831) (lf 9150620988537844842550) (lf 16040730831) (lf 16040730831)) (node (lf 2105581) (lf 8560081971703559094304) (lf 2105581) (lf 2105581))) (node (node (lf 12282224791) (lf 981901276328181844) (lf 12282224791) (lf 12282224791)) (node (lf 105015777091763) (lf 918839882200645672) (lf 105015777091763) (lf 105015777091763)) (node (lf 2039961) (lf 8265060189303468556360) (lf 2039961) (lf 2039961)) (lf 3227941)) (node (node (lf 4228112407) (lf 819738698689445912) (lf 4228112407) (lf 4228112407)) (node (lf 106115288670369) (lf 8412580083304722071596) (lf 106115288670369) (lf 106115288670369)) (node (lf 17248821409) (lf 1026943867457142880) (lf 17248821409) (lf 17248821409)) (lf 3211601))) (node (node (node (lf 188423) (lf 954848888546885643) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 7379472334386467536924) (lf 1368103) (lf 1368103)) (node (lf 58829979623499) (lf 1026943867054456884) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906676909) (lf 828747003763834900) (lf 15906676909) (lf 15906676909))) (node (node (lf 1450129) (lf 100064886734902) (lf 1450129) (lf 1450129)) (node (lf 4228243499) (lf 8412697168098940895260) (lf 4228243499) (lf 4228243499)) (node (lf 123709085556937) (lf 1117004865827602490) (lf 123709085556937) (lf 123709085556937)) (node (lf 17248821441) (lf 8560081973902582349860) (lf 17248821441) (lf 17248821441))) (node (node (lf 1253525) (lf 1117015860944044043) (lf 1253525) (lf 1253525)) (node (lf 136901614297241) (lf 1008918473160097832) (lf 136901614297241) (lf 136901614297241)) (node (lf 12765570287405265141786) (lf 1008916274808094792) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3391789)) (node (node (lf 53330676293663) (lf 8264961083723387158552) (lf 53330676293663) (lf 53330676293663)) (node (lf 14161584323) (lf 8486457131592242069548) (lf 14161584323) (lf 14161584323)) (node (lf 1603338648727339044) (lf 1103489671851704356) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3342687))) (node (node (node (lf 1269899) (lf 109955994943499) (lf 1269899) (lf 1269899)) (node (lf 26940786663461) (lf 1026906483658752028) (lf 26940786663461) (lf 26940786663461)) (node (lf 42336231399437) (lf 7527136373262611120182) (lf 42336231399437) (lf 42336231399437)) (node (lf 202317522141232) (lf 6051225692985136201750) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 14161207443) (lf 112159514787898) (lf 14161207443) (lf 14161207443)) (node (lf 35737416622125) (lf 1008900880973791272) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728707) (lf 1117019159478976570) (lf 1728707) (lf 1728707)) (node (lf 3244301) (lf 8560081977201117233194) (lf 3244301) (lf 3244301))) (node (node (lf 8043492070650799079562) (lf 7084252369413516525592) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12684992669) (lf 123152416636968) (lf 12684992669) (lf 12684992669)) (node (lf 696397) (lf 981896876067078220) (lf 696397) (lf 696397)) (lf 3391803)) (node (node (lf 106113677893785) (lf 8265006119719660945432) (lf 106113677893785) (lf 106113677893785)) (node (lf 125907840311491) (lf 900819985864507444) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029808136231) (lf 5903624713299868942348) (lf 61029808136231) (lf 61029808136231)) (lf 3375473)))) (node (node (node (node (lf 77978150488493595035746308) (lf 702645106632753159) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 8265123213309972791320) (lf 11476967587) (lf 11476967587)) (node (lf 15503794375) (lf 1026926274868150324) (lf 15503794375) (lf 15503794375)) (node (lf 66527500755045) (lf 6493947545257412608012) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 253969) (lf 981879286095626284) (lf 253969) (lf 253969)) (node (lf 26941055131661) (lf 8043645193033766928412) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 954863183674900534) (lf 5436465223) (lf 5436465223)) (node (lf 8121147495) (lf 6494019610548032061466) (lf 8121147495) (lf 8121147495))) (node (node (lf 954846693886673028) (lf 1026930675532202056) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12282388643) (lf 954863182198259752) (lf 12282388643) (lf 12282388643)) (node (lf 14161600663) (lf 8486484164185122619456) (lf 14161600663) (lf 14161600663)) (lf 3490073)) (node (node (lf 846764701413228692) (lf 83569997578264) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 175926223028272) (lf 8264961094718503436332) (lf 175926223028272) (lf 175926223028272)) (node (lf 14967070879) (lf 9150611997831264501844) (lf 14967070879) (lf 14967070879)) (lf 3227975))) (node (node (node (lf 2483200005) (lf 85771235426332) (lf 2483200005) (lf 2483200005)) (node (lf 55528894308389) (lf 864776894657396764) (lf 55528894308389) (lf 55528894308389)) (node (lf 1646791) (lf 112157300195380) (lf 1646791) (lf 1646791)) (node (lf 128108608659657) (lf 7010528436916257636364) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1187857) (lf 119852807651339) (lf 1187857) (lf 1187857)) (node (lf 6936768500368374268044) (lf 8265060165114212745244) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14966972615) (lf 1008911876090232890) (lf 14966972615) (lf 14966972615)) (node (lf 1941693) (lf 936849888300892192) (lf 1941693) (lf 1941693))) (node (node (lf 153933305790484) (lf 116557561544788) (lf 153933305790484) (lf 153933305790484)) (node (lf 105015777091735) (lf 1026926274868150312) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711852233) (lf 8043735289215570313288) (lf 16711852233) (lf 16711852233)) (lf 3260711)) (node (node (lf 10805829783) (lf 918817891967991832) (lf 10805829783) (lf 10805829783)) (node (lf 7121298999747529801888) (lf 7822320301741961707564) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7181475939) (lf 1117015860944126048) (lf 7181475939) (lf 7181475939)) (lf 3277139))) (node (node (node (lf 13490135185) (lf 1008892084880637963) (lf 13490135185) (lf 13490135185)) (node (lf 88858040197222780681601030) (lf 8264916049926136627228) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120410416455883) (lf 125351439925300) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449960551) (lf 828750302298767380) (lf 7449960551) (lf 7449960551))) (node (node (lf 14027202705) (lf 981884780365135883) (lf 14027202705) (lf 14027202705)) (node (lf 7449600047) (lf 1008892085552283676) (lf 7449600047) (lf 7449600047)) (node (lf 8265082710607389065360) (lf 1035944469373550650) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3252619) (lf 855785095410728998) (lf 3252619) (lf 3252619))) (node (node (lf 12416458905) (lf 1117018059967332363) (lf 12416458905) (lf 12416458905)) (node (lf 1116998273120780440) (lf 1008922871206674472) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 122060489244874) (lf 9150611991234194735176) (lf 122060489244874) (lf 122060489244874)) (lf 3178801)) (node (node (lf 35736342700049) (lf 864774695634288664) (lf 35736342700049) (lf 35736342700049)) (node (lf 15235375299) (lf 8412697176895033917484) (lf 15235375299) (lf 15235375299)) (node (lf 130307497681093) (lf 1103509463195516966) (lf 130307497681093) (lf 130307497681093)) (lf 3391845))) (node (node (node (lf 42334217805837) (lf 116557561364520) (lf 42334217805837) (lf 42334217805837)) (node (lf 10920940892388331929636) (lf 7084369465202851627036) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 12248998395249496195084) (lf 8412580088802280210486) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 974931) (lf 828752501456273430) (lf 974931) (lf 974931))) (node (node (lf 1220629) (lf 119856096297018) (lf 1220629) (lf 1220629)) (node (lf 3288703017) (lf 100059182432296) (lf 3288703017) (lf 3288703017)) (node (lf 1744981) (lf 8043681241621995257920) (lf 1744981) (lf 1744981)) (node (lf 3162383) (lf 1044936280431722544) (lf 3162383) (lf 3162383))) (node (node (lf 1286173) (lf 8264843990133075312664) (lf 1286173) (lf 1286173)) (node (lf 35738356244527) (lf 1117019159478976552) (lf 35738356244527) (lf 35738356244527)) (node (lf 1826911) (lf 1008918473831350348) (lf 1826911) (lf 1826911)) (lf 3244351)) (node (node (lf 123708011454621) (lf 7527172385566955733016) (lf 123708011454621) (lf 123708011454621)) (node (lf 125908377215173) (lf 1008906378532012084) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108608643271) (lf 6493920523659648335884) (lf 128108608643271) (lf 128108608643271)) (lf 3482023)))) (node (node (node (node (lf 1597573) (lf 83566373568519) (lf 1597573) (lf 1597573)) (node (lf 12013854883) (lf 8486511163792654336024) (lf 12013854883) (lf 12013854883)) (node (lf 44535120453701) (lf 918844280247222324) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274537) (lf 6272613637970259607564) (lf 7047274537) (lf 7047274537))) (node (node (lf 81605370723245044590002182) (lf 1035922479140667403) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1351106279510458404) (lf 864776897476165660) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6375989323) (lf 8486484158687564480566) (lf 6375989323) (lf 6375989323)) (node (lf 206716307161192) (lf 936849887898239002) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 84022336846697872777953286) (lf 981896878281670732) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 169328347856916) (lf 100062672109608) (lf 169328347856916) (lf 169328347856916)) (node (lf 1745097) (lf 1008911876761583680) (lf 1745097) (lf 1745097)) (lf 3277083)) (node (node (lf 1302559) (lf 774702702684110872) (lf 1302559) (lf 1302559)) (node (lf 106115691389105) (lf 981879282807029804) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332689952801) (lf 8486511200076538052698) (lf 53332689952801) (lf 53332689952801)) (lf 3408201))) (node (node (node (lf 1351813) (lf 85771235524636) (lf 1351813) (lf 1351813)) (node (lf 88255274378863047984037892) (lf 981870486713860124) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638012101) (lf 1026937269984591924) (lf 15638012101) (lf 15638012101)) (node (lf 136355080093896) (lf 882806691430170636) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 3288604689) (lf 125351036878859) (lf 3288604689) (lf 3288604689)) (node (lf 8707709974640019669132) (lf 9150503880653881835548) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436465225) (lf 981894675969933370) (lf 5436465225) (lf 5436465225)) (node (lf 17181819070) (lf 8781695102167609573408) (lf 17181819070) (lf 17181819070))) (node (node (lf 101715631349911) (lf 1035947767908483083) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015642742935) (lf 954873077803057192) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711950489) (lf 954873079279550536) (lf 16711950489) (lf 16711950489)) (lf 3424553)) (node (node (lf 12819095707) (lf 1026904284635496472) (lf 12819095707) (lf 12819095707)) (node (lf 9445602264933327044768) (lf 9150485875051465343020) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15369789603) (lf 1103463281961631756) (lf 15369789603) (lf 15369789603)) (lf 3473755))) (node (node (node (lf 13423018116) (lf 1035913683047514123) (lf 13423018116) (lf 13423018116)) (node (lf 100617059360931) (lf 819740897712701468) (lf 100617059360931) (lf 100617059360931)) (node (lf 981897982156300426) (lf 136347495776308) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16040911023) (lf 6272631656766815633428) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570207763) (lf 1008906381418037302) (lf 5570207763) (lf 5570207763)) (node (lf 16040468655) (lf 9150620974244193681436) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229187940496) (lf 1026940568519524410) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3350935) (lf 936849888703545382) (lf 3350935) (lf 3350935))) (node (node (lf 85231410240267290920763402) (lf 1117019159478976523) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576050203) (lf 1117009263874179112) (lf 34638576050203) (lf 34638576050203)) (node (lf 999919527894007962) (lf 8043735291414593568844) (lf 999919527894007962) (lf 999919527894007962)) (lf 3424565)) (node (node (lf 87046201075363972919820304) (lf 981868287690752024) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 55530505183301) (lf 8412724198492798189612) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074085041039229124) (lf 134703463465030) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3359079))) (node (node (node (lf 81000834017453136398098442) (lf 126450682626059) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1400875) (lf 8043600157037493141532) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 8043681236124437119030) (lf 112713566560397) (lf 112713566560397)) (node (lf 679987) (lf 999900282413105174) (lf 679987) (lf 679987))) (node (node (lf 46732801155093) (lf 126450682773515) (lf 46732801155093) (lf 46732801155093)) (node (lf 91880723694654925561987088) (lf 112155286732840) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1531270608053633044) (lf 9150485886046581620800) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3293455) (lf 909834889216999492) (lf 3293455) (lf 3293455))) (node (node (lf 15944730714125) (lf 9150287705672744402968) (lf 15944730714125) (lf 15944730714125)) (node (lf 96111964126363120197550110) (lf 864785690750517292) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1576312102422429726) (lf 1117004865827848268) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3375425)) (node (node (lf 7084274890716363292816) (lf 8486403077401597247512) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 117111747289221) (lf 109955995090996) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108608413863) (lf 7305577262904345001996) (lf 128108608413863) (lf 128108608413863)) (lf 3252619)))) (node (node (node (node (lf 1335443) (lf 819738698689216523) (lf 1335443) (lf 1335443)) (node (lf 8338730055520019054755) (lf 1026904285038542872) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1477237857751474246) (lf 1026930672914726964) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 66527500738633) (lf 7674566187574735667212) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1695889) (lf 100059182432267) (lf 1695889) (lf 1695889)) (node (lf 97318390292621) (lf 8043681221830785957916) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449862223) (lf 1008906379203444790) (lf 7449862223) (lf 7449862223)) (node (lf 17249018089) (lf 828753601639006240) (lf 17249018089) (lf 17249018089))) (node (node (lf 10256632915856606773254) (lf 112157300195339) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638307581975) (lf 123151745237032) (lf 34638307581975) (lf 34638307581975)) (node (lf 2040033) (lf 9150620994035402981440) (lf 2040033) (lf 2040033)) (lf 3211553)) (node (node (lf 6375612447) (lf 8264916047727113371672) (lf 6375612447) (lf 6375612447)) (node (lf 141300197744801) (lf 1116987273641410604) (lf 141300197744801) (lf 141300197744801)) (node (lf 15101321377) (lf 9150612001129799385178) (lf 15101321377) (lf 15101321377)) (lf 3244363))) (node (node (node (lf 13221601413) (lf 864776894657298443) (lf 13221601413) (lf 13221601413)) (node (lf 125355869642914) (lf 774704901304713244) (lf 125355869642914) (lf 125355869642914)) (node (lf 1712329) (lf 1008926169741606964) (lf 1712329) (lf 1712329)) (node (lf 1630363545429098538) (lf 5682272796012252938260) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 10805715085) (lf 9329000500) (lf 10805715085) (lf 10805715085)) (node (lf 3288719399) (lf 8486457122796149047324) (lf 3288719399) (lf 3288719399)) (node (lf 5436416017) (lf 954875276826345530) (lf 5436416017) (lf 5436416017)) (node (lf 2105593) (lf 7010528450110397169700) (lf 2105593) (lf 2105593))) (node (node (lf 12416393367) (lf 1026943869671735392) (lf 12416393367) (lf 12416393367)) (node (lf 855785096552431766) (lf 1035937872303685672) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 6107586635) (lf 8486484168583169130568) (lf 6107586635) (lf 6107586635)) (lf 3244331)) (node (node (lf 14966841503) (lf 819738698957897752) (lf 14966841503) (lf 14966841503)) (node (lf 5570601027) (lf 9150503889449974857772) (lf 5570601027) (lf 5570601027)) (node (lf 1876069) (lf 1103509461987557396) (lf 1876069) (lf 1876069)) (lf 3211615))) (node (node (node (lf 221195) (lf 1116978478823964700) (lf 221195) (lf 221195)) (node (lf 126455515504802) (lf 918820090991247388) (lf 126455515504802) (lf 126455515504802)) (node (lf 44535388921925) (lf 981884780365168694) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449747505) (lf 936849887495585812) (lf 7449747505) (lf 7449747505))) (node (node (lf 12013707411) (lf 100064887128118) (lf 12013707411) (lf 12013707411)) (node (lf 12819226791) (lf 864785690750451752) (lf 12819226791) (lf 12819226791)) (node (lf 14698586323) (lf 1035951066443415610) (lf 14698586323) (lf 14698586323)) (node (lf 3547567) (lf 828759099868315690) (lf 3547567) (lf 3547567))) (node (node (lf 120407194837147) (lf 702645107438092312) (lf 120407194837147) (lf 120407194837147)) (node (lf 1414162721943142426) (lf 119853881704488) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 745501) (lf 954875278302806092) (lf 745501) (lf 745501)) (lf 3359031)) (node (node (lf 123705863954589) (lf 1116976278525132824) (lf 123705863954589) (lf 123705863954589)) (node (lf 97926681079912863791333380) (lf 9150611975841031946284) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074085041038983332) (lf 1103509466014089296) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3441003))) (node (node (node (lf 112711552868493) (lf 136348770959400) (lf 112711552868493) (lf 112711552868493)) (node (lf 90068884478223274941366282) (lf 918820090991296540) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886822541) (lf 9150485880549023481910) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007219) (lf 828750302701420570) (lf 2007219) (lf 2007219))) (node (node (lf 86321931657363) (lf 136348770959418) (lf 86321931657363) (lf 86321931657363)) (node (lf 105564995961004) (lf 125351036878888) (lf 105564995961004) (lf 105564995961004)) (node (lf 1827027) (lf 918839884214009920) (lf 1827027) (lf 1827027)) (node (lf 3227925) (lf 1044946176573243466) (lf 3227925) (lf 3227925))) (node (node (lf 10477894764999764770828) (lf 83566776352792) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12953575607) (lf 981879282806980652) (lf 12953575607) (lf 12953575607)) (node (lf 123710025195679) (lf 981901274113589332) (lf 123710025195679) (lf 123710025195679)) (lf 3506497)) (node (node (lf 8265006124671624741008) (lf 8486421091800106762264) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 8412634141899923931268) (lf 123151745237044) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407143297191) (lf 8559955859918876213260) (lf 131407143297191) (lf 131407143297191)) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p30264 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x176222ac06b08a911660358458851301a4144428380d20a0a142c06905090a1e034828681170194045408980ca02222ebc68b0bad177e34585de8bb71a2c2ed45dd8d16177227ec68d09f91a8e34486a282cf019c0b3416580ce05920b5c06702d53f8e0348fe281b704c406d4f39806e3ce279ec0c91e791ef601c87bca0731b04358503785c63eda81ac6450d613ee60198fb8a0671d643a5c7ef0e953fb60d781350251394e32482b09c3b38740b981711bf1387670e81771ca50bde16080b7071a0bda78bc6c706c63c5a3e2c64909011dce01980bd1f2d1dc60d18049063e3fb23b7c77106f51cb63e28772876f1cb43fb876e875f0edc35483ae8f431dd43d04f5b806e3d6a388c8070e2140c602e80b3052600ac038411781a604b408b502f856e0304181502d86860c0a815c22f1e391bd61698300812f025c37a87e50f8615c2790c0691e413cae01c8f2aa05300dc02a4f4780663d1a813c6f5012d4096290851d00a5408e2188054a043033c25180aca03f033c80ec4a501593e967d2807480b704f402d501b85ae0c0a80cc5970ae11c063f28700a02f030c0ca50158962144a7c8c3c11f21404e03086cea0231fc43c187810725403e1e08ffa9f130b147c4500d8f1a1e76404879ca01701a416880ac88af01ac22b5009819607e222dc06b08b5401e16980aca007068c02f9002a00b027c0558300a0070364800c31f0d9d3fd61688ff49fff027c18146f98df2025a7fec09b014e0c027fdc63b08993fe61b681d28daf1b5c20546ef8dde025a7c5cf8b04a11dc63b880968feb202c3fa86788ee31bd43f287709fef026c05383028e871f143a14f9380d23e4a3c4c7f70f11036e06d8fb48f2b1dd43ca4ff580ca0a7c1424fa59f4a025a7f9c20f04791bc637880969faf01a47eb4ff19fb20e4a7f7c39706813fb606c811684fb0d5c13e4feb80c209f27f4c73910011d5640587549fcf03740ca4fe585da0e4a7f1c2d105113f861c987810d3a1e0c402476790161d9a7efc0cb06053f763d687750dd91bae3a187c50dd53f6e16983029fb31ff43bd4fd7842a0b641444a69941626ec61d80f514d1282e50580f301ee2b02505ca0b01f225d27eac2d304b91ce63f787389fa705241d94fd1881e144a3f6c2d30fd93ebe18582291f5d1ece40587b29f9f0bcc1c747fd8ffe1ff237bc6f7012d3f3628c83549f970c5c7e4c75d0f06201434d47618ec2202c3b3835a8f63202c3d84fc7825a0c5a7e2c30b062d3f0e185835a8ecb0e3c370c6e10ec93f060f783b49f7f0c2c18a4fbd8c1e3c727ddc30b06b61d9440687f90d313ee6062813500a13ede25380ac9f4702f47d14fb583760cbc0944fb386163eba7acc0371eb13ec63fb872c8233011c08c46cf808e1b3a7d7c3151f5b3db41ad4fab901a1d927d4cf7b0d313d4601a8f508eab1d5418a46e590121b9239ec8090e793e9e0f783b89f4301247d04fa58dde201c3714fa380ca00cc04446d78f2a025c36b86f88de71bcc04b478f8fee1e3a7d0c20904a13e7e1e0840c9e7b00dc79e4f9d80d612840564f9b9f36025a383c7f70e0d3e6e38387f70de51b3e04b86f30d9e1c1c08f4703900e1c0a7ccc63b0a8a2d7a7c6c0471f193e5e09580508e2f1f9438b4f958342045a389c8090e253e4e10782888f17201c3c54f91812e1bcc367878f08093e3e38e81d482d3019c0b44f8d81b23d2604b86f30d9e1c1c08c47098e121f9439746fd90121bf2122c06904891cc60358f488dab1b5439847dd90161f727c5c731012e1b5437b424585b60a1211fc23f002a09120b6c06702d93e26104824e82db038c0b6474f85ee025c3a788070ddd1fb6106825c8db71b6c3f64f87802e008c11e4f2f80723cba7c2c0c706013e0e25a84808ec7019c0b646df8dbe1d8a7b6cf6d0ec93e0610b82190d0d0bd61b282f49eff048c19e4f7d80fa12227b4cf690ec93dee3fd8f7990161d5236cc7fd0db21dec1c74f7781de0c5a3bbc21100491b8637087769eeb15845e24f7383a20e427b8c39106463dbe3bb875f901a1d7a3abc75707221b643bd4f6d901a1d4a7b5c309062d1c3e184824b06411b7636e870e9ed320343fc4f678ffe1d5a7b2c01f004216f217ac1eb00fa06420e7c2f5039e0e4a7b1c2d90505135e32283f509010f761ee800f0f0a201c36444cd899a027c26b4f618d7e1a8a7afc01300420ff27aec2db0505142e288850b01d93d6e06380509eb3110c02b44538796114a7abc06b09520f2c22d4f558d863d4e1b186b09ea303140a080529e9f1e447a6c7e50e1117be20985ef0d0d3d2e05280248423084410986869e9312ac22d4f47819a053421f80529e8b12cc0564f43818a06bc7a0c13503f13cfe062814b00a11ef6062814d0872014a100c8070f7907ee100809b03f53cf622080549e77168425284d49e73031c02a4f378876015279ac3a706053cce260878b100e1e92229c06b0952114a798c6c70d613ca603583c51e513cbe064843500a93cb6251842b08253cae064843500a53ca623884a108a53c9e324867d1e4b0d9c3584f2386ca1ac2790c2dd05093c7e22386409e3b1a642e38f1b8ff61f3e40587ce9e3319f478bc6490d613c5626284cb01593c4e348869a9e23138427180249e1f0bc43354f0d861a0db41ac4f0b85e20a5a784c24b04dd3c1e25c84bd1ae1) (ReplayFast.packedGroup 6 0x19c0e083b306c6228c444823d045238840b98e8a9c2739240bc8e129c6b05c40b98df29c330064050813f0251239647288c70032028409480a3071238640b780a101460e2404c905303f938660328e951c6a0db470c4e359c6a05cc7554e199d2a019482988f1039a38640bb81331c9d3a560338e7f1d2a07341b6905311e143e616c821504bd43de169900ca1eb2d445a183d7166d087610d821d0d0d4036106825e889b12541e0840d201a1132364c049040a1b22879c4990782179c20650f1819643be0d880aca1db032c0d980aca1d706c416a839b071143a671e80291cc1439e30c85cb21cb3c6c34c50e38d221a5a870c46308be37d286fc66521bb1b6c40050db89621ad286cc041021d435e16a8388a1ab01a416d80aca1a70b7c12e50d181a603646f250cf81d21d8a7a4c0471e91433636086b4a19703140a68052a19316e434350c785f60d8c324807f0569178e24e85e3080d4316055809f04be005402a50b7895242da7cdc19b1f360472861c1b705b60e22182c5150a3a0ff217fc305013a0bfa860cf670ef542fe0438194a17b42f4582861d18a142f6313861915fd42ee2d685c6a1731b14358411381ba0592086c1130026043285bc3cb082542d636d866aa167030c04650b1807e11dc1e283fca15f137c27e50ad80ba018447b50ab89be42a61fa84fca14f048c28949578f761d124a9c3f50bb9252e2bc855092831da47b38fc4926f07bc1d9492b8b6e009248ec7fb0d3522ee345903486bb254c3b487a30ffa0d7435f89570d8225042b18561123a24ac45d83d307ea252c30c86970cda171245dc35d0d8225042ac89370ac224ac26f89530ed21ff47b386bf12ae13f407788bb2137426c18b50a5821213f2850c5b70b6a009284dc6710d353f6626f854e92a7017c03090a090af13942a8464180c6018432041ed9fb20e420efc1ed03be02b21aec857128216041ae48f785e20a621aec95300be018c03086b90d6a0dac32686410fc61db41ae489785c6196243bc2e30d71215e84d805f00ba01842b2856110ae24ac34686b106ce22ec44b88f706160d7c3b5874b053608a443b50a38b121ae21aec35d11ed428647b88bb213f0c2c1af509d80c6018484b509b80c601740308563123a1924322889712a6252c2d786430fc61d3414d822d10ed42663fe87dea12f16bc3215095895a19623c9c0490f261e3c36a86f3000a0942849c065017e02b2848c0130479423e17a8365015a01940c8471f83a61c7c038508d807e022a845c45708b60f14244508980820902843c6e50f191f2e02387cb1e9e047a842c7030dc5420e0bc8070a1031a2c120507f8066022a83ec2d720f7129c32c4fed81c63fb22c3c58720f313942a75077836a038c0b250758c92121a839c2d506013cde01c8f36a0e313942bc854e830303740d6818102c941be05a802d08da01d2836c16502d203ac2a7506b806e41a62218054a0cf0c0405584d0a0cb10fc02c5063810e0642830c5f90d0d417e2de8686a0bb169426643a5875a0e94358505b885e014a82cc0cf0605415e24886ee8b4316840ff505587421ac2829c6c10b021ae2828cf6f071d413e0638f889f1f1c0c7c7432f83760b541cb832f07113e2601a8f88a09b1b0c35b439d873a1ac27a2c2d5037e407a393c1bf1e8909fe103827f0e4e08da825c3bb080940de0dd90368e3f1b9438f504986661a1a7a2c2e31e89411e3888158a08b0c2c1ac50439f7e3db41ac504188da01ca81fc43900ad40f60118240a01f0c547bc8779071d400e25184ce855b0ab415586b09ff70f0c1fe4fbb80460ffa7d2c7330f2a10227cfc6ef1f1d3e2e2ce84d49f130514028480d8422090a405c38905c61ad2404c5e5100f0eec20342b38342036408c42af85661abc15747ff9f121c247ca47f7818611ec04643c9878610021e3c3c9078e1a1a39fc6c10b021ad2393c7270e7d05060628141006a0142397c72f1e9a047a350c6a10c6d1fce06c811e8fdf01747d247e580923e2a3f0c6911f7509f6030827c8fb7018c7fd47d980c6403a3ebc49f0aed1f4616590028f97125c7cf41178336045a0abc05f02ad093e024824e80eb017403a407980ba01e213fc06104fd056602f815882b7017c0ad440980961022203c04b080d01c602e80708897018c225440580961012206c04b0819102e025840a84ab012412a425180920942129c04904a5047e023811e8237011c08d411d808e0472224c063089101ce02e807280ef017403b428180c20a02226c06308991cde3ff87368f471ffc3e8479b90161e8a3a3c80b0e8d1b363fb86cc8e4f1fdc39346ff8fee1bfa377c8070ddd1b2640386c88f07201c3cd47818f061e023b6c7830ed91d763c1875c8e9b1e0c3a6473b8f061cea3e4c7cb0f911c6e3e5871a8fa71fbc3f047c78fde1f623ccc7ef0f311f0e3f787d28cf3203433c47bb901a1f6a3bac80d0fad1b4e3ba86d28f731dd43e347ad8eea1eb226dc7e509b51ebe3f287c28e471f9439146cb90121b2a3c3c8090f0d19e63f986788adb1ee42b646d38f7615b226dc7af09b5003e369800e8da31b4400746cd8d9a003a365c6cb001d1b26364800e86ef0d5c0d182c706ed3e260248f889f2b03640238f94a07702f401980509ec701a47b14f5d80d23d727b0c6891ec13cee0668f3a811b019404645d98d16)) (q (ReplayFast.packedGroup 6 0x146487f846b1252156c49a446b8a3211aa422c06b00ce154a41cc06b00ca20e421e8437090520e6052809900d6019400e80111072100426a84829073029404c806b00ca1914880476186261a1a099c1330ec220e4422884d0abe1d844228e3f0a2a24d2426ce3f109a01bc035806900ce216c13d8e910a863ba2422c761107221142b489290abe386c493484590a221242ad8e1b109920e670488d70d2238241b2806500ce064c07788b510673f247e2482f8d8640d23b0c56511b611ac71f87610ab221323b0ce3f00ca019c1b2819301de156445881111e2511ae2b0855921fe249a099c133111a11ac2b4883288d738242b08892826738fc447855f0ab220cc704889282231fec7bc8fc480df04cc75c88c300de04443b0413981ee3f2a088c111027220cc2b4846b111904e61b2813888d738fc2af888e8273382470688930ac22232088c363118e0ea40888e05027220e42b4855f119a38fc4684139803604e2088c8c70146006c12e83a7072e0b9470e8111027338648448e0e8223388c324846b0272044471f856b0abe245a235c69110aa20bc422885b0c323ecc2d787fb10021f3c36d85c508d619aa711c36300ca0044034801b04820ada70ec8c70752385e1b18e058d1620de32386b08273385c09c8357106d231e1b188a380ca01a415a82af0c8e2392444c5c710cb1f0c3ac47619d72230c46386910ec21fec7d988648ec301bc4448e2302663ae446188c7114620f41b1869101460194034801b00ce1f3c12e88650c4e3ecc40087390db638741108761056a0b941cb83a704de04e441b831f1c6a05c40bb8e0491eb0c2407983168ec3191c47d876111e93876451883d00d6019403482af05ca0e5c1d38e17106e23ec70e86270c761992711ceb91186231c0378889114620f40888e3f0abe23ba451ce190442383c07788a306120c643ae88051e25383e1b18e0780ca019c0c9406f9d72230c0378e07118d38360328067032604141a84e0986ca01940338ebe9c0f219434888a31c0708a41848f890629236e2b08e41119922ae7b38fbe906f01940338e0302710e8e348868f11b501be0998eb911863824742806f03e60d42037c3a307560e641d380a30036097441b88ab1c1a01ba455c56511ad01be1458011003608f403280691cda441c34586b10c8a22ac0378e271c0e0c7c7174e099d72230c7428e4d1c1238347458e0f1c2e05540888e3f2205383e0348839105e2144348862705de3ecc75088010b3242d2706c27b10f6383411488be9c1b237c348869b117e1fec7bc8fbe9c130a2c008801b1c1a3a2c707823d1c113836051828b0132019403480671c1a39fc743829306023a3a707c06500ce0a441468e0e906f0a2c008801b047a028c12e806500d220e441788370452382473683571c460a3c7624e4d9d72230c7428e4d107220bc41b869104523efc7c4c75d100a3eca726c55f1f123932883d107045208cc43a510790c608b445c48ab90d608a445551058b5e171a726ce1704f6393270dc06b00ce386a726c06b00ce24e470dc57d0aa5385e0348e1b1c2e05cc0bb8e4c9c2f386c03280691bda05c470b4f8981323e227d9c6270d313afe0f781909d730264008834900a139b675f8e6d063e3ae27d7c61d0b8d3a5613d863e9d13019400c801100ce043c0c94e419c7e15644684e3f80d6019c74a4e359c7e378c0b98e40918723fc09988c31d0a217c0aa8e349c13019403480671c123a1c1478e889d2b137c2aa4e8586ca019403381911ccb079c1a84e1986ca01940348067055e0e9c0c848c39c32399443f8faf1185386673288e10146006c0338e8504ba21fc70c822911853a161458e7f8022006c11e4e6591c2028c008801b113a0d8c73f825d10fe230c73282411ccf191c73e4e6580ca01a403382b70c8e25441178e199d0a0c7c7334e039c320c7c71f8e6502f2380a740c61d10fd39fe1b1806500d221fc4618fb3044208bc15b864712a139ee36186b89c8b0c0c1574e438bda1a1a71ad0ff1279386603280671cf6390c0bc8e0a8267028400c8129026643fc71a8e190abe391273ec36300ca0044034801b1eaa394684082b69c8f1f4c3b54e458a4e217a71ac5271279386e032806900ce383473e81791c89384e15a80a301320c0a708c5b30d0d2396008801b04811d862d786190b8d04e603280671c36384a099c8e5014200640948761027e04e4099851b1c32384472347618032028409481330a0e43fc472811511a21d84361830d0dbe0dac35c46df8d221b7a70dce351ca205dc70d476191ca386442688d10d220c3408a80a3014201941c4890506da3a541918e350ec1391e2ad88489c27384c7404e1182aa01940338e7f1c2205e472346df86461a6c36f8804822300640088110a207159449a510189aa121287fc06b00ce43f627285549c3300640508e19025143ee1b281e703213aae0f383b29d3b019403381e903213a56348830d06da3dc2710c06500ce0642472c019014204a4472883d1c33019403381330272063270ac17902e23852472ce1911ca1b0c46380a1003204a429388ff0d220454710836b10ca189c34c87f90ebe0c8c18488a29d170a2c724c0a301320c02710ce1911ca028400c81291c4239240f9856511e1392645188650022006c1d98363111208f41148e9c9c43219403280110036) (ReplayFast.packedGroup 6 0x47de3fe869ca3eb12b475c845aa28718b48a151f3897a1f743f48662a3e312f433151ef8b5e3eba0f0c1e106920eca8f6c1290a25448689087faa3d713a434351e989d2049428951e781f203dc4b351e589d203b28f1d0c1072540ae310902aa3c3005c12051df85f60ae285cc6892171477605381fea3b7427c7b68fbea3b30fb42ee5131a2623c4a8ebc1ed1e2547561fc91d3847617728e8c3f909113e6e0238f9aa39f03dc07c896ea39b1d9c78651cb85a20c0a8e4c1cb13d1471e30d88e0a38b07444b051c381d200928e0c09d01360a2400f8164a37f41dc289510f8c1a443a8a9c0b722a539463558e50a37b38fc41c47cb83521f2a8a6c0d5229901d601580749d7f069475f50f18d1a24a2820c0b52081420e16a90f08fb700a4841427d858e09f23ecc4990fb51f5e24a87d8835706ac3eb5179891a45e28bac14d22e945860dc9160a29f00a48a746f5818e1bd28d5c60d2175045e0238116a047031c8114e878d8646aa2a4c1b90a9100ce0198e86a3771afc35b51b988ae115426f83c509f946de02f8061213d46d625982dd015946ce119829aa36303bc18d51af83de16a28d6c62d0a0a18027d7c22f1f5d46ae1bf86b6a353007c0098240a34f083413051a5a1321a6a8d1c6830c094686335919fa1ba1a72204c3bb08110bde14682f6a33b12b416e86589d430824750519b8b12215a8ccc6c10d71465e2ad85690ace2ab28c6c61b2319465630d86150c4a36c28c9c5b30c012cfe3098627167d46460638302a31f46346a7862716794636314862516d9462e1ed83d916694626306861b0c32354a6a5cd4f0c26352a8c3c8c70cc915260758548a30b04f421f8f88a3070814165824ea0ff02f483f518189be15428bfc1b9022545f634383c722f716ec0125179877a117c22451778be63c227b1c2151ec545d606290d4a2e7038c7da5171a2e245cc51f822f14a145ce114822d14cd45c65138a3b046628a28b7c1e706ca1b0c1d9516d85a6097a837c3bb091e41bc373878f080945ae01c843b00a545a60fc88f103ed459e06390d49f83179c7e0515382f2454a8b2c183011542261029088a2c71b6434e51618a96059a8afc67d0a251c7e0bc80b10e3d45767a7840ca2b711741fe51598336455e0698118a2ab06a408c5153852601c28a8c2f10725062e0c586b08b47168c358514f82f202c4039514d805205dc07e46ff8dfe1c528a5c5d722931a0427e51478a76451626e84fc80eb0a4c03a51438b66175a8a0c8010d3944fe3c0838ea0ab1e443d7857487530ea482a513d84f63c3289dc6850a2544e634c8f7b062d44de10487e48b9721942e54fa1858a3e8289ac3a120b142261339088a2673ea47b551318ff63de47b5512f87160da2896c6970cf21fe2895c7910f1e3d343798003023144a62d985d8a24f18e431b85b30bb944962a58762a24716b42e251219ef20c6a4aac5af12aa1a7288fc4dd2151447618f82cb1f35446e3248087091144661e084489f1b06847c647558eaa1fea88bc22f1f7d0446088869ca22b08cc2e547578eae3f12889c6471ea9216e1a2885aa01f0c24807511185e60e4a887d0bb221b219418a472f8e5e095285fc367217d442e7bc8316a2131f94883c00d0819440e2d986049ca31ab472850d588860162844c2bf0fc93dc60d081a31ee140fe1028fc1859a09427c4c033017a014a7a9c039207d3c2625884129dd303540bb81588a9315243b14ec59f02097275fc54502b51fce0d087f29d73139c1e786869d430b1412a4e8f830a044a745c44f0b0d3a1e05e80549d0b0fec02085dc9cf70744736c1ed0d39061e0c381129c9b0e240568e4183ea13242d44e3586ce38be0c88e27832a03743b14e23895a0f3c22a4e1d89ca3866338866d0aa2153c0a9844506b6391c31e4e0f83be16a2706ce0d1c1e25c407b8abc9c1f03cc07c8a089c1b26dc53380f5186d25563fd87cf0b89252634786969253137434348f18d8e3d4a475c03500ad23861ec88db8b5e171246bc37f1cf5230e272854f216e144a45ec3d70c3e1712450c6af0d4e3f02449c1b121a921462d9885090f7193c2d8863c90f30d9c3248087056921be1f183f300490e8e09983a30d8a1a241b1883700de0e8c42d85230c690e8e43780a3107a04cc1b1806f014a019403488790c66191c32c82b5056e0b9411083a290c73b2c76a863b1db90e8e051801b04ba0e8c4ac88e110fe2574125864f1db90e8e1d186990ff620047bc87391f7e228445e8f0910c521e6437806f112621e405280a310f619643278f04912721bc03780a5014601ac03488931dd63bfc32c89550c763c12449c86f014601bc05286590146006c12e889311863c12463c7a30fd5230e32788de9127092c76d486f80de182c437885b112622c64ac861710fd224e313861310f1223e2d9840f0c0921be3058133111e1864313862510ea21a432385b30bae0fbc1f6886f0ace21aa447c06f0c16216c099887f0c3a18a44a889130c8e16cc2eb83ef07da24cc2b3892290b71b1435148559ece0c52099c133107b216c4788e09107a157c2b4885490b715842ac885591d638fc477446b9dd638f41478eee826711ac28f846b0266215470d893c90ab38242af885e88d704cc2358855129238fc2ac893c90ab04cc23589490ac224ca428c62f0bad21361b586b688d7))) (q (q (ReplayFast.packedGroup 6 0xf9427e52698b5e49a29b6d35f0b8d4dae2b08b4ca6d30bc47878599072517263d18f6706360c5407786750b9213f29b3c61d16c149a63109268a1fb111487e53659b5215846c74fdd9fba13029b1d3471e154bde30c92f6a6c31a0c30047838f061b8a9afc7c3228148be91793489e373c6c34e491d8d2224729aec6971e373c6c882535ba4de02b29acc55b1b294d5e5e6855b1785461e30e82f3230e4412995c7d50f9e1e043f4838f265619929aacb470aba2d629a9c08303294d4603580aca69f15846c652178612485a94bc22f252d4d361a386a2a6970bc497f45c987a6172293bc56124ed4d262d7863ea67f08bc99f5347a20a1d343ea53458ac215646bd53438ac215646975341845a25ea99fd25110ca441299ec233221b44348825011a02219aa8d6d1ad071d4cee30e8b36a67303140ca53378ac230ea09bc5b10d26193c12585ea826304c409b818ea66b16342278552a6670b847625331897a46828d6c6db0ef91ede2d991ac8f6b1ed43db87fd0fa61a64336863ea65f189c17991a0a65b189c585532b8c9a0dac8dd4f83888a3e0a994c2f105de2caa993c4ab08ad4c961778664a64712ec313932185de4682977d2ef0ac21564619531f85e62b9298ed2fd007e064a98dc2f10cc94c661f985daa62f1a9c1dc53158ac2158c612530d986a159c6144d71a61a35c2989c62f0c054c463fe8f12a61b1584986530f89ca1a1a986c5631ac135c66c485671ae14c2e2558454a60316cc98053098c9a1ad2983c22916c14c1630082e104b94c0e2d985daa603103c30052ff83a20e4a977d2ef18694bf60c78193017e023297dc1230681499e00a802307f935669338d590ac615646ab4e118d16384297ccd230ac634c297bc2f10db14bd62ad856119254746322808323a14bb6322801701060fe491d52e7a5da4b9a979c2ef052d4bc6184869106414bbe2ad8c3ea5db15842ad8d9aa5cf4b9c6c452eb85da0e3a974c5610ab63432880c06500d602640529100a5cf15646c052e58d2e42d685a8800a5c703347be52e1897612f460b52d5895612b495952a1a5aa4a8296fc5b10c9e18fa92dd25b09114b7625d8662a5b718943138af4a5b3189461052d78c4a307296ac5630ab2309a969c099014207fc71052299eae115c9148512a5a312f478752cf831e064c05f81fea59b158c2ac8c82a47748ec24352cb85e20e3a964c2d105054ae695c8bcca58f158c6bb52c5878a1152961c6250d3949be0f583b49eef041493744d989b219dc7bb475586121a441108754a58308a418a52058c8a48126accd790aba356295fc0ef1f953dde7bb84fca57b324c2ae8c84a577084411e52b98aba2ef295bc22924a149b693685610aca2b02936cd870ad22b3a6bfd26d0ac215646bf526da4da361a95ac3c508b14ace35f86b49a9b18643128d4ca5630bc4119900ea243448434e4d67a562158c2ac8d66a56336642ae8d6e93472e4447a89a2a55f329447a8a1ea55b08cc1178ae6a5574aac2ae85591ae14aae6cd85631ad14aa62dd8686a54f367c2ac8da8a54b08cc1178aeca5474a8c6cd855f15a14a8e2ac856515914a86614855d187d4a463409290830b061427e529f98821564623529da53a29942af8c3ea53b15642b28a62a537326c2ac8c94a5334a6467e855d1a194a662ac856319f54a5e1198ae4a52b156451b5293951e1564548529184b21822946cf670f460c6494685c8a51f08a45b1528d87a603bc27e488991120c6a945cc4d0aca29aa944c30923f94a169429287956e158c56852858ad615946b85281a502158c2b28ab0a50715ac51c52819ad615ac565527fa4fe30a42b58a64a4ff158c2b28a5ea4fb137c93dc045008213f293ccc890ab2322a93bcbc10ab22f0a93ad2750ab2157c55d52759af2159455c46d98db21a62872d0e511b54966172925895bf08cc1178adea4d715a493552738ab6159c6b252718ab6159c613526f83ce0652936c55b0ac23662935c55b0ac22b1248ec3090fea2472934c22d1e39499e2ad85670ac2358a932c22916a1498e2b08a788eeb1dd43fc526184663ef62d6868f1f79497e18486930cf124ae2ef85d907f224aa92ec0a703ed496e036829ca487490c78947558eaa1a6a92cc1c10725495e30f88e0a4ab07340e489b48c1f1a3c3075253846649461848314a49f493c9288aab0ac62aea928c5650ad63562927c5670ac215a4557524d807a022a925c2e5056149261b5838ea48f128422a460f8c1e1a62922c3cb09521152921c3090ea9490625084d4a47f07340e48a14a47b448434d4f7b9ef61a7291dc45b094212228e4d1c9152548e60e68974a46f008422d52358c32186c6aa523387ee4292918c363217148be3ef87a311b5475e1b691d6a45b1afc35c522ba24e177a914c0a90251489e00f8021051202ac22d520b814e02a4905522581de3f12911c7672443054c84f521f8042005c087521d8ab2340a90dc4bd0c52198a90cc3ed2235485e07b8316a42b446c17284b523413fc67f8869a8fcf1eec3f3521383b602b21e7c3cf08b5484625a8662a41f1b0c35a512d8b621a3c896520d8b6618227b6cf6d2089482e144802308b5469634791a510f548263098948a40f189434b520587da2142901c1b501c6059a900c2210bb947fe06684d4a3fb1d5434e51fb8c3219928fcc7fb0d31) (ReplayFast.packedGroup 6 0x8844da94899f7e2762a43d48713ce1a2c4c482ef2226267a871d0e3138d521e1798988a90b191c2ec548390b626d44c489c706124b044cf86472461520606281f88f6f1edc9594ec59d8a18b431784dd0a753b163168a1b1312182c2d9862f29021a7440287810ff63de43458687060e3b144fe9483290a279c4da91fd290e08844a98a06a90f4b041c9899f062e070407790bf239d52167aa899f258226d2a41c68b29053b16345862d14362624305862f0d3a200436d879913ea12e4997866313ce19343618e870d6e0e04762920d0806107aa41c2ef05e6267c7aa89e6a90327d430586470c8a267c4fe947f85de12e48d0540989665022190c5930d71092e1258320a3e31adc32691f0a8fb0bcc571547b8b2e075a281c5031d8951e63578190a8ef1a3435854758d223ecaa39c56b00e951c632285dea8df037407085509c1705e40b88e0a9d27018402f8e92a8db196425986b8a8d70b7414454258d26092ca1247659e1a0db43b2426984d23b2477782671db509a6a35826d04d23b32a35cec304d63aeaa34c6c3280e1ae2a33c3d70b89518e00b805496d72daca318b6d0c1a2dba582cb6d160a08cc5765465845208b46284b6b8c4e18643098b6aa8c7187430b8db0a8c34244085545f9f02097aa2ec3650321516e10a85f504bd516634a8638a8af026c05484d0a8ab1284962545182ca004ca28435b861a0d6aa29c1b902c9514601083fea74b008c01093a4a89f04b46f850658192419211ec037048208f432385d692e72b344b981d1152951362d9862d0bb1512e10a82d904b93f6e0638fda821f00d4087400d8f26101c003800d0fc951261e2930aa88f1ae48cc86c31a29511602380490649510e1708262a883037c087543fa79a144a3dfc57102b21c4c3df48c789720f5c33188c70b891d3e22f8662817702ec248874ea84716bc3e187d32846171aa1ec58920f150ee0d68164a8730ef401886d0a86f06a48ab501d819206fc80e5435892a0f0420254338352047a08bd14f210a045a267c43f01921674267542da85a1de2a18c3ef0c8e2142a17c1531f8550b63b38fc2a85703e47b54321861a0c82a14c4e50b12144aa13cf790616136433c5425861a0db41905423a692088413b82b0a84318143418340a83f08bc9b6541d8c8e45242ee541b85ba506610e828883c31b140f051538052454a8acc12d22b149d60439074a35f1b1c8d7526ba4d649d28eac64923a9254e322895280eb02cc03a47db81621f6a43bc6bf10ed4fc632393f0a23b012488e4f7183323dc2895c0472255505e02f8f8ca3c7478c7e24a7d85f60be405648df94fa237ca02c6c10b0216a29f1c6c1280921de43b86b4993303cc7e248dfa82e321c46f90530e7e14541718c8f099206dc9f1855b1931505e28a8567191d505601a8052a827195c35b50b585e642d47d9507da0fa1aea63ec04307f929f653e851f195129f62c0919914fa0dac63881c107221dec3fe869d0c4a147463e4a7d8b0229f48cc541183ea501a0f6c1ed0d31503e185940d81e63f2aa05c44f0a9d29f60f78a7d11be07d4a03858303c6483c256906d0aa6157c64c540985ae43b2a03c383070202b2450c6c107021adc16b88a0a80b15f42d4540385720adc17c8288a3bf01ec8ef54018072015a9ffc06500d6121a9fec06700d615529fdc68506754f862da83e90bad33ee9f08cfb0ace34029fcc55b0ace245a9fbc5df0bb216d41fe53f58d060cea9f9c36503de065297cd2f90ac2159c69344e389be138c3b14e079c0e041496953f18b6e08e42ec51dd813a47729f7c1ad0ec543660ca819101ba43629f6c16101fe064a9f5c3110ec54fa687f8f4b00494f9e0d8818ca7cb158c57b4e958b623a5214bc27b052d4f8e2bc8856a4e349c4619855d18494f862ad855d19f14f0e11493c2a7bf159c57b53dd851a0e3a9edc3e909c213f29ecd3d919aa157466153d98ab2158c66053d78d5206529e4c06b27914f565d0856117494f4e2b18cf8a5f70ce497d8354a7a34ebc987539582c24e52142c2d105094f3e13d8358a08300b482053cd836a038c09453cb836e1d8a848c01f21214f261e28024a78f0b6c14453b1a7622e127bfc1231efe0cec9e2c2df04bd4f0e97590c11f7d4f0622884809e9713b40b08f4b277f4c2c2aa4f4b8a9e154422a81611e954ef60af8550a7774ebc34353b98f7618fa9dbc1d11fc94ed659493b384523efa9d8cc0304f6315a9d7c30f275d1fde01f87f6a75f0c4401244cf894a133a9d6c2e104bd4e769ce92cea75713a41888686a753021c24253a78d0a0ce2853d0a70a754e9618983c6a747010c08753a1824e144a06fc0df01c21a1a9cfc09f015207fa909c1e524254e760d9818ea73706440a18192a73306e40c843d189ce0f429cbc07b032138d60ef80ad00f638d29cac4ed0aa14e4e1b6900ea72314546b4538f89d611529c6c2d70d6d4dd630c9374911308cc44445cb8b960c529c5cc05271316bc45e538784ee1114321538597c208cc62a53838b5e18f29a8c4ad26a14e062ad937f8ace320a9bec55b18854dee1199379a3fa19d49b65249a4921ada9bbc64d0e7d4dd61198f1aa6e7186c3355371845a461a6b4cd690ab615746b04d699b02159c6b4532782920d42264c4c9098602b2914c559188545ee99392288b731a1c2dc917aa6df)) (q (ReplayFast.packedGroup 6 0x31c1698dff002e009c01b8039296a37c47b4902d1bea37fc6fd841d0e5e379c0638059085e37dc24783bb0bc61e343c887870f5e0f7c22e8e63261611646fe853d20311ffe256806b05c602b40db8de50ffe46746f6515d85be03243978de703363cbc02a8df5002a0eec12f85e122ba0472796c42b28c63cb2a7ac65b1bf553ce32e8deea9b31ccc3ca8408a2eb19846fd472fa2ea37fc0a6906529b237ea004c35702b500160d38047063e001437986cf1f62002412a40058006001439746d78bc210542078df700961b5aa78c2bb05a60b546f58df304120c7c12a87090fe553be0cd819d1bc60cdc6f954ed8bea53ae6ff94d7813e026c04e80990192538ca6b8dfaa9d336dc0748687003e0b7c2fd94d304c910a62148dfaa9cf10c42fb90c508255396008806b013214e46fc8dff00aa11046fd8431091a37daa71c0c7015953860b78164a9bf067416086eea9bb37c41988de28bc7101c2f185e10bca38046f593ad002a014242fc6611bfd123679a80b900961234031945b1bde3fb442f86f3033a067c6f98dfd0cbe1acc700545b8886249e4938df09fdb0aec15e82bf058637b46f5945b1c013cd620b8df500721054394d4cd00ad140632f8dee842b085410682af1bf6123c025828b1bfe3cd46f380b90a020d8c15b86a7032a1ca41cb8df08e5308546f680610406007c6f983b31fda0b1c0b286f10e523792280c215041a3f6c15742179b6e086410b8500a03b126c80e8dfca9b7197c6fd50cb8026432aa6ccf3529af19846f74f359be2535c16b80c51e69535e32d8e009fdb06740d381a31bce378c6f283311fd953561988df09e5704f479554d3865a37c21dec3c1077a37dc6fa842711f544de0309136a9a33cf432e8dfea99f09ac1338dff1bd2197c79e8dfaa99b05446f8545588e2515280ec495091e37e46fd806b203944960cb819b0332378c6f280e32249532e02c94c9827637c2a63c5e70776127420650c192823f0a212c42522ed37261b3807b0329371e97590c12581140628086869b7337246e3846d1b71531629283549cc7531473184671bf55316236845f1bf1530e1dd85e2a9831b9c3839158a97f005c20947298e7a09f2380c7010e5152f61178b68a9771a241a68ddaa9733d2489593f9801610127fccbef171e08cc64d4f959ff23e529dcc5610aca28d27fccff903a2072c5174ff9965a072451c4f95931226040e6895e9ed305448324f2581d20592772c0c928293b8e5798adf165d055e06c86e70dc61ba438387110e463e547fc8156924f031c48cc15100b123ee01c805491df15a42b58d5c90ff50b41c7487586d64bc2434c64510d121c67898f691e1921ae032806728b921a61fa93fe8a7321ac29c86190c4e189443a88690c8a21fa435d0ff0a7221ac313887090d714e42ae862710d5239e47788e7088e23ea48bc9271232156448b49278aba158c49a4915a7f2249c2ae89149cb30a441478e589dc30dfc8294e818c923c92733c29704f64ee43a24e2b84820aba491c68b11ff191c47848b186d6414a42fc78f286914e642f853911612276322910110ff0fb49ff485f9d020264032801100d2015429c920512ba21fc4918e6711fe38ac44e8647056a0d9c2b5885e9c5701ac032806905de09ec7158ee308ce118c7708f2f1dc9399e05180990602399c18154b7814602840998388a96b37a42e18df49d033a0429cc0990022015429c8050a96709ec1788ebca96313ec2004e819d022542495c645125552be0118021062552b632285d6a2930fd48a48952a9570adc80582b8950b52ac5428561150152ae2b285691995514e01084eb0aaa514c2a754a994b63ebc51754a79a06159454654a59586158456854a38c4219a2a50c5650ac22af29adc36726b5527ea4f855f0ab62a02a4fca83293b15a46645293a52633542b28a82a527157c2ac8a84a0eb4a4c2b2855f1a190f961f2845120e9526e227857b0a9d474e32383fb23a5526615b94978182022aa4ac5b70472254a463c61b118d40562c486b49ca3405435a401b803601a400880651ca204ca08dc0d30235082e102820b0629524e34586890c72376a956cafd188e08b45c0503d808a40f4200528fa55a4a3c5eb54918cea0c529adca7d26b5523e23a80c309421342a46c2bf04a13cce2478f332869522e0d39156a913032c15c41ed8d2207b21e4c0390791521e345868d0791508e56180f714d54d8e51180f718a94d1e185924b84f60d7a3a7c64f0e9e21ea8e1c36d1e1a0e3c8dfc277249545fe9a38296a1c70b94a1148298d1a3c92291c523142a262441489b51432148c50a89890c3a44143ea875d29113f568df85569f7709ec9b14ef1845a4412762c55522fe153a503c38f109b1934426499f802a3eea414c22f136919a611793788a4720a42918ec50b6619142eb83f5140e44a41fc83e70d16156c50784e523361a1c10891c28a473b142d994870a46286c4c48627136a19a44e3835121c60c2477787fb10023de436d92c10cca267c32693f11faa180a334c8290cd227f476285b30d16159c7788a070d0e0fbc27e8311061e21442ed8041004a520e3238f869de315742b38a0f09be281a291c5230cd327f44fa84b9290e262431486692342286a334d48713fa27d425c84cd1d8a26243148ef10f6e193433487e91ef2520c17f86472252) (ReplayFast.packedGroup 6 0x344010801f0f5e1ffc6fc82890e6237b429e80088fff038c6f281a30a161c5c068801f051237b41ab854302b51ebe0718de50042039c285871701a2007c6fe873d0e8337e475f8357093d1cf62a8845a8a1706ac14080e31bca068c19b8deb0092017c07380e5058a0084813850b1bfa1cf424785111bed1cf60d580e31bca068c02f82c5066e37ac0248281204e0064001848b0a07140c056450b9b6e124424d8df720c210a478442818032000c057800d015a129c6fd41ab81c6379419b8deb0032000c7008281015e00340568dfb094612942508df71bfa37e42a281aa893f0a246f641aba1e640640d542819c02038c6f281a306d60cdc6f5804900be0b140688021003e0a246f6820906ae1cf4140863b1bf2127c813871702b614f439886bc893f0394071849f093a37f42858df68e7b017c16280d10e821cf438b86f102b6127424c853d1bee3d5c6fc4337a9aa0cda3c3c5fd0d0d140e0648dfa866f007c12e42c5858a0aec00f825d058a0cdc70082cf1f2d0cde16282bb01a2007c3c384a7096212cc2568dfb1bee37f46fc87af04ca0c7479a83371bc650cc7a79434866f007c16282bb0f5e09946db80e7066e37cca0d85028f5f19543c3c2c50576006400f8003015a53b412f47718bf61a1a162cdeb058a37b415d8709803e0a22350c7af0aed17fe1879291255115d616b80ad060612cc46b4503858e37b221ac65b088637fa205c4b100060b5ca7180110a72408c6ff42bf8bc217946ff84430d41094e16b8fb6842f0b5c32c41bda256101204ac6d51d41000ea6680031bee10bc04a400d81720862001c2171bd600346f181bb1be60b2c0cb81b51bca017c0018dfb035e379c05c81bd1bfa012424790270f5e09362cb85748493105c82541e1882a110c21c8dff101237d204ac09b00b100360018dfb0e5e379c05c848f042e37ac0248197013600346f981b71bca017c04a8249282e1bcc3c7840b082a0782124c095000637ec3978de7001a37cc0df8dfd0b2e123c10b8deb032e0afc6f78927082a41542054095801a37cc0db8de500be000c6fd872f1bce123c05c82171bd6026c2f085e50bce37fc700848d088637e40f08f8d049a09243ff400d800637ec3978de7091e02e410b8deb01360b2c00285e51bfe110c48c8df08007000c6f7843f124d000e0018dff0e5e379c10b8deb032e09ac15f80b704a6105421584351bee37d42f283bb001a3e9404a4253842e37ac0018dff04d6026c02a8017002640a40018dff1e5e52d402c80a901421354a2b892b167a14dc8c640038e5e379c10b8deb1b6e094c6f782bf016e000a129c4410152026c053830120b2135478b94568007110404d800303c304ac02c40038882085c6f587091bfa094c2ff805f000637940da81b71bc637cc281831f03c11c2638481bd1bc51c260dc8de5037e37cc10b8deb063e1dc40f0c70903c1094e24d82531bed07866f982171bd63cf46f482050882026c053918304aa099c2f08df100b237bc89a905903c218da2ffc441042e37ac0248197204e3d343c385ff1bc51e1e04d94ca8deb04ec02c45ff8e5e379c10b8deb0a0643440db911d1be5140e0cb811888133da46f84253893e125c7008df9079645da04ac095042e37ac2f2849b04a637f40de81bf1bc60c7c6f9426d816e08663978de6842f085c0538db70a0637c210bc09b042e45742ff421784da37fc10b8df71e6e1bd43c342179bfe09b410c8e01042e10223c3c5ff1bfe09b418e872f1bce08647008de31e6e04746f780b70f0e3e5ea698df29e6f0864700809b002a015421f94f48bff09b410c8e011bc6026c05385ff1bee3cdc2f0825f002a41a22ffc0a7042e17dc12f42198432029c2ff825f04ba40b42fa86f59bfe378c397811d1bce37bca278f6922e917fe04d8015299a0142204c11d29e509b6053825d01360054028852500a9086604d80a70432378c136825d002a0e86a64805084db537410ccfdb0136029c12e80151f2e029c12e8023002a098c04d80550432539c2ff842b1bfe53d47004219814e097400a809b00aa10543978de7289637b4030820d1bd2098c2f081971bee08642fa8dff04da37c46f783a11bf602e4247840b29721e441638f4d1be604640db90d08743029c12e80150136098c02a8415289637b4030820d1bd2080c2f0804701523cbc6fa90590dea0eec0188409072e0e843c682b70d96192486884d30372466210ccdf7014e097400a809b00aa512c6f680610432098c0cb8e01093a0b2430084150e5e379c2208dfb017252e27edcfdb0bc2026ca3185f50bee38046fb8f3722bb04ac86a4f37893a026c79b8df5063a1cbc6f380a729de37ec220805922ba37cc3c380b71be237bc1a19058a9df12741dd80b9082e1e1c2038df30f2206dc0df8f4d21a250cc6fe546384b204546ff811d1bde09b46f48037048216cc11e8f2f22e93f6e04d80a7201a097c1318de9002a014402a84431bfe09b46f88def06863f6a8cec3011bdd40b6053825f0bea026ca668dff00a23d4c01b9303296a262a80cc7af0f21140e19885029cc714246fb4787832e0b3c24e912b1f3601840038ded081a178487c45e3863a097208ecde30e5e379ca7780c705a60c7412f85e10bc6014402a812b082a10e421f842f1bea37ec6fb83bb091e101c3c88f4d0239178e3978de729de)))) (q (q (q (ReplayFast.packedGroup 6 0x2746fa8015082e0eec12f85e1080d025632d8dfe811f53846f2405b8be6196200cc3c3084900260678252800b00841d08df700b63794002848b093612546fe8df90a96116a002c219000a039c0768dfd02b600646f583a11bee00246f18047058a0344009819b1e921bcc095878f01c5001600c8deb074237dc0048de3058a047404781a71c02179c0028df305aa0b6c6f78ded299e197c7d08dfb0e661e5487994c71bf23ca46fa408f815600646f580ed1bfa0e846fb80091bc60344047800d04da37ec6f783bd05ae0b4408f8e011bda1c2c2f38094834f00646f580091bc60b1406882e305ba37cc6f681a7063e404a08ec0191bd603b46fe805b1bca00246f182c501a2152c6fc8063023a078470082e31be6069c80041e1823a016c6f280ed1bfa152c6fc853d003237ac1d08df70012378c16285e7000a11346f9863b05b637b208ec0ab01da37f40048de301a2023c006826d1bf637bc1de82d705a2047c7008ded0e0a1e740f040198032047416c8ded00c20b141698def04da00246f182df1be6069c06880131e9204ac36b805683c3016c6f283a11bee14f42a587d71bf1047600c82d31bde09b40048de305be37cc0d382d91bda0184197401981da37f402d8de501d603a40048de3058a034400f8db702b60064700877101ce099418e86cf034e53a46f9401983c2016c6f280eb001200840098019003e36dc12e825f277617c408e8500849f165426041e181da37f400c80031bf6129406480ac82b7006400180af001a02b42528dfa81db00241d0856f00b63794075851281cf007c030849e81c7078402b405b81c6016c700801900060b5c14094e300b638040048de30342017c1d08df7008e0b1424584ad094e1be46fc8dfb0f2a03b2071c05b1c0200246f181a100be0e846fb8047058a37bc13680e70df21e5407184ad094e37e46fd80ed87823cd420240e38012378c02d8e011bde038c0768deb063e37cc3598dfd04da0684162805f008e039c37c87b9004215dc29e85450ffd039e0048de301da37ac071831f1be6016c70083a11bee126c3598dfc81c737bc07183a11bee039c6f9901d1bde09b419b40e781c609b40768deb0012378c3e883a11bee006400184a881c709b402d8e0101da37ac0048de303420e846fb82c501a2008405582e305ba37cc6f6831f06ae039c404833680b703b46f580091bc6068402f83a11bee127402d80e31bdd016e02d83a11bee03b46f585e70012378c16894f11bd9016e1d08df701da37ac2f380091bc6000c127805b04da056c6f7831f1be6128c6f8405b874237dc24e80ed1bd6179c0048de30342017c02382c50dee1be436a879504c237bca67805a84c300246f180ed1bd609846f8831f1be6093c00184a284c30e841bb8df6849f0e846fb849d01da37ac2f380091bc6068402f82c501a20c74367815b874237dc0048de301a2006400180af001a02b46fd84a5094237f43e58df881db007c076815b04da45b46f7415b82a603b40ad801f04c20cda0adc3a11bee002400f849d1c020b84127826481db007c07682df29a60972076c50b0bc237cc0768dff0bea056c1d08df71c020dde24e83378012378c02f81a101a20b14367415b874237dc700849d0012378c0d0805f008e0b140688021003e0c741bb8def04da0974a2586f10df202ac6f687130f2a0d5c0ad853d08b637e41e0840c81db054c1d08df700120064001860b01da0b8419b84a98916123c281433780120e840a9860b01da0b841408de30342017c02382c5204e3d3419b87f281db4d84300868101d9128e1cb838887430e8420780130e510ef60048de30032000c7a280cf1be6401c18f8dea874300841d0842f08250e860048de3058a0344009809f091612bc25484a31bfa37e46fd81a900c600347a4812b20b50dde1698337803e178a197c2c501a2007c3678261863a0982127c31123c9039e38c872d0e861c547d88209063e09f412782ed06ed0026004809d00260e82071c26d0bce42246f4865f29a237ea02dd1071f81002673180091c020cbc00c800300b602b405783371bd6038c6f2805f058a179c24e872f1bce06643c9910880130064001805b015a02bc0048df3066e37ac02480e31bca017c07382c500421acc6fe81a50e7a37e424b85450d42409a197c0091be60cdc6f583bd065e38021dec0e501ce016c00c8db7066e37ac3d78dff1c86196202dc0091be60cdc6f5804901c6379402f82c50032027c245850b00b60ef46fb832f1c0240dc25984ad0e8237ea197d4cf065d0ef619b8deb0a161c246f6848b013e01240718de500be0b1425784a9096237f46fc8e01034a151437c87a1077a1f62197cdf1065e37ba02dc7091bda038c6f280e700b637dc25784a9096237f42ab8df91f32380202dc7171bf60cdc6f5850b0e1237b4245804901c6379402f82c500b6380425984ad0e8337f46fc81a51e6a3e4202dc2090916038c6f282c500263f042f38733226e1e540d2805b1bfa0f042558df88e2f142c3848ded0916027c0048df3066e37ac0718de5058a00642519037094a37dc7008dfd0bce069489b450b801a06ae2048dfa80b7122c04f8407082a016a004c0e31bca034400f81ab0a161c5c00484b3095a1d046fe480982b6125429e87ff88b637e23d7c00304d6538c6f740098a161c5c0718de50346) (ReplayFast.packedGroup 6 0x1474829851518424b6461d84b9185e1e841b581c1117e50447368c128f433a2c9be47938c4e2c0a3a8c6b50c9a147496c82dc8e83414c08f873e8e7b12b439f473383820b947f8472f8a3e315a395c579188518461c286b68bd316b430885e88e5349f440647178afa4aca38ac233221d1c4e322845107ce121a385c4a709a91c2639586e528e640c20a5c14b00b11be62c593bc8def16ec14446f5808652c2379c0cb03fd04de30b81368daf159452346cf86760cf416f945e8d430bcc777449f893e1ae2300c64d202917c62b28a4a8bcf158c5dc45e58b2a49da2f1c30d0fe9172e36d87588aef08cc3e78f792922171a2abd4a316310d2e293834a8a23152c242450d99a61584671450b81e603dc54645038616172a280c583095f195435a44a987da51c224fc6c307660ec4a0486b682d705940b581b90a9d0f5624f83d51691128e04e925c87ab43d424f83d51679127e8c590f4893b0d0c755448d90161ae2230c1910076063a226c041007a064a220c099014207f221dc27b25bd10d631f8e4706b110a630f869c884b03740b3408b817e00ec0454005a32a0012206c57f2779102e0a38ee4881300dc02b4407a142176a1d0cb5f0b5e2d6a138c6271f663fa4138437787ee13f21abc5b30c5e4c62146c32b187e0e84195828d0d22324c7438b590d1e365c1ab86bd0d2a0d54203833b0a1a38441bb440786560a343488c931d0e34341d08a0f06ae2d6417986270d7a164c35b86a90ce24fac66a83bd158a4e740778f7b062d0ef60e480f323c50e86195828d0d22324c7438d0d0d1e365c1ab8b5905e6189c35e85930d6e1aa4338866d0d3a1fec40287cf1ef21e041d08c3f1f5e0c5c1c98d9501de070470893eb031e146c56280f91af10e86146835709fe1af21bbd4a31b290d5e1958b5906560a343488c931d0e34341b5862705e6458a195c28d0e7d0c7e0e48e6c85b30d9c0c742c59dea3bac1ab8e9a851b193414682c505b20c7c1bb86c306550c7e3488c9306fe343418f869119260dfc686836b235a19921bbc2c50cae0a3416c86551b3219341958321228224d4056866d0fa61b6c31f863d0cc609dc66a827b179a431c2308d62866f145c935432f891212141e2845a865734348a086db0cca0c7e1798b5885ef13242d442d98d82195432b869105b2160428a905305ee23446448c6b070639349bf42f7a0a614542c086c111ae0e1c4828d0105ee383c2b48a8e85ef24142648cfa85b3193416c84b505bb467c33142d98b021b048cc85a906d60afa162c28d0d1e1a4464b8d970d82160482988d706d60b8c6878659094e16a415fc1c11cd90a3634786250c4e0a345ac86250d220afc2c29199070e147463b42bf8caa195c31386250a72160415f8f1516710afe3608e0f0a2a1474697828f8ad22a7a146cd970a3a34fa140c021002e042a136c0f501ee298a068c0d11c6638941468e3084d71a9c35783b084cb131c2444261835a5202129c1b90ec509463638365126d0866184940c842b40cc18a42098c9e185433141e18c8e17720ebc2f3227d06aea5285690aca36220d3c0c30111056e32493a88277193c2d88e66823f0b8c87740ed86ca0ed2073c03520b503460688ee705223b1a068c293051e3b0204ac1b727cd023e23a90b3002e491a006c0b920ad00168c48d4a8007023c2f080e7000600346f7400381ce023c2f080d11bee025470080051bfe14e400180ed1bf6129c79780ad1bea0b8416e8419077637ac6f6826b1f4a3e82076c00510bd023e0028dff29ae03446fb80051bfe03b46f585e5012a380429c8003001a37bc330826b1bf6129c79780ad1bea0b7420c8ded29b23e82006c0d11bee025470080051bfe14e43978de70006002416b808f060637ec0568df907160034247841b09660f046fe8407033e165c3c8878f0e461ea40ec84c10256438408ec03900a103b60688df7012a38040028dff0a72000c17093ad01ce02b42538dfb042a19848ce40e7800a53aa068c0051bfe0254700840b1bde0344064917481a30254700840b1bde12c40028dff0a721cbc6f38003015a0aec17082dd05c637ac6f68df304d6082406885e104a23ec43a882f71bd21984214902881a30254700840b1bde00146ff80d122e9038e02a90c5297d03460648f2c812b06ac04a800581ce38040028df7086245dc00b8728800b039c700945b1bde3fb42048dfb001a1cbc6f380051bc6066c023848f088603b4095944f28023d646fa8de9082e0474379878f01a2038c15f8dea823b01844338ded04ce37ac2fa90f881db1cbc6f380051bc610246fd800d28b637bc7f68443091e066c08e80ed29710476a2d8def1fda00146f184091bf6123c3978de7033600342218007037a03b620b8df5299a5002073d45b1bde1024a6d4005800a37ec22080c9299500163978de7000a067c6fe85111bee12348928df8800b00143978de71bf212347314005800a37bc3978de729ca000c0478e01000a37bc0638435027a0162047c4ad05ae538a002c005000636dc0478df71be210c409d86f50252015c04f850f0656005c2f7408f811e37d401c843b1be204ec02b408f891e3fb43978de7001a105c1dd85071bfa165c6f8804b0e5e379c002800302763ed46f98405071a1e443c787230de6075c02f808e81c7123c20b880681a3123c02c8f5300ae)) (q (ReplayFast.packedGroup 6 0x5e475846a1950246348c7861d168117ee20083fd0c8a44a2218d20f071106f62b38d2c800f52e400381bc847b189c3504121969618746b940e39e2213f2027c439041a038c02785fb0862083401b91a704be048412080a3214208f22fdc04f01c617ec8d3820d278a10e40a893f5047917ee2fd804f81c6013c8354e6b8d82504a599c6870bfb13b427580248bf710e41068431806e09042d9823c81c700dc028809d201a10e410680e30bea17ec11e40e38862038c2fe4431806e014404e900d041a10c412045fd806e014404e900d087208342fe823c84cb19241324aed95da0bc459944658f9e1f7446d846510f5399e2b19282886318bc8c940e38862539c2fb802301c6027412f4e6380d246d272cc09b01521352726c45f0c79391e904909925bd390e0cf81a91cd5012602380491ce53906573856115c5058e0b1858b10ad38ce2b58567153938c672c80028af715ec2a94e258d6e502435c4e01819e13526ffc0870c9248ea6fec4b527c537ee1108fbe9bf315f48cc4de3895a1152567c385282525be0a9896e84db0d9c567826d066e378c9514df785e60ef26f1c26d159e0d9c6f14df5839244426f9c36d20a25092197c6af065d37b60dc81689bc714649354db78d2244e255dcfa91f890cde6f183371b6e3f143ae880525862b3c1b38ded1576159428b8559153d37c625d866a9bdf2b2c2af8d949bdb09b4567836724d6145c550855f1a7537ae338910a9bd306c41904de7818a40a26f1c367159e09b494e433784da2b3c1b3929d04da2b3c1b18367066e41d2214d4a316510cde1368acf06ce0cdc2144d898c5e44a255dcacf04da2aea214c26d0852146c5678abb86ce49aa4b7d42d072110a656783670d5225bc55d8de31bce156454f8ac70852187c4008e7b0db636226f3c96f157603bc1368acf06ce49ac2ac8563223e2ab26f1c367157625bc567855912d92aee2b2896f84da2b3c1b38abb141e157c4b74abb84da0d9c8e780ef159e03cc55d8ac509ba13f46f18acb07ea37962ae8aae9bc70d9c1368db701e62a84185861f23fa08bc51c4db7959e0d9c13692929b130dac8f84a8f8ab62b22502cd8912c12126424855f0ad22812540c619231d25ae54785690abe3402136c52104d922c6655855b1959202e2c0880a909325b42ad896a84db36dc28a851d0a3e2b3c354826d109215a44588a81140a28344ea89f102aa3f0c3b487fd25852a060e480f31502157c6c04a8187221de43bd8f790ffa426a424c569183230f44d885810d7207241b586251cd909b628a8acf06ce09b417bca630ab62982136c51f06ce14746db8515159e1aa41368a8115862a744b588491572160435a86b906160b8c1b58de305ee1a6c3fd88051ef21d9c3c0831506b20e441c7822104ee070409682e50b521b7c15784a714ea030c1c380ac85ef0dac17188490d2229d41c386251cda15740e082f71555378e7e2875d100a4b0a136c5950ab62b244b68a83051a09b44194db78a2a2b3c1b38363151e14543548db70ad234044f28cab01e6160435c830b02aa3f141b58fac9b6f1454605855b18112a3e547855b151936262b489b09af335e4a1180f501e630f26bcca0d12ee03e44de4d4b8a362a4269fcce30aca2a22687ce791cde170c73a435b86da0d6a64bc61926f12b3e1b383630d5216248cd86b9159e286261ac5690ac2299232eca610aca30d232dc65b1d4a197475a465b8cc2196c7544c778d061b3a62bc30b045e4432629c30b2219313e5aa85691479312e514856915f12a46a5385690ac22a42621cacb0ad2360a567c4e50d5a1aa42c4901523361ae461783850a9e12b483b8acf0a252a1e3958a8701f23342567c5f90cb128660db848c858f0b2c1638eca8ea31d4468b8acf0392286261fc96915160744550427f857a09fa61dce230a9d30be272858923361ae43438c21836e3c92609c8c31803141c83b885697e713942c4919b1fb241dc9228512969319fc3429418967b164486d4b198202041c0124b0388a2514a523c36524dd16860d985a09233007c48c49bb86ca477a49bc49522311c2e067870a8493123c124432b8b2a0caa073c14701cd1406360850081170624045440b887e102a0b6c1b502d924d620b906e924f0d8ca01491980263d2a482c30f255122fe3638e40879b0f0c1e684fc8dff3ba437f914c8faf02fc8b2477780821dda3e8cf890a3642c21cec03f078a11dc1ff4395872a0e723c9c54b0e6115ce2b982010e39106620c94c285bf191426383ed0901098e16f82628ea31d440e581d1152d1d4691c89ea8e571cac62593370fa2315c3c987d70fa2315c3958c4b0ea2304c0e8869d1002200c36d87c90a2e308425e859b0ade39ec331886786d6193435e485f85ca12d433548078b12466c916917311851f5e3eb89ba8ea31cac62592290d861f4462b880709ca16242a88c010d72235c0a9836b17e61d443fd876706b520260f583b8893f1b0c24f4807985e1cac2b18c4a8ea31a443a847ff841e51aa3f9c74b05391f660a985548ea3481c904869718421d44629449d86ca12723ebc72b1896158428d8c3a8fa31cac6258519266d07160e287ee8f97096410f47af8c9220a2397d0df0d311cae28a8c3b0ab61cac39747a18b66254a397c6c10e5d17a620b85e88ea318649028c4e8e5f1cbc3a884b50b52) (ReplayFast.packedGroup 6 0x20c047824b0d7e1a2415f8f610b123a2c80a8c2f10ee17b432c42bf810634f415f824b0d7e1a241a484e50b1240546178c01100e0f562fc85128497023c04182bf06ca34f41ea85611a8a2434125849f1ec20e041bf86bf0ad9092e1a2824a8adb13942c48e8b0a4e40548cd86590be650fa1eace1b0af50afe15f83d508cb15a42b08aa087ab0afc1ea856119e10f5669e8083011e0afc5da86bf0d123a042b08bb3202a351c326937116750afe28f808284973e9463c41eda0da154a0ded1af00123cda047c0830a3e4be2041c5571a7a023c0de80830496162469c81ed057d0e463248f5483db244c0f6424b849634e415fc5611a91092e69c824b0ad22aa2125c6c10afa244c3f08cf718fe0db41258bb71aaa16bc13d8fec84971b042be8f270edd07ce1c7817584ee0b9443c4083811e155c69e81750106162446b8fd90c32158463c86910d2e1fec6a385af21ca13c42f140839a7a16240ba8d3d037a155c047824b0d4e440435486a50c3207cc6768d31057e31d42b28a9d272a0e44338868f1a6a139474590a7120a4ef420880250106306408891fd046603bc1108baf27ae5224a5543918c323064185811123fa08cc0778221175e42fc3998ee483e7023c0ba856119e2186434e88050f02200436d81f323f6219c1c7424b84963f6a15fc30d1e260db42b287fb100220147368a9d0ece1b6c3c0859906b20e3c787827705ca21e45d7424b84961ad435c864d06d615842728e191a8d092e30c86970ac2200467886db0d6a19348fd81f385e62cea0bacd3d037a15f470d817503db22fc60f81ed098651a20f6c57d11ae07cc9f141759a7a023c30c81bd0aae07b467681750afa3e448cc864d06d6139470c8d3682eb386c2be859508ba14f434b87fb100a1d9c3c0817518ea3e448cc836b05c60e1c26482bf27c505d6186835b06da1b7c7b8839101b205d40ac87110ad907b669e8557037a023c2b4824b0d82386c2be868f0d223e448cc864d06d60b8c1ea8387099207b42808e0f1c3a2a9a0f6c1ed15490f56360857d091a29c4272840c84971b042b4857d0c321a5c40086db0496433435c848d0c9a06c46fe86628497186434b88010db6386c2be8f9123320dac171838709924f8c0e0824b1f5239b4545424b9c363e442be919905c60e1c26493e30c321a5c3fd87cf04960f4c87291231aa1092e32c844f266a120c0c1906c837b4be40de8d39011e1864691890b08ca1b0c2ab8d3d0afa235c63a86910d2e1fec40087f90f9e1b6c3af8e3306ca07bc8d78fa9096a34d433585c505ca0ed41b5824b07a906f697c8d3d08ca15f446b8e1b011e155c0de86190ad2159c6398857153511960478d3d196a4be46918d391c6615f430c890b0d3a1fec40086db1f5234d42328d36996b4be469e857d011e155c0de86190ad2159c54d8ceb182e4dec5d6919906ce0dac34e81111cda1fec07781c10ece50bc0c74aa3888a41c242bc6910d32200436d8fa91e9634aa047cd3d1a6632d404788571769243e2c488d690af34cc487857d1fe2235c45f8c1f0ad22a8c1b281ef235e32ec81c847d10ae31ee0a48194983f1404a34408f9a66023c5dac5611a89023e2ab8c1f1a7a32d4699890f0afa1b042b48aa3011e1f868cc8385070e13240f6ce8b1c1d023e360857d0616353c679890f18f61a440f680050a02433435c848d0cae06dc2068e0f1f96154c79380ef011e02520f6c36d0d220c2c89c87e10db207b4077815305e2070416c8bb4996b34cc2b38d288af715f443b922d117e0e0ca3484c925aa15ec8d7906c8aaf155c65a851f0ac232e20f9c1f310ad3fc633e8fc38afa526c45f9407233132ee45f91af04a2130ca034557997632f42ab8bf69f630a24a3582db0d6d34f67e18d3d0a3e4d0c6984fa5983a2cec6a3861d267d3e8632492309a7b34f47d8861d0ab62ce269ecfc31f423e947f8855b1a7a306c5d8830b267a35027f8c6890d7e3a04147c55b051d3fb6186937708693fa639f864d1f6d3f0e7e18d331fb734e47eccc1929462cda7e1cfa50ab634f46a18d410c3215841468c1b0616439427a91389f83192404382b69f6f1b6c87186649f6b09ec7854fb18ab634f2404c49f07063a9453e88089f5b16047d4c6c1219a14048cc864d05c648447074fa7a19e1a1a7d2c55b196d3e867d08d250ab6348a7d0c55d0ace34ba742c3fb1d0a13f27ccc1f127c53e5e1788ae09f2315f4866485790ae4f344614f8da1ba4b727bdc37f22dd1dbe9de848c8c7f1ae435a836b0c9a0d6433a863e8dd74fbc0ca4291833a1cbc97282cf092602e43b7427d8c8a1222038c02b0522081c03886eb04f93da606591ca9e9716b490487fb0f9e178c27891229e8b0c2407791389e7b18649bd4f378d8e0d947d3483381ee20ca79ac5af283d3cbe34690389e5b193c98d4f29891e1012773c6131dcd3c5e32388289e130db49ee8f0c9dcf1a3c7734ee98f9e3de4a488fae9dcf193c3974db7861236da772c367010e192415c4ec18d821ada75fc36d07213ad632786628b8b16b430685c49d5703dc7e24ea983d64e5a752d407093d3a8634186850c0a4ccc9b04e7585b62d22739c64507ea452a737c0eb25f939367268662841b16dc10685d89cab4a3c9564e1f9c3e05dc0b98e549c3f000c0b88e1e9a9b353491a8db29ae71a846ed4a819c7a))) (q (q (ReplayFast.packedGroup 6 0x32062b1856119011fb67ed84e5272a47b2303c7ed0c0d32ce65985650ad632125a3d0db1916159453a4ab19cce2d1c2b28a328aff15a42b38ab083c7078c2bf4ceb80820092659ca730ac629e2641cc83190215ac53a4c838ad2159c5394c43a942310a59fd0dd27722d3a125c24b167d31f61fa8e7286270d9c32383128e2f408c15843139dca0ae404093f6817f02fc15a424b8626145412543138c4a013c63e860b0496020c60b871709be020c60b85b30d1a43c4a57891906263e048d19245287931f6125851518f91c5e828871698fb1894305824b0106305c54d4c738c9251da610c57d1842466260bc5b3205d2eb62b5855f1905162e26e854f0aaa3dc42c58f24966f2b1c2ae8ab08bf7157c6b2424b9fa616cc125860b25b6189487194848497092c3128627166d1196345864520710a3e545815f0afa1232125d2db1fa6092c312860b0ace43cc34892430d3608843fd880522521d9c3c08645175a33ac7848cb28497092c3128fd30d160a3c8778d6d0c8a305a147c24b0c4a3f4c345804f0c160a3c6b6864508ca0884921856718e511963458d6d0c8a17ea147c28f0442490c63a428fa252191497c424b8c4a14e4232824b051e15f445f8c1e8bf71a2c98193a50bf631f401f93f2a1eb414c2c088bf280d43ce027932ca1df158496b50e38442013c921932c982f159c60b50e19912157464050df95f2490c58750dd8ad2158451c45b989ca16e286dc56924c5434613d8870811f1b0404741398d220c2409c4fd38d2a1a820a1c1431fa543166068563180d1cc639886b498771a042be8c3b1f21429e2b3909b8aba2f0284cc3671c0917962f29356a0d70f9ca56505ba1f2416a155c6470d160fb481c82ab04c930d653e81f506c60ed2580c03d0082065232ed21303290cde61a865c84b3189c580404f866e145c19b851d20ae0cdc69b868b0a72182c2d9840f2756440c12c886f009d41462b185590c4a3492203c1030212101a2ebd43d1c46405219bcb3f1a6e1a2c29c85b327560cdc26e89050bae38ce1f490508baf16cc30593030bae520c719502f87ea52b219bc6250c4e2cdc19b856116750cde3128627166e14e469b86c11dc21404399901920d61604360868b0c8a40e426483371c1e0da2739c60b0c8a39cca388103205d4226345930f0b6e4fa26b6c6c71e4535766ae8d6d0ace36125a9c61316a5038607093a2a0df41bc5a1856b146941be2b48567146541ae2b38b349603184c580498d8c262632834c09d2119416e12f82d30561415e313861316cb2d942b08b52967f189459f404f809e176a719c68b0a7238ca82ac6950a7541462d983fb1e9540c60fb85a88aff15fc2d4502f8c164f8434585390bae1a04719502d820613f2813c1250681408e92682b4a03b4ebc878420d8d0608322efc4092802177a106c33d067608349e25019870e161435c4ab38ace2aca6bec5590ac235f26aec5610ac6357280bc56b1ab5404e009808c9eef0d947bb500d89ba144a803d18109563f02800c5671b053fc60ee836502be3fb6230808d28b93f6e27286f89fb342bca2891809f83137c7624fa586ca06527d0c5610ace2d1a7bdd29715f53dc634684df0d0d3d2e3468f1127753c9e34283350a253bde13682b69c73156c2b08cd49c6f15ac2ae8ab89c671ddc27e4e1d82f63f12394c4df0e5134de30c8d369c33235c2598e8683e30d0c7bd411f83e2047a69bc6950d42147469b4d458ad2156c5634d379a8a34da6fec6570caa02b26a8d2330206009263fc37f18fd353e2b0853116a11ca634687289a8b189c34a86a10ac2145c5a84d3d8ac615846ad4d378c4e2d8a69ac62716a1348e2b28c1c98eb31e42b08c7489cf139c2dc424b849638cc6914d338a5a0d42698c36720c534ae2b285151a9134a665c85631965349e36381ef01d92a7607c9138851f0a3c54e85690abe34ba67bc21d050d1f6622287d899e71a347914cf184da51da676c27b269132ee0e891d6996b09ec3954c7f8686127a617d46d0d6d30663e687bb26912a863268f9095372a6c2b585651a4d2a6e55085631535304e2c48c1283ef027c05481f6980316440564bb586164cf25d7c6c307363892553caa708c6117c71b4aa79dee11b471c4aa586fe52dca034a8ba7961d8c2c2919894e3164425746eb8dd6064a3abc75715e927c69e583210ec5244e9e580ec921b50f480a84ad2371242e3b1945c90cf0e0471a485f8b0a38d242bc85f223521569288f6b0442202e07787108fcf0f4c26cc4d912391f8613d864f25be1f9c98d476fa74a0ffa2e4c5c90ef51d5e1198ae08e670e1473547179a4e157469d4711a17e496477246df983a158c60b45ed85ca3b922bdcf1b0e55020e2bd851b0105178e1b38fc0812b4f5c24680950d7115ee04184dd11d6020c7a984fc8adb40bc15845579c1e077c80b80ac869307241c942bf8afa252c9c78552849715a42b38a9a811f1394829840d1015020e2ab8083011e092c69982bf1f422ebc69b827b18320c2c11988550e924bcc59b42bf849634cc04780830aae0afc69883490aca2a721a4cced0d7e1a247408baf05e234dc60c8233267645fa15fc24b19da020c2ab8d3d0afa466429b836b13e20afc54e8c19039203cc3ab42bf810634f404787170c9a092c6768d330d7e1a247408baf1a6e4dc459b424b9a7a) (ReplayFast.packedGroup 6 0x1a4434b87fb0ece3de428b8c392307452c3488697100a1e043fd87dd1ef221548718afea23b04bc34886970ff63de43e79051223a45de02c88eb018a372288ec517025e1a4434b87fb0f9e3de482887dd223a27a64f48d04a2eb0fac88d516d9a2a47bc606511da1c644728b2c5691811458e7bc85151466257ca158984946723d490b8a348a17479c28589e494531a5429d8a33145245762b28afc94673de49288f6b044203bc8a48a3311ea15ac4c14a339472158c519514d8d221a5c3fd8f79145e035c52d85651819035e95b80d6945f260457988f5145d452e65d9141242e2b8c89e8b1aa2832b6c89e8af0a27f042408190a0997725fc868897897372ca44c0921715e52c8673d9298923b2bc44bd8cbb15f91d0e09786910d2e20143c087fb0ece1d0c48e8b9b16424edc66e5137a2364f240ad4d3d9a7a360a89ad3df15f144ae1178b75130a23d451a51258d221a5c3fd87cf220a236c3ee87f90ebe1d9c7bc8031a4a62dd40185123845e3dac2858980a23b16bc34891030a2e446481590c4a2332ca42b38b26a20716bc866902b2716301a866cb2727122c92828d051165e2e9c95b8c0ea0a3441456fcadf1dc608b45bb485790ae3b927fcc0f702213fae2b08ff89ee7357c2b18d869acf145473d8d669ecb3d943434aa3954646925fcc56117f2303273dc9191fb650f42c4812921992fe690b89e696eb3c4c3fc8691061213c24f4c12f0d221a5c3fd8f7913d2485c607491da1a20db473d8bd68fcf04bc34886970ff21d7c3fd87dd0ece3de43e788db220a1f9c5be913d17f51f9e92980308da334145d092531811150609786910d2e20143c087fb0ece150428a80830da21d0e4d0913d13b51b4609786d120a22e6a368d0d106da3dcc5eb4541825e1a4434b87fb0ece1f9c88185150a822e0489e8bfe8a8304bc3488697100a1e040e891d707260bc45ba44db97f22dea06bcf6b133203cc5224031806242742d7869106123dac113891d288a0efc06b800f0da21d0c26d853f0a824e0c84b835b05923faa887c4bd1ad530062c98c009527303c47a8a92a1df2fac646937b1715128e2519092a1c74d742d790e5175b08841e990f294e72eb4539855d14ed437652b856517dd2ace1b68e7a955b495487149e3a1e62fa20bace4702ea3b9a10cd2432262086411080ef2292278a4bac72b21ba490c8988219044203bc8a48974943f2acc5564971a1de29ba2e0cad3143e23d439544d9a4860f4c2e084d88bd325c491f91c91a29082632785e904112cde70d8b369d530d8c754424d89220932884c0b9221124ae835892a89f318bc98040e189f20382885c1b702d1168606685a09233008448c50198d824062835c5b520d51386270936e9fc70ae4258cfe3056d016e258805a82af068c0ab47bf834a1efa10cc691043102de05b94de801b067c006424d833e0932884c19f28f5441e0319438a207264c89e89a897f344f45fc510186d63b02879c5e3270e49d25cecbe9242a3b92565c36d173925c6549897103a22b2a877ca7903a2258a871d1c514c9437e3608a068fcf1a743fd8f790f9e16bc3f388daa1bb04bc34e87fb1ef2268c9bd92af15a5268e4d18a52a1b7157c6134a019df23bec20b8f0092eb28042b58974a19b49148064389815602a432a850107121af42c68d58a00f3f0422a80a90226401a610c6851842252a7ecc0a91fb119e632a8ea489e316bc87284f10cf116e687f85b885230a441c7507d8ab215945634c89991215a42ad8a76991332242af8a7494f729ec2af8c94940f20143c088010db60bc4503931aa0af32342b08c9a9eeb3dd45eb50518d221a5c40086db21a23c3c25e8cdca05b29042b28b8e9cdf33242ac8cca9a9f4bd493c4d37a68a360a69ad04d0b22501a58ac1ef27e60374a2e42d98d0e037c7374259820a0b62125cc8f17d62e2c9a38c5c825f184c3138259009e2c540278259025e092c3138d370a5248145878567161904be309862704b2013c58a804f04b204bc69b824b240a32025b1ca150aca25c212cc24b0a2e096431386190496353c5b18d348273158462381391429353e12585351a6b096431386190d2a34d485e813913152d8e6a78b629fe315845b14fa1941215a44b84259825e0962707d3e515f92d4e04d8ff084b3092c5a9825898733e845a7856316852636624856118710966305824b131a096482b83ef1c1d26361258517049626345a9d2050c4e013c3058b53044210e49814b53a4864f7c86f498d8c4e092c4c6851716a5263612c81390a6a2632811c6a70d520ac2707d131248603bc11084fd0d02176a59bc57d0a021b0486686571c1d17ee59b856b0bf5399e5719151165104be28b824a822b04540974c2581de42ba566c55f1aad2afe55f85610ad22b3255fcd850aca2afa559c559155d23be73388ef15652b065608a610ace297a560c5690ad6309255ad0231582159c55a50238ad215ac6af4f15a0fa0ed2735c4c50996501c60f85851cd63c5280bc4a50863129c2184897a0a6225c39f488f881e4fc42d99305111d40061f5848899471a443478ca29d4319fc7504d5ba4e6356c2ae8d7a9ce734542b08d04891b3f6c2c4848c8aff15fc7394fd38d0240b48504f819a7a40046b54e73a02e2af2733c8ef157d322e98a930c9903320464285671915359664f8561191d)) (q (ReplayFast.packedGroup 6 0x200436d869506a6035c27c8325039e20ac09786910d2e148c3fd41cf85fe1a54303823d039e18bc29d43258d2a0d4c19246078d221a5c40287811f2a4544513856515cd0c9617f85150d221a5c40287810ff63de40fd832505e60d247518aad03a24adc52743258d221a5c3fd8325145113e606b80f5006204bc27c87e50d221a5c40086db0ff62a4c29144238c5e21446c4823d0846181a3f2c12f006203d406b851509f31a541a984f90d221a5c40087c70ff61a542918137157e17a429d45239ef228cc62544f98d221a5c402878110021f1c3fd8f7909f2148c179932f0692444455681d1187e49447b584b9044203bc8a48aae8a471a4434b87fb1ef23e548eb8a2d11ea457227cd431064a0bcc09b834912e64442192c1fb1f2a110c75840d781ea04bc19280d7025e453206bc6910d2e200436d87fb1ef228bc06b8b7714b60bbc2af86651542302a192c0f5006204bc19285150d221a5c3fd8f7909f223d48b244f9951a485c52d432595221a4434b88010f8e1fec7bc8a2f026e0c942d9943123a6015a192ca9511ea30420e1c5b321e103d6018812f0d221a5c40287810ff21d7c40086db0ff63de40e180f5064a32ec179932f0cca193427c910125d609c44c944f9825e1a4434b88050f020e3c1c9836d0b32276226cc3751f3d0c9634586910d2e20143c088010f8e1fec7bc83670c8e0c9409b932f207213e425a92190bd2136227cc4f90a4612ec25e89ad10aa27ba27cca17097a27da26cca17097627fa192c64706ce1a2c3488697100a1e043fd8f79207226242b1898310aa25ea07ac1c3025e1a4434b87fb1ef2260407a8999256e26aa07ac0310d160d9c32390390386279c2b080f513c909c634892510db2099c97841c3825e1a4434b88010db6136427c8a930385073e22186368387247427c8271025e1a4434b88050f021fe43af88010db61fec3b38f7922820c249289217039e21b47338ae303863f1c98d82251e5a0c9432986510fc913e626c8271025e1a4434b88010db61f1c48e84f9156604dc4538fad18212ace0978271123a2bcc27cc6910d2e1fec7bc830909f24b0490b8ba0923b1364018868b06ce191c81c44f98d221a5c3fd8f791735136613884d915661a54018812f0d221a5c402878110021b6c3e3891d05e604dc33283930c9a14ec0e884f918912bfe57e856115f12ace26c8271025e1a4434b87fb1ef22fe46044a1d965a158459444d984e200c409786910d2e20143c087fb0ece3de450e921709b2452c95b911103a22f0a26cd25104420d9c3238855238630e426c932e943b09c409786910d2e1fec7bc8a1d17f22e8495b8b28943b1a4434b87fb1ef2485c7b592511a06158c077822119f2284685f888f9dca3da42f145e98c5e223a138c51504e200c409786910d2e20143c087fb1ef217a4179838f07260db40e88a1117fe4adc5cc4a1185e60e4c0e8838f06da27a45ff4a0989721b7a4f4d2511ed60884077841e8bd309c448e8691025e1a5c01882710ff63de49288f6b044203bc8a48e7b26aa2acc9ec441fa83a100e1f7940084e3145407a41398972108207ac031025e1a4434b88010db61f1c3cc87fb1ef203d409b8139181a304486292050f423014110921b097a09c4326841f048e100c90641399ed64944077822122922c8207ac12f0d221a5c3fd8f7915e62cb47b592510ac603bc1109149164d00c601880f50bd23e8409786910d2e20143c087fb1ef227a457f8e0d05e63dac1a48a6681eb17a4097803101ea04e434886970ff63de43e791052256200436d8c4b10570bcc332864d0d821a4434b88050f02492209cc5e9025e1a4434b87fb0f9e441401880f51ef2448c60492570a3a020a018c0f5025e1a4434b88010db61f1c01885e9027220ac4c58a09026e28742a0855b142104e62f48031027203d409786910d2e20143c088010db61fec7bc8aff1c9f0bcc332864d0d82492257fcb51242e2bfa6c1c653180f19447cf4031827203d4018812f0d221a5c5b1c8010db62a4e17993770cc917a628a80f4806304e407a812f0d221a5c3fd87671ef214548c186910d2e1fec3ee87cf11b644143fc875f0ece3de40189134827303d409c851513d115062be8fa8827304bc07a86910d2e1fec3e788db07a6441411085af0fba3de482890f3027208bc60385672206145c60441398d221a5c3fd87cf223214a486640f58d2a04bc1a98139223a03d45b194a312c215944da40f58d2a04bc1a98139223a07ec34886970ff63de43e78541021a03d454985e91c1a393a549c69529462ab46c140f5821a07ec549916d0b5e52a48f781cb181203d472745418d2a04bc1a9813903f615048c585e92311462e34a8353223a07eca518aad23133ac48bbc5170c7144760fd8f951b073ac450ac4430c71150634886970ff63de43e78a93145e16bca54856522d9136665f84bb199504e634a911d09b204e429d91770a811d0e02c8f8911d64ce226cc12f0d221a5c40287810ff61f7426c8a1524d2528c3a18992942b285499787e78b3244423a1d4a321c626d42b189ae89b31a4434b87fb1ef21f3c4c5897b11b62dd426c89848273447409786910d2e1fec3e791890a2e04e43a191050fce158472a4139825e1a4434b88050f020bcc1c981d1231604e46c1518b8d2e1fec3ee94a321c64c328c4d11d025e) (q (ReplayFast.packedGroup 6 0x2eb488244db8ac2345206cc0310a4203621c4cbc3227a332a06cc03101b2146c92740d98062146c2f4816f123a3c4c3fd8767025604bc4b185bf0d16036426d8d5909ca207c6ae943d071216cc22a94af0d0d03662b38c8b0ac6036466545e98062146c645812f0062259c28d9289044217a440e85b303c23d7c9338d590d1613943b0481d8c8e09b440e45e9825e09b4018851b12ce4a2411086470bd220724b3c0310a3624744b1c12f12c6159c2b08c8b224a35aa4b1cc8b224a34f248ec0310a36245e48b85610ace33f248bd3d31a050a3e360828e91eb08848e148a78b662cca441cd37268a4d62438d46b1cea1ada436ce3f122d20ae04e82888db3281c5be44d98d221a643fc875f06125114402878110021b6c3fd8747215a454498d82f11e1e02e4329865109b21b62380c6910d321fec7bc870101b24adc58d481d9aba20748df8e46903f1a4434c87fb1ef23dac40086db0ff216c4796925f09e61c0240ecee71ab9203e5be856117011c0606c8b948647158c65f423794be157453140d9a5121a4434c87fb1ef23dac01783090ff21d7c3b390d106da0d6c43882710646036410382370e0203f23f2c691025e1a643fd87dd0ff2322c8718799061a43442788b7c8f332fec2b08bfe8ea3348c52e46fba2ca296a368c645224e51c2303c22110ad170695b8a1c89f3411c37d44238d221a5c3fd87dd1ef2438c2b086d0883f137c9df918086e73d143954291a9462c3a07ac9b30aba26ba018c12f006203d458b8c7105222e440ba872a852300c4395803101ea319409789cd162e1a743fd8f791f8a3efc88b8ff901de0884652841f191d03d601880f513d6263c09786910d2e1fe43af87fb1ef227741b682710e5503d609786910d2e1fec7bc8031052203d43958a691ed503d6018812f0d221a5c14880f50ff63de41b9872b24a208a44d14373852203d40188975147903d6148803101ea09b409786910d2e20143c087fb1ef21cac47a92511ed628f41178a0b0b821a34323911120721d42148c29101ea04bc3488697100a1e043fc875f0ff61d9c7bc80310e560c96928812f064a09c495b8aca864b2bac7848b22852300c4395836701ea04bc3488697100a1e043fd8f790062215490b82910d16191c19290391ee50c9609786910d2e1fec7bc89e9052303d409786910d2e1fec7bc88050f02215401892171ace08f66c680d716a903d609786910d2e1fec7bc8031166203d45d492b70e5504e632283e7278103d6018812f0d221a5c40087990ff63de407a872b242e3dac9288d0901de0884a0e914907a60fbc67f813919e903d6598812f0d221a5c3fd8f791a361cac06bc22f24a100c6097803101ae27044be869d0ff620143a3878101ea26541768fe5047a258c0be829d0452269a11ec03101ae27044be812f0d3a20143c080f5132a4bac7f2819d10021b6c40f881d02de4cbc98d80b90b32360a07ac12f0062035c4e0869d100a1e044be869506a60bcc99784b501ea258c2b283930abe271c0e093e3138903d634e88010db60bcc332864d1dce272c997836701ea272434586472072108c4e384bd138503d679a89a681af035c018812f01ea1a7440287810ff608f41b98175064a22144418b8b05e6444407b8ff91bd60a421b9c23d0d3a20143c088010db62dcc7f292eb263607441b5864d1d822fba192c12f047a1a7440287810ff63de428a832482eb1a74400873902e90c961928fe5276607446304325864a2e3a11ec69d100a1e0440086db15ba0bc498d9151071e19340e8836b1d822c420bac2ed045209d207acb0917ca2e1c097869d0ff63de49d98c5881af04bc07a80d700621a74402878109f205d411e8b630d3908f634e87fb1ef208f20bac69d100a1e041b9911102e913e652b8df515dd0dce0e48970847b28ac64c8b0682eb2c442b28a2a81eb035c018812f17ca29bc079811118b1035e07a86470d16035c1b380310d2a0d4c09783732072073c323869d100a1e0411e868b09f24cbc8888175096a07040e88c9d23a242fc2d9944086e703d4323868b01ae0d9c018869506a640e41b945239f7e08843d0437386e62bbc5f7932f0ac612d425e8be922ea2f9a1b9c647025e1a74402878110021b6c3fd8f79047a0dcc27c83f5223612d499744f9864a32121b9cb0d07ea2c1c6fd8856847b1a7440086db0ac62c44179932f1dce199425c8c9d0c9a108c63c41cf9622158458740f5825e035c018823d06e6145407a8bf1039e32321b9c69d0ff61f3c1b98bef17e216bc9b688db0ac608841e98b9c86e71a7440287811e6a326c192c1d1222108f634e88010db61fec3e78b130b5e4db446d822107a6215c58693890ac6159c5858b110a522c3a0e7cff918c503d634e87fb0fba1f3c2d78f3526da236c5f5822107a6159c4f140d7806204bc06b8c6f0c8e1a2c1b39039006204bc06b8c6f0d3a1fec63680f50ac231a207acc6d17ca3de42b1855918ce31ac1fa8c59244a42ba06bcb091e6a2f92018c0d701ea00c40e7812f0d221a5c40287810ff21d7c40086db0ff63de411e8565064a393c1b943758c9a44021b9d16312f50c964da89891ed605ec888423d92c220444af880f222209c4179932f0b3202e41ba8373180e199210cc22101de45220e7c9670ad6073c2b489e4839f08644d540d781ea00c409786910d2e) (ReplayFast.packedGroup 6 0x28a6525855b1499289e2b08cdc942f32bc2b08caa9423159c66549ed9afa365c2ad8d848397072c4f681d115a1282e2ad8bba93db27b40e58a9892ef25dc2b28a1a839b07344bb49ff99ca09ec5ef49fda482121a4f5d2b528923f648dc49e98dd6023404d8762932b364c4ca8cd288af005c011806b1666115a4f3d499056126064c08d810abe2b0a25dcf070975072e0e581c91a31073650d81cd13d927962af85651ac5278e0d48e9893bb1a147e849d9a8320aba2cdc4bd0b3527368028e0088b345ec010845893971cfc253889689cf47ac2738024897734b425d8d489393501c78a49c793de12ec4fa49c5897a12e44fe49c39e023be42368e3c83f3027405381f88b47168c264864a9383033c83349a38c8a51da4ccc64922d1265613d8bca930315a45474975a14240724b9c3fb021242ba4b8c86907ea3f4a4b3c7750d31038e071914889af158c2ae856b1589038e43483f50c8a4f6c91d803d01c65254044809f0186116c26b49639c6e2b345554237846e15ac86d491d923a15ac2ae8a82923b33042af8a7e91eb40642be8f9103da12b422a82bf11ab00840b248d3972e156c5ca42f785ee15a42af8c3290af28dc2ad8a3490ab35146bd855f1579207e80c85010e6613247cc80ac883f137c20f83c50aa920762af8de48ec328e42af8b588e032c0c9d7465d9dca178c2e0c2d1283108c6a1e919b08a203660b080248063036411888df006113e605c865c8063036411880310a36359225bc5ab240108c601885210461108e9bd8a4086e74e048704325971615845c7424b94f2157c649423186e60c9406c812f0d3a1fec7bc84f90462092c2b085c084972fac7df8c5c84630364192837309f22d1c0978031096e353c29e816f0d3a1fec3b38f79025608c42b08bef171e08a45884231971631a45f58c5d049608c41858fc504f60d6406a8422896f353c5a3812b06ce021c44e8713096e08ec11c93ed004912de5a3816f0d3a20143c088010db63b9442b82e507da46843328c75096e12fc32984bd18da23544698393071e19760ce8f9e89f304bc06c869d0ff63de401883f509f20404110865d17de29e4890855f01de42bc649465d8aca156452b8a77020f3094890410190d245244a98101020e428227cc3f5020a4524857822109f215642e0cbef1f7e318227ccbed09b33efc62f437386e60364018812f0a36415c87785af1fd64db2211c0fd06e213e21b9c32501b200c4097851b0d3a1fec3ee87cf168e415c2d7936d175a236a192c0d90062146c640427fa59a4af210cca5301f22f2206cc0d904321cac348812f0d321fec7bc88050f021fe43af8767064a2ea495b8b3084e33dcc2b38422847b01a40328e12843313641b9828b01b21a44097872b061208f42df82190b8244e454386910d3220143c087f90ebe1fec3b38f7925120c2489c802f06da3c341c7827104fd170606c84d90e560dcc11e821906121a4409785c1152d08661848691025e44e410c9242847b0364395830906e61a44018812f0d3244e43fd8f790a36197407c823c8cbb2b4c348812f0d321fec7bc872b01ae28f22e0ca9d1a1113661b980d90062146c55a437381b21a4409783730d321fec4028f790f02136442a872a89b300c429080d909b200c428d84231abd1366018851b01b2158c2b38d86884715846b7437381b21a44018812f084607a41b980d90062146c684856719fd108e06c80310a360e2668485611a2d0dce1b990be86b745241fa94950476038a06cc0310a420d6c018851b01b21a44211812f0d3220143c08389123a258a1c4c35b01b200c4211812f025615842b48a4f09b229921adc35b0a4200c21adc0310b82146c06c8423025605bc348812f0d321fec3b383890ac223d48cd815306b62ffc26c8b98871305bc2df8691025e1a643fd87670712207c8cd815306b61c043cc45c18062108c2e085210cb91706018851b01b2108c290812f0d221a643fd87670ec21a4409786990ff61d9c1c4881f2336054c1ad8b95199a4dd45fd40d992ce00c406c85c104da108c09784650a36192413686910d3220143c087fb0ece0cdc40e8a8492cf108c06c812f0062170428d826d12ce14843488699100a1e043fd8f7910aa1d9c8cd815306b61e624b3c12f08ca1a4434c88050f021fec7bc885525dd181e620855f14cd17062e08423025e00c429086068b8303642118031025e1a4434c88050f021fec7bc88550b82146c29085e892c7292c5e18b95039a3afa48ec6910d321fec3b3913d150923d62f2913d1c71207e2f28559227a332240ec8f525111f960348065056d1d862b0876119ba44f45eb4761825e44943f2465d825e181e28d8337224a310a2f4cc370ac2311a2e0c6990ff61f743e785e889b70f4c303442380621484018851b084604bc34886990ff63de426d8561181a17045d244db8d221a643fd8f7917421704604442381b200c4211851b09b62a44136846489b700c4290803101b2108c28d812f0ec24ba444e80870d1609b47ed8e8b09ca1c4c29285892336136c9ca809d283219743bb85e28ec31a4434c87fb1ef23024184913924a203bc1108a1089b7021c324826d1d16058426a94ab23a208e489b44238062108c2908d4a884700c429080310a360364348812f0d321fec3ee842321c6136a211cd050846340a2f4c5af21ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x474c1f493af1fae0e52142c3af0b66083409b812f0d161a5414283411c921764719922b0d5e31fc208869d0ff63de426e831712510ebe1068137043f1b0c1bf8e8705ae51b2106c137041a16cc1d78365043e191c15882b903c2228c040840707d24072203d26707fa0f0c7eb946b0c11087e1d7820d026e101c10f86c306fe386454b80ed148e077443680ac86fb16cc3458e3304be0d0210fc3650b661a2c79b81ef1c12349c193837d065a091410f8e1109c61182203c3af026e1a541bf81f11a4e14ea1d7c137041a16cc34583af0c8e0d8c15882b903c2228c01f840707d24ebc4944407a4ce2aca1d7c137041a0dfc74388d7075e101c09b820d0b661b0c4e383410bb204bc1a1869d0ff63de44368e3308221374878831789fa0c1c0778317046d104658390ae880f14542ec43af84d644a42fa8507067d0d0618787ca8677139c01286850822144a12fc2451ec60a1c7908cf7043617fc2878340841b04dc34a820d04be0d9419d864705620ae4040806916160fa49d78fd70c6e52149f888ff278e409a19dc69504be08341b281370d161b0c1bf8e87185e1ac44e380a305c218dc1d483e907f64ebc19d43a98bb61a0420384fc86771a2c1fd85cf043d097e1068137075220dc1bf88d7075e14540fc850706760cfc187825e906f146c10643a9826e0d0c361837f185e027402c420d8d2a04dc2ec8837075218dc82a83650246079c98b820c906f0ea409b8695068614ea3fbc637245600fc9fb45d98752493a106c20d0bb113160f78b1512150ea67708136872b0e541d4833886e70dfc24f41378062107c09b84c504fe04bc09b883706e613143fb897300620d94486869d0ff63de43b38fc501de4bf40a98b0f0ac6321c9a38b88961f327c9a38b8e95e31b0c679490d98b6158c63047f797d2158c5f744c58a2a0dce09b8c81026e0dcc41b80310d8e0d9434a8e05098904de5878136883f1a2c88941378fee04dc5478b2100621fdc09b812f0d221a643fd8f79083e42bc0778f6b1c1d107e34886990ff61d9c20f81530d862bc489980ef12192bc63958af1155e2b6a590c7f7026e30e258bc5250fd92aee5a7855b16b12a860a98aae8fef04bc348869710021b6c41b803103de38242c094051f52272a09bc7f7154200c409b812f0d16444c55d4b0b83c244fca0e4abb8ada292652492b88fef1fdc5508031026e04bc34591130ada00c455d8b930ac62e6255dc691157603bc361890c954314543fb4a498ac615645dd4a0b94e22a8247fc6470b6e428404089268fef2c3c3fb81370d22380c0978a0b213623fa505d0a714151fde09b86911c061fdc2f3c5e70ace29223fbc695106e00c4262c3650fee15f42624a498ac22ef24e0ca0b177109465e4856117b504de345803122262704128872b025e29245bd8c29264204dc9708c2d15270fbc5894a4993820944395813714920fbc5898b1726462e0a524c12f0ac62922128c83700620d9434a81ef0a3614a41a882511e6e0b5418080c1162a06443fb8a8a938320dc01889c1191629d6323868b1ad927066458031106e0d944e084c50afa49c24e0c8370d2a49c43fbce0903de1b1c1b28b530afa30ec9f189c11e6e349c1a8814907024fcc2ab87f70a02176a524cb0b183923fe5a1856d177120de5498c83152600c40978b210d220c2434c87fb1ef22c8c36388ff106e15ac83792c11c2e2ee241bca9311fe00c459186c7025e1a4434c87fb1ef21a2c51a8a7506c620da47fcb23025e1a4434c87fb1ef22c841848a93006250ac345856720de4b0447f8a4896472a4c9274b2195262b0258bc13718912c4e31793029623031c15c4a9395262c3e32380310d163d523f9c7f30eb12a4e097851516122a4c586c51524fd2a4e34e87fb1ef22c345498a4f0ad62ef2586d2b719652c2e5c0947f18512c2628a8ab0960f0a048034a7594c2292c95b8a748adb08a49444257a1f2095c2b64aef85e63b9a559c92720d20a222edc6370bb500f655986eb007a27a2576d0590a9a056a3bac77515d9087e10f868695cf01a403280990146391210fc21f1e212b762ce84c9070a4662569d03b1eb60ad2568ca13088e280a09fc13f0a250f5634083d50d792b3625384a50d751dd61798774959730648824ac385ea02b255ec21120bd2ace22692fc8bcf179c5e14aaf861a492a555c5630ac22ee23f6d43d0b121fb2550cc0128d1132e5ab861d1b1d131670481ef0d8646bc73584cb098a2722547ca8f26a9164e2c985491f4d2a7610e8fb0952f1b0c1c09412952b13942c490150d720b8c32c8b3d095a3f523bac2ef175504dea3a8775026d038e85580e2952715942b18a48951f15642b18b4490af215c2af856916992a36177872e950f0e0c0b24a7fa0fa37ba40fce1b103e23d253cc4c9090929be52a856517b929a656a85651b51022600a808890ef21dc32c4a5f8972443a52ecad70ad635d252dcec508aa4c2c05481130aa127fe4ff8db294830ffc27e499f980239423f6d2450fd913a62748f64878f267c1e385bc938f3c8412286b6938b05a40db81b90d7112064e289c6834f48ec01d81a70112120404f83ce92c7465c4b14a3d9c62395a369c0730da61bb2118d0ff046128e675a8f83234928ce34e896b140e28a651485690abe2f02517cdf9203215f47c88385212a07b2516c5171825) (ReplayFast.packedGroup 6 0x96670c8e09203238d20dec58f06ae15d209fce8705ae0c043258ffd01822bc448784c51ab101ee02d812f056e01bc1bf86c3148e235c74380ed03ba398c24e807b20760aba03dc37f1a4e192c57883f280df04bc15b837d00de096403d82fb21d604fc32a83a8827f1b0c02d812f056e0d941be806f00f643ac34a8259027e0e641cb86b307060e8c0de8d58827f0e5c17d86b307060d940b7838b0a7a21141d480090cf2122c3198f031d623c040cf85970ae6442203dc06f04b21acc1be812f056e0d943618695114609a432a9407101204fc03d426980b604bc15b836506fa1a54451806f04b21acc319944307d201eca3484a7235e09a434a83da87d30e0432c8339895a50f212cc12f056e0df4037833904b243ac03d826307530e0c1b2940700ce0194a3c94aa873320a415483a90321098e2c8920e84b304bc15b837d00de0ce403d83650d86228ca038a71067201bc02d812f056e0df41c186950c66098c1f483ef04b209a61348a8e84b30d441cc8f77020a096404093cb09c600842988a4087df34cc79b43e986721a5409782b71ab23cdc1edc15106a101ee1b281eb137601eca3c83a9832a03749e5406f86fa016c09782b706ca1b0c34a81e105ca0bec17c904d0c9a01bc35c83a910520a841548f7706a2127c033883d22ee0b121d4c3a90d223004468855b11990ea6097872e80df0d94361946d0d7219542c7935b1c7e01bc8b78e8886fb016c09782b707b60fa41f783830d660ea4262837d235d0fbe3258af106ca1b0c34a81e11c920b5c18080c1093e0d446ac814386ca050c9f943e987b6016c09782b70d861a543258f230cfa19ec1f483810d66153c92284ad08aa196401190d30c0a2c5c31c43e98d86428a1d9cfa5264e0eca1edc05b025e0adc19c864b15e21cfc6ac43a98c962bc46ac439584c618cc7c2826886fb030c859828900264f2a1abce3f1d1104fe1a8943d09ca491409f43398d86405215bc31315620c4c15b866924fe0c4e189851520dd0c4e189851504190c4e02d85150afd0c0e13d8bfe85b31fec3fc83d3284d0ade02d9280856319c43f48f792581096e6158563188d095e4329114843f0f6c873420da9462b020f0c36501da39941d841c39f02528c645413785c60ed2070c1511401016e09b80e101a2016c10685b323a607841f48ae7275e070a106c0d10b66016c0f086471b12038409b826d24ce3f8c01f840707fa279c15883c300f60c0c80d825b0c11016e02d812f04ae034402d8a93026e083410f42578d3a1fec7bc851511dd087e26e8e3f06fa23ac27e420d8a36016e068805b08722c4a02dc695041a034412b93030a760344097869d10021b6c09b85b30d161ccc2c0873f20a6016c10f8963122a3ea210fd30f09ca087a12bc20d01c203442d98137025e1a2c82a86c1056e28cc98790710af2095c9228f272345095e8388579248a0f1422a8257095a182212bc5f71e4d083609b80d1041a16cc12b8b1306ae362435386af138e0d0416c806700ca4e6a15bc69d0d820adc67d8a07214e270215bc69d10021b6c70d854084af0344070812f0a4216cc345869d0ff63de46ac8c8b25f230e49878307122e4b049978aab09722ef2106c521249d034610680e10b0e03441ca836704ae0fbc7038b0a84af08341ca83670c8e034407081370d161a5418981e115ce095c34185b70a4a0d542c98339024a4f1c8508081056d0e56068851701c2161c1ca890a8627161c6ac8137041a0c4c068439584e2357461c82ef1dcd0c4e87f839481a3161c10680e1026e1a5406883670626381c58583fb0d1618dca4290a10a3618ba189c0d10c8e1a54915820d01a21a5493383670c8e18dc3fb84b10625034634a863701a2161c1068137025e1a7443687fb07523de41fd83e9275e23bc48c90a11ee1034606885870d2a48ac2ed86a70bae3562068c0e105fe1a5431b858724ce0a1c0978d5912160344858943c921709c46ae8c3915de4f5247fc1250d9d23be9ec92a114924ecc54745878a2a161a437c6c10d6a41ec2d448379c7e137c7c88df90afa20dc2a78385095a077a2c3c0e1025e161a41bcf911bf24f8c1c2907a8b0f225c4e590530e7e50141b584ad0382161c7368cfa84af095c82d420d841a28b428a85d9041a28b428a84d68c5f04942c945d993ca287a2c9c3550bb10f8e0959400843f0ccc289420da49e2ad44778aa312c5038609b820d0b260d9410f85b3162618bc1ab8d8907de5214070824506820b64033806521f63a2216cc3e30d164ebc16c886e81c31a9c1f183ef0b660d94345849d1d124eec9d780e105b24c742dc89e8843f083428b821e8f971a0489f84fc843f04dc1bf8137043e164c693813707e7243c6ac439587e60f8c1ca45d98d0231da2c9c20d0a2e1762142c3fb07d225d2106c137041a0a141b286c306fe3a1c16b85931e2e0c047248ffd0182127c48785ce8b2704dc1068e8711ae0b5c34a85930c8e0bec9159267124e01946004593826e0a141068e8705ae1a5434581f111ae0dfc361946d060216cc0f580c1121e164c9d59479031a4e8c91545ff8026042437545cf86ca0e9ca2e8195075f040c3b14395a75e422218bd01309890a260f783651fd90a161068137075e16cc142864706c60bec17c81e1211a0adc18b926705110c5e3238363056e01a42d981e10d16)) (q (ReplayFast.packedGroup 6 0x18f6043871309be0d6ca4a8d5087e7198c1f9863c8fef08cc18585af02a6138c9a3928d0ed11fd626390008fb304bc34c47c58aca28c23bbc55f16711d86381878b09364fe48aa475f8b3e50ec2a8471781563ffa37bceb9248d1b569cf91fe81a3034433cc3f528e119a6769849b1db1196e87b82b48c6318b4351462f85e60bc457446218cb63acc75b865f1d4d180e43b92b28bff387c7418e1f1c2a392a2fbd3f1004a08ec49545f1a75e23fc01245db8c8e08ec1fd922a817f02fc38b45d78d12175a2ecc2632235175e35f8e808b27406439985010992164c05645cd862e4f8a2ddc69710021b6c51c459380fa0cba2c8c36506e50406080805a8aff137c2bf458787ea1b422bfc68d24fa4aea2a0c5cd0f9513a61f383f9275d135e17f86a10c723b1a269cd930ac236ba261cb690ac22d5a113c22713b112c6117822d16f112be55d855926d512761b1837287330e645e18569149d10de395822f086d10f62df8e550ac21274116843c893b3904117880e89173dec94b822d16fd11fe4fe84cc887b08cc57c44378e5608cc5754003800638c41498e5c87530ea44bc822f132505560aa8c44885b049c0d993fb0a250a0614084e08847163c46b44078ab63682200cdad0ac635d21f9c4b5088a1f121f7cc4d0ac230f21f4cd0b0ac234621eec4b524b50f6e26b85d8877f257c2af8986875308cc9a043a386fe37e21ccc5610be1069697481a4872b16fc56f437d8c920a9c106435780d2019415a43418dee3f5c3024317a0322b72040c0810bfd070e0e18c388607004400e840127fd0ab69fe949b0159098e0438367217e0ea40c84219801e00c20d2d21d1a010686304842d0c05003e30c800e830b13744cf40e18b1a502a024d2370ec5003e15680490d1a0e4400786c302661a540708185175e07820c2c00f01c207ac0f381dd00921a3436181330b7e0e04a038c01167a0684806413188fe0612024c00f055a012436186491cfa0e4404380bb05f62ebc85f945d01ba0efca038316817721e410c8ee480931b0c00783650d2a16fc07081e703d63a241a880490d62376c7528a710c65012634a800f01c2079c1a885bf047e0d9474481eb03ba1b0c181838b0d562ebc24f8ea5138e0e042c88a710342405c13193510c660e54a2183991dd63bbc7498f011e0601241ab81310175068609480e506f904c609889e31cd104c60d081a51ced0386361800f055a0d9407086b10d2a0e8c1dc8351068252dc1c1838102620efc552807d18f50efe2c88e8b167a05b48af413186ca1b0c1dc82f5211e04c46008b3d22bd038634a800f06ca1b0c1d183b906a2038463d43b38b1a12ba070c2ad0d2a003c1b286c307460ee41a883410b7e01f423f847d01c22a921d4c0dd27450e8e1a080c720e503865388b3d0d2a1494041863101c10e66a1e8a7113e2433c274437d94e213a21a0c6c3001e0ab41b283b5068201f418082d720990d5e9bd857b26f608b457f4341801e0d9434a86c307650c5e35c86b703720b5c80f85110ec509a61348776862710dc21e911a86070ab40078581056f38240f786c706ca46bc45f8c1f09862722156c06f04424de411a42698046478211ac06f044215ea113c2ad21b1036e06d9173031d087e14483170ec508661078fb081e308fc037400f8062186410f800f0d1a0e4411380f126f60864348902c8433086411380f126f6003c1348b990aca290a113c0f1044e1a4486e4227843203c4007822704690a463ec9096846b1a64872929d0ff60f4c26f87dd09fa425c2228ec4844f089c2b283031701089e52c827b147d03c628a800f8432003c0788227046a159499f8b75169d08d699f8b751469089e0078b4681e30cdc007c21f056e192410c845d06260d041488b75061244341138235267e1a4436383630b5e36dc34c90e501e21fec40087f90fba1fd43e386db0ebe42741df944507ba003c36a8fb70412193481f88750d6d0a462b4829086830c4c10f82b706c6192410c83410d221a647f48800868329b4185910d045e28aa189c2b706c6087c3638f190c9239f47e182f6856f086415b831306824dec2b2856917850d062118309267a293c2b08a4a86270cdc15bc133043e1b1c15b937b145215f445f8c1f15290ade10f813321ea3a2c17b4219843e086432482b70d1a3d5215bc72b2946313a10cc2190e564dec15b856517b5086628a821926f616fca51937922e215a45714219866e1cac9bd88df043236da15bc72b26f6294a125c24b0aca0ada16cc7610aca4a5215bc55914ed087e30c82b7043e0b643108af685b3087c5f48691041a088478e85af0e55087e2b5821e81770af405d421f8c32087c15bc20d04424de210fca570d222c341068221043e2982106c20d00b60c4c94042a184da0da2134c69921ca16bc16c420d84d2528c586820c84d32c248374259940e2dfa10dc21b10e1078e2dd8340837b156440e413f8d8e078a03dc099186901c646a924680df016c361812f056e0d9403788d700f604fc1348829055201c40ee939880e3016c09782b700de01ec09f86c304d220a415482a11c320bec74382d706ca235c1bf849d037a0964269816f0aea173c03383571dea3b247808eeb1d3638f405a807086af016c34a917704d301bc03d805b025e0adc09f82fb1d0e0b5c1b288d70d860dfc24e8e891801) (ReplayFast.packedGroup 6 0x56c621861d267e49b20adcb3f249e1a2c322815b0d6206ac548836307322a14317926c83571a2c927864502b61ac41c582a082b703fc36186bf006206aa07fc1e9035603fc927815b066e2cfca51882f1885056e548815b03d206ac935924f167e08ec621868b113a0c4c15281db066e493c44e864524d617749368373073218bc54243738d1608e48ea8701114d0a9615281aa862716cc152d26d1dce2afa11dc1e90356528c19b41e981fe493c344823b18862cfc30e81e910b62a4417986bf0d62192421e823f05fe3b1a0f4c23b18862cfc30e81e9068a0cdc548926d23de0bcc99541e981fe493c93581e9237a0dcc59f839905de08ec621822d05fe08fc76141e98d1203fc927864903d108ee34480ff249e19140f4c6bf0d6107963228689228616cc0edc4e9261d056e1798b3e822b08a417687eb0e6e09d207fc11515220d8c07f8399150a49b43178b3e822b04541368398822b0a2c89740ff86ca0cda06ccc090ac23032024c3830641008e01190bf06ce418c06e806704fa021c0248023217e0d9c83180dd00ce021c34580d904760f9c38992751d72482c86740d9804642fc1b3906301ba09f477280d91dca0b441b3802320c609f43458aed283103667fb87628093178c43c823b1fee1c4c3b1402384fa021c1b386470046076c06c91d12236121441e83e701fe064c447823904760584024922701563f7c43c40ff8046191c06c911b07ce20f407f82a481b3036408a802303d2227404383670c8e1a2c9f885f701fe064c0b080e901d637fc7f185d10d0d045613e802303d2227406c888f010e0d9c2e9823b27da37fa06cc02303ca07a4043864720d60f9c08a40cd80623484654836d19d1008e011868b06ce169c81a402384fa22749cf80cd0046116c06c91d102b64fc42fe86f90de607fc415887882b7446c13e85d3111d036613e889d0b424e5406c4023810e191c0118021002e41ac1f3913725c60456189847e819b056c0668114854b09f406cc23b111d0126024871301b109f63458390822b056c93a83ed09a90236673808d1a3e315413e82a5194e0db408a84011b5a07cc6ba855d011e3682200c27d022a023468f82a5194e0db462a859503e61002152c2a515ae15942af8dad145e36821acc2210f02202a152c08d1a3e315413e82a503e60dac324808706ce25641ac8d910d1a3cbc6d685591b4218f41f284df246619749d78abc854b35d42b384010aba364441b8da083e70a940778fc50ea63de47d5877903e64112152c08706ce42fc0c981c112dd045656b8565022a36b213ecc55011a347c5f0827d1b624e147df87590e960bc414b8db484fb2f8462a808d1a3e0bc413e8d750802159c2ae8d911b4215f426f855102a621fc1b58df884fb023468f8be105e21914152836b06b2364413e8ad706d215947978dac84fb023468f82f1054a0dac1ac8d9107ea31544ac8c7d0f96254c1108fbf0eb21d2c36d829d1e1e01b425a827c86b315842ad8dad1bf23682152cc55011a347c1c787790ece411413d8db4811b023415286470d160d8c203835915ad101e04682a50c8e1a2c1b188d520721002152c461088a50f415284071b2111861528db11b2215e46da855b1b4211843d191c70a3a354a230cdb50fbe4e0c326857d241d0a9604683630d8631cc28a840085230bbc95b82290fe502360468ad7054a023456b81158a2a15a46c8408d822a02345f04115880236b42ac8da10ac2364408a8ca71b6a339c14888d51b610a465f0827b18aa0c2426f85af270a4a343b487df05222aba08ac1150d8e246208ac11508c20d0c0f3836507721b746d6875b0a6215846c8475b96de36b46a98637097a18a46ed8f01139a3a0426646dd8a42045662a89271b2204542bcc5611b59045648a8ce71f8a1d6c36e88e11b42245451185790a3a045446148e191c2249e48a8ce708c231547e287590f8614545b7840111aa36c48f78db4922b245448ccdad121e15646d04915a6c614546c8446194ba339c6da846117c231543178b6e88c32b5c62a8db512b20d8c324849d19ce0d0c5b78a2301e63f143ac87c323de36c434583598aca3cc46d642a98c9a3a1a152c5651b59023662a8db519ce0c2c04687691ece4b045b7408d861609ec9a3835902a60dac69381ef06ca063c0778191018201b423082e50d8e0a945f0808d117636c411987f306350a9669381ef06ca064436382a5055242645b78db116d618cc1178dcb1ad923862ad8d90886f10dc47084b0829703140a5490d9a5e306c07c8a9e855b15f432486c10cfa1ab42a88f910d7206dc17182ad099201fc8e093e301960ad23c1c78300e5000e0018a3c8f7f15143df490b847e372c477c8ef160923fe7fa80cf090923be4779465254a2e12477cb6d28ca2f7a46fc12f0cd523561b2882f8d1620ba468cf6d1f8923361a2859090ef1afc78b4875a356099c8fd4771844201ba384c2ed0be90ac654682b1264918be17785f584520a5c81993b2869f18bc59782ef174d0ca628090190e6602b2193c327069d08ee11d823900490b86170945f0ee217d41948ea0840b08143848267291921c60ca819101ba043a1cac3951dc6303c1148ba690db18b4a424865978a499461b4757808a00fc7f1457ba6f215ea258c4b10ead20f6032806b0909207613d829712ae4d22404c64523b1))) (q (q (ReplayFast.packedGroup 6 0xa6402e80b100e61b8c98d93690ca222cc37742158ff61d1c05d8799052e1caa06cc15b01b105d60ad80bb045205d41fc8a16834302ec0ad8917187209c418987091915056e0ad80bb187206843138695080e0c4c3fd8f792766322a0f8c0bb051610f472a856110c9056e11680ff02b602ec14581a111aa1b0c54b83b3025e07c4099800f04a2415c10a8691061a09ec8fc86c307662a5c3b387dd0c7e0d7c2c78153158507c6361836508460dfc74381f111ae3a2405681eb05ea01f452381610a963e9400493a3090508b607f815b045a235427281a1025e056c05d8319001e094482b8ca3042a0c3434c827b0ff61d9c3ee835f02a6155422286430b6236942b08d8a863306840978e8707322d9432680bb0d1e1a643fd87dd1d2a02ec10a92610e5508b618c81a102b608b4487905728ea1fec7bc83250bd108b605d94a3045a3ef44c643258176528c9d982508633235407f41a183420fbc0d08c8b01fe0d9485c86450632068405d872b064a158457e80d7188d0c9661b80d715f10c8e5f7856117d50c663cc81a181fe0d940d0868b06321434362903506250c660d0831909a602ec0d083190c5e130a18cc0ff0d160d9405d86c5206a09c43178c3883430684135c215017609443178ff116a108569a78da6834303fc1b281a1217202ec28684d3064a2ed20d0c1a1063202ec11984850616135413d821506d6410a10ac0bb04f6056c119821505ca09ac19191db0eb2054c3e990fd212d135630e84a996ce15845aa44858c3a0e6221dcccf0ac2337a1cccb1f0ac22c6a10ac30b017608cc10a829686330c940d041c3852e22ac3a441a1817608cc0d0850d18a6134a0d0c0bb046606841388c530625068605d823303860c640d091050faa1d741cc9251039d0e6605d8233267e0bbc8bf81aa834302ec119827d1aca0e642b08dab16ce4adc17787590a061f0c39c86db07b2171c13793251a8e16ac123864d03410e6605d823316aa4adc1778759066f1ce413a431981fe216c41c88cc84fb33442b08ce0838702ec11985e1217616b43e687d50f761d7413e832303860c6419b844310b50c663dd80bb256e0c2492f831909e610ec58d4337817610ec0d54323817608cc1a28fbf24a606aa13ec0bb04fa0d149298d6484fb03fc05d82331ec220e446692511ac906ae62e856118c1056e0d5815b095d08ee0f38052835703fc1b281ab21724b9a0d5cd5901fe12a446a888282b7356405d86451afe220c0ed80d785de08b430e917e8177056c05d92e701ae06ac11d827d0952220a05dc1ab0476192406b80ff07221b0c73e867d01c21be453e80ba84a3289c666423b81fe06ac0ad823b01ae390440794a311aa3dd20e1c6c50c6a1a8a0adc1c30356035c362868901fe0d9481a8f7502b60944720861d101e0c2c21e910c838703fc2eb81ab81ae179c0e18c8101fe0d940d586c51c0a3e041388c390c3a0c8a0e1c0ff06ca06ac3628e051f0209c442d83130c16322c185910d045e30e20d5cd710356013c20387fb1ef20c4c64587711f7d06ae0078c811f02016c11092431915035e19b831301ae06ac1cc8337080e070c3fd44078d3a35c20c9c19304ee48820e1cf791ae2322c7df822100b6070a19bc0d7090a0cdc2b081ab07de143418584070732130c117910d1b25121619b80d70356101c1cc84850732101c2b084d51812528c50e44d581fe3b941728460854b4de41528460866f035c0d5840707320cdc6d7850d07de0c2ca5e910c866f035c0d58337195e340c2038399181a345c4aa84f5022112a697794a3095d0cde06b81ab080e0cdc3cc847fa9462c7a19bc0d70356101c07f808707320d9c23f92ef26f2088419b447f81ae06ac07f8407073213941ac847f090b08842bd447f81c21be432483670bc63b9413b82d12016223c82c88ff1efa1974395906308a20f4c352922f0f264c22203c0ff00460e647399365080e337462380ff06b30c2c34e811123fa0d6440244078ac203fc01193651ce60e64203869d100a1e043888ccd01de044461b440781fe008c2b08399080e30da230d1a108b716647f04407844203fc0119365199a0fe618591fc873303fc0978d7100464d940978324866f178c12f827701de1c440c992230ef10c9630e84c284bf3f143a98fab06160d9c2f18ee504ee0b941af91e302a6070483141f386da07ca0d5c0d7047604bc2f380d727aa0c947ba864504be0fb442881aa84bf035c2f285e704764f541928f75101e056c18591fd0442097c0d5ce41035608ec1798ee704a1097e34585b300622274368825f07f213a40f18b32864b08ec40794a31c8108ee5e5856117b9035e19b85e702b64f5472082f304760c941b68df31f9e06ac3bc8f79101e035c9288f7504421914a26423b866e4f5411d880f1c820e64110843d1eea179c322944d08033a2c2c4860287cf1afc322944d1ec24d34254880687330bcc2f3815b1f7e1d647bc86db0ef21afc8888fcf06d61adc32686670cca166429c861d0c2e2f5c0f281aa866f03fc2eb833686e731a42b08c6c866f03fc1b38c390d7e38141388f810b5e187448b82f326563ebc6454323a67e322a189c3131422330a189c56106450a9611085ec8477179407f85d71ab107a677287ff10f1076e71c8e6e83572f642b08bc682b72e542b08b9881ff0cdc59f80ff168e) (ReplayFast.packedGroup 6 0x1d405e8e2901923b5c05b8ed90922006409d80af0136165c0cf81151d9e039473881291da215c43e0870722b2056c72d412988da3f748204115816e3b640648ed7025244241c68114825302dc76c819f01923b5c2cb84910ae50396072819f066604a42b8812b0f721c940ea415b8872051c47540b78322056c76880bd016e38a20adc0c91dae056c24781918a0a3b4a0adc1910a0a141c738815b1da604ec05780c7018a3b3474f819b000e0b0c3598edc832301d4767813b015e06740638ecd058214142838ed31ce2001c0adc12b1ea5011e2128e8c803300640238ed3017a38a40ad8ed1016f032476b80c71d9a069402580c91dae123c23680b7035505660ac84c0816f031474f80c71d9a01740648ed7016e1b8c33081911db506ae3598ece82b710e40638ecd01923b5c0238ed30cbe3b74330815b1db5037e06f86e682b31ea406fc78f0491025e3c58248808f141400cc0191db2032476b859700e9006676c80191da602f4714804700eb031474f404780ba012c0648ed7092204ec057809f00ea00343d284c108ba118c23680471da901d60ac80c91dae124409d80c71d9a0af476580970f521e9c3c786e500ea50d476a407581923b5c06f80750ffe3aea06fc45d08da378c1e28ed0812f04ec0648ed7015e027c6e684c108ba118c76a8e2308ae378a023d2c51da100660d18ed9008e006476a80c91dae124406f86ed0f5a025c08a40df9db2011c00c8ed50796026406380c51d9a3a7c16182bd1dba3b2c6f1845d1eae01d48a78ebb1cb651bc1078cea8033032476b849100321e9c3ce86e501be04560638ecc81bf032476b8dcd05820b0c15e8ecf1dba3b2c05e8e2908c601d475d820f03563b4402280c501be045474f41aba2f2410429e854502de442c74640df813e02641e18427004a104c2fc80de803304ec0648ed7015e1304231845f1c523b440608ecd05860062023c047034702f471440978276032476b80af0982117422980c91dae373432f8edd1c464c3a023c0c91dae3b64248813b015e01742848e71008e06a404b40198cc23b7400c8eda812f1bbc04b87a50a7a130422e84630345069632f8edc8277032476b813b1db6031c3308ecc8347114c76a413b827610540648ed702b200642f98505216e3b6406380bd018a2a9c7668e291d3e06443718201049905660ac8edc82eb05e47c7915882b3032476b80c70cbe3b3209dc41501923b5c0578ed3018e02f4062804b091e105c20d8ecd1c523a7c7688edb00ba04ec37186e502b63b7416186f1001a05620adc0c71d9a012c0648ed7091e031474f80bd1c52017409d86e3016e3b3c0ba80c51d3e067c0ad41a181923b5c04f845d08c64b1476a413b8072064422e84631daa0f1409d83fd09f6396a0c8c075229e3aec72d81471eb1056e01c80bd1c5201740628e9f018e3b340648ed7091e012c0ad8ed5078a50040958147027a396c73880d302761b9c3718707016e455476781758d663b6209dc13b22a6174c75d415b81923b5c247804b07c602f471480c91dae118c02e80c51d3e031c76680af02b63aec015807505261b8c37487ef016e1c8c76786b31db2165c17581d882b73d642e986390a6640f20acc19b1db2141c738413b87fe1bd422e8115a29e396a07fcdbf0d6103660f780870c9214d43fa826304c902ee08a815b01fe02ec18e80310a1a076c35f848c8177056c05d813b01b2085450e40bb81b202ec08a82f106da1d949e1827b0951036606c811501760bc465a8764822b04541918115017606ac0ac81cf0e1235920acc11502b60dca09dc15b0711045608a804f027605640468617098505660d08159027610020acc13b13da185c257413b8276056425781db042a35fa0acc13b009e14e40d0815b017605640f2819082b304ec135813b017608cc027815b0c3a05641f4850d09a60bc40e1415982b602ec14586bf138e0bfc11f8a1d073252cc254413b809e14e40d0815b01760a2c1f786bf05fe1e6497780d905e21cac4e3827b027626340f281f1047e3af209dc04f07de182c39580bb01b20bc497781a10f32183409d85e904420f9a08ac1a102b205d408a83ef04564bba08ac1750342056c05d81a3034a285c0ed8399022a22740f293250876193c13e41a582b602ec11681a51afe1c24257422d834208ae44e81e50801085631780ba8347056c05d819187d214342698709098505d60ba85e901760a2c06c843d0f323eec395417584d605d40ad80bb142e14341cc827d1de20bb49954175817608cc185933d0aee1cd405d817505de09d20bac7e90ef2056c05d8a1d26d22d9a0acc69d017605d410a815b034612bc29e8191142e09ec0ac419181fe02ec0d0819104f60e620d1cd7f017605d410a81a101fe14f4115819102b3200436d87fb0ece3de40ad80ff02de285c7e2909f208a068c06a81590e321cb41bc82cf05821992115c15b143a0184402878110021b6c3fd8f79017603fc0b782f108c24c6c7879151071e0b3c05c8493033a09f44a18d871d563e7a10ac72b01fe068405d92ef0f32036413d869d03230bc43fd8801100a281c3a386db0f021a9c35488f726363c3c8a8838f00da193425a81c106d6064428886bc82eb068422e80bb01fe05bc0ba879901b20bb434e87fb100220143a386db0f020e3c7f28371042a0dbc115872b04f6)) (q (ReplayFast.packedGroup 6 0x640008dcd22ae046c8aa82b32916065c18e8ed91d1a3b3c8148ebb005e00ac225879f0d9a080c1038ecb0a92430c44982db1eba0e6c1cf858d02d22764151818a80570004033872700123a7c0038dcd005501de01d8e5b01a6001c76a83c1092a002474f8019000237343c687910f3a3d34225811b22aa0acca45831d1db23a3476780670e4e00ae431854921860e7c54e400b800e3b540058ed700563b442338e2900123d1c74f402b80163b5c22e80091d3e10cc82e400b800e3b540048e9f08be1ef4768400980160024015400b812e105400584391da1002e0038ed50782002c0048ed70b2e02e424b845f09821ea43c78f28801310fc05b8ed10016001c76a803b1cb600cc7148467229e1b9c3728707001201dc76940098012001c76a800b092e067c031804b01121bc2004c43f017a39c4005856f000e00ec72d800901aa3a3483c816c801302f473880e51d9a3ce475d8093012202dc768800b033e001c76a803b1cb6006400080091d960b1c16482071d9e3b7488390370e161c8c03380650b2a382c0ea4009817a39c40728ecd057602dc76880071daa00ec72d806900123b741678ecf037640847699185027a38a48b384671db6453c84384188013001c76a800b092e00ec72d80090e1606d42ca8e8d02e21efa072c00105820af41618ecf1d963b740349036817b001c76a80b71da2002c0738e29006600ec72d80d3000e3b5424b8019082a10ac0728ed2816f3cac21980071daa000401c81191c5211ec81284cc80173b6400580bd005702dc01540bd9db2002c00084a51f1502de01d8e5b02f2037a044c0b1005700cc714400b8a0a3b4c0038ed50076396c20a8507286a056c7384007800e38a40158e9f0076396c0bc80df016e02f2003c13b08ea3b5c0158e9f00163b640038ed300ee1c343dc824c80170644003c02b1d3e04ec23a8ed70076396c00c80071d1a017c0cc817102ee002c0ac80fd00d6000415d80ad037e3b3c16382c11d9a0a7c0448282801700ec72d802b1d3e001c74681710332017c0ac80fd027611d476b800b00d60064000911b02ee0aec05681bf1d9e0b3c1638f211db905de247804b017216647cf400782b203f409d84751dae002c7688417091e00ac74f80b900d6006400081b9015a0aec2838e710336001a0acc13b08ea3b5c0058ed1082e123c0158e9f0172117476c859702b103f609d84751dae002c7688417091e00ac74f80b908ba00ec72d80190956113c76c80fd033e165c0ea84c102de05c43d28e8d0ec2480c738413b817a3b5c0158e9f00163b4401d8e5b027614142838ed31ce2123c20b904b02b73d3c8ac413b80563a7c05e8ed70172006476c819f0b2e03f40ea816f20fd03f607e871c8057053401540fd80163b443c58703049203f4769402b8056002c768803b1cb605340288ed302763b5c06f80b508da0924247841702de05dc3c78e8d0f52093c13040518002014209dc14d20c903968aa870d0f2a412a005c0e5001638a207ec50500ee3b6206fc0df1dae00ec72d87bd1ea63a7c09e8e71027602d4014815a81bf3b5c76880df01fa3b4a06fc0df2081056e2319159210a01ca07ec0b50076396c0148019085e14142848ed91ce201dc06987050dca1bf4820807301fa3b4422e84ef00723fea09dc00b1da901de01d8e5b0032142403b40e588ee00fc1e28019060a10e4858851b291e0392005c439078a00ec72d8019001614142848ed91ce206a48ab87050dca00e43de8f531d3e146c8ad914e8017002c76b84710179002e005851b1ea5002e8588e2902760f14769848f000200e402983fd08ba00ec72d80190f7a04f474f8e71229e066c00586e282770f1401d8e5b082a00e43e887bd1ea6146c1fe8e291d3e04f422e914f298239c208cce7101cf00ec72d91590e0a1b94234914e816f00ec72d8475016e38a437386e500ba02c4383813b1d1a039c2848118827700641598e71027a4192073c03b1cb6039c2838119a2b239c2073ced3009600ec72d801900023b64334819f0de2455c15d8e71036a3e7205ec4a1000210fc26840b78076396c22e8475229e38a203bd4371ce10146217814d00b100ee05e803b0a4201da01dc0b71c5200ec0a38050816f02dc0ad8ed0816f039c05880b681cf05bc05e85950002102c073811d1dae3b4c20a848f0251002e3c58703080a002c08c411d828e505205ec0bd0175045622e900281cb120476b40bd8a2e146c00094148033006476b812b20c902de0a08e9e80ef14540864075a0fe26647d140198ee60062016c8e504d10066000812b0032047476840198256000400c841500b100667148075006e3aec03b8edb0b8600640168097885e3b4a00cc12b003100b6236802d07760f7c04b878480ef04ac00090d480eb04ac028c00100a1011e000916b1da214242218f5922ce3b4c7c48ebb1d9a38a41498934805740ec714401980020162006d181021900060d180b71db2031474f819f01923b5c2cb8491027602bc02e80bd09821e9c3d287ab0dca1c8c00c910903aa01cc09580010056003475d8f5b1d9a0b9c03b401980ea396c0628e9f0032026c0b78173008d02f60648ed708da0684768407581923b5c05b8ed9018a3a7c2cb8491027602bc014817902523b440d08fdd00e5006605b80190d0a14f42a8807502de006404d8f2480eb) (q (ReplayFast.packedGroup 6 0x2ac054813f27c610c4566413f815215f40f7873d03d900862be8e1b0d820d8c702817702b605e409f854f004202a425084ad02ca4f8c35d801f00261f5c1cd93c723520aba010c15b1c3604fc010415b8afa139470d91af02ee057c0ad838106c61b0446b90170aae29f479b81491d1e07bc0c58350832352bc22a418b8d821a242958226827f0ab41c840218afa1b040bb81790a9e0d8c22a802102ca50ec04d813f183e27220bcc4ed150e1ae20bbc3630afa1b044a58553241e13ac78c8de282b71b046938acd14f903966cf822f16c102f64a9805a816f02dc4db80bd010e14644de4087810e039405b89b70d1602f44d48391132623544b0845d02ee26b496187fb0ece157c2b289b3136a137c1d1894b0e562a844d340bd810e039446a8a04810f05844de80e508ba021c4db8177135a4b0c4028781135602f40ad897a82c3146400340bd82c225ea05bc087137a147c04389bd0167146405d40878d2a04bc05b80b3136a021c32680bb0a2e26b425e82dc816f02f44c98363043205e409785bf0d8602dc4d7817d98e602ea05ec72b017a26a2072c0e5135d05e634a8ee1016503960bc818a8173281c34e40b3937a086405c89b9010e195c32a864d0e5616bc059867120a614544d4836b086a09ec4c989b12032206c502856703be38d42e689ae81671cac2d7812f01ca1a6405983d30ff620043ee86db07e639344d74087810e1cfc4da40b9937a05f430788010db61fec3ee872b0b5e04bc3478f1d044203940598ee71c8e1d3c32782e504ee26bc05c8e5282fb26f439585af043204bc30787fb10021f3c36d8e870c9a022443a897a816f05f405b89b102f3158c0bc418b8ace26c20bec9b708ba08d44de41798a2a26d20b0c0231326058417791a1135a12f44da869d10021b6c9bb932482ef26bc3228161240a0fb44dc868f02e316ec395416d838244420b0c6250c2618644d689b9240a26da0adcfcf22220dac8298aac80e301c4836415995b22b242238ab682772b445124135954a414a08dc04128c10466514885705ee15b464440978752025a087c8ef1d9103f628d828081f7103c289915f13ba1a0427340f5a05e0fd443487ca81cf3e2443840e58e56037e09790e4817302e430e897a817302e44b08565136a02e428a8a0481731ab43548e81132626a413d83a9159502de2b0851f1369021e05b881b0b2a15942ac80bb12c226cc34684df246602e41c885d7010e26f41f28031275e3dc432e8213046102e62b289610b2a02ec05b8993017226a439589bd0a5e037c4d580e5136e1edc63e87e1137103964d689a9132625ec1d482ed0c4645fa06fc8d5136e02f606b897a817315944b080b7017223547438219136d02e62ac89b30aca25842ca80bb0d1a137c67b9233006202e44db872901661a3c4dc81e3046102e62b289610ab226cc40d859501760fd43e5857f12a502de4d780f50ac63e444da40b3825e1a643fd87dd0e5616bc4c980b30c8609ec4d440b393561cac09786990ff6200436d88050f02264c98d87471032205c24c863b25ee23dc8a88f0f26d2194c05a819d02fa3e7a049c6810ba213f201dd005007502461b380870326178a044c68f12ce17aa03cc2ff047e01e40448093016602dc9bd809105e20bbc57940b78166024c03c8089047e0bfc05b80bd0172054476140bd80f2022404980b3016e08fc17f83551d8602e6179937916ed02de9bc8ada8167024c03c8089072a02cc17880b71caa1a743fd851d0a2a1f3c21b947c816f16541ca80b305e2024c044802b0c7212c425e856128fa146c1aa83a91e02074436a8eb0816701e404491a1072a0bfc059845b1ca902ce28e85210c720d547774097934226dc114898a81270d3c04482ff01260d5450a8eee81270d3c04482ff02a23bbc292863881233b0ca6284d6811304bc03cc775047e23bc17f84d71d860d5429a82ff047e1dd44778ec306aa135c03bc531017501d65b48d191b5e2f746718709189901460ef80478afa3e44171919880771b0c1809407271900be272802f013a4ff437c80e129c600bc17a816106ca07ac03e81950d860ee4076837f028a1d0c1a8852f021d00be36193fd0df20384a0380ad2826100407086f927fa02b436194072826162436186bb11ae085c0f0402b8a2e02ea00ccd35241d002e82980ba8013147405d40078a3e02ea000c0010012014474f400180123a7c0058001026a4192000c00100123a7c0b780df1c523ee400540018016002474f8f4300323b5c0048e9f001606bc76980071daa00046e68595026a01d471480b508c63ccc20d80471db500660048e9f0b4a002474f800b035e00047a0400b801600ec72d8e7101a6001c76a8ed30782125402580091d3e018c03b943500561c143ce86e5126e112c29e80191db21514746802f02de060c714802900e602cc03c86cb1d9a0a2c101827925923b2a017c0091d3e06b420a90cb02cd006676980071daa39c4005807700561c143ce8937286a105400090291d7600642a18e8c8033012c0038ed500c600ec72d80d3078200bc36580091d3e06cc3ce89370a7a105400080890032167c0fe40198076396c01786fd0dca002474f801902de060c07d8e29044a01e2044d3ef02d2004c11d402b800e3b547698e71001601dca1a84150782125401d8e5b01a6012c0048e9f00c6) (ReplayFast.packedGroup 6 0x26140afc0030ab6261a0a4c0bb0a32264405d898902be08840a48563130505264c880bb016e05c43fd8f79029105de11080ef2292016a0b8c69b0d3a1a44027897c82bf016c0adc6790f42145c31b4149a362050e1fa8517228d04d60d68134827f06c4216408186ce020204ac0a9012901ee363807a8273000c54540cf8b6621b2061c86906b502e63638142812b02ac80b407b813601ea047c51b0175014602880b30041014628f802180422cd42ae85631672014459d4021968204bc57a8b410106008459d80bb0ab20fd459c86d1005b08840834021805a020c46a80210eee28c2016c08f146200b459d80030eed023e0168b3b16822c9404186c100462b8409780b8805b16540478b41164a020c011802d025e1182047c7c5167501c639588b500e2035c04a80c3011e311c04a80d700e20d8c34a812f019e1924743864d0d3a3edc40040c3989a0d1424e40958272311c047c68b01ae444c038c095189204fc35f80c3011e311c57e813f0e56047c6148c0d05e61874995807081871cac08f8c0d15fa0524623861d0185052645a80d70c8e0254624813f289a08e48a18e33017504fe04a8c490e56047c6148c0d189a04bc01880c3188e16cc02d812915fa088440082f30e721b6c137866b0cca091c504864d2625047e57e811f012a3124314861d183a4814623411f81ae192408f8c4d0d7e33c405d411f817604fc34e88050f02200436d87fb0fba1f3c08f8c47012a312460680d7116a1a340a48a65253a137c395857b120a16bc46d822107a642bc1f9864d16063f0458c8445016e2ab484b831f072609dc1b582e520461ada0a4c69d10021b6c3fd87cf0e56236c26d8f1a827f047c623813981660864626411f823e00c409f411f981a025462480d715fa0bcc324811f189a04e48a1411f823e04a204ac0950c2e2bf204ac0d70292311c3238095185202cc626868f01760fd40b840958292311c0158c1d181a12e40ad8c4d15fa0bcc60e84b901ae19ac3f88781017621dc04a415b981a1a3c85a8afc829305243e188010166252462641498056307405d85190b8a3134347860f10021f1c36d82090e55035e06b813f8166313206bc0d718922e04395800d04f6391a06bc13f188e2e0457e872b01ae003209fc5b317021cac0978149001a09ec05d80bd044204fc6068f0b23ee1d2209fc13f017505262d980bb253a15fc05e413f91aa15fc950413987ea02ea094c04f0d39047e45a85b3009e200436d80bb0cd650c48e980bd096a307411c84b91e9630a409c80232539033e62685bf116a0dfc3618e8711ae49fc0378221047e3ef462480cf054e032a067c3650d86291c1da81b31bf9032e67980ba818730a40618c290c9a032c03891bb0faa0dac0eb8afc819730a462685af005630749af88bc818716bc463802b183902562998aad22222bf2047c34b0c6101c62df85af28ce02ec2978082808f33b442693ce805b3e5c592400d8176145c05d800d0a32338c01682210b0e016a016ccb9163e1464671862b005a337c347869710021ce413a8047001a191c58f868b1eaa0bcc65740478a32338c65c8b1f005a337c5cc82ef0c561a3c34b8337100100b628c8ce319722c7c315869d0ff63de45ff851919c632e458f862b0d3a1fec3a3851919c600342d980bd044200b418a83071ee24a4a016c51919c600342d980bd044232e458f862b062a0c1c7b88cd50aba330c32283f500462e6417783dd234100360598ce317fe11fc66e40038a2a0144016857d0d82011c35c836b0042386c0478031009e207c2e681c11cda000c28586fa8007466c04780210afa1b040238031009e1ae41b5802d1c3601442e681c11cda40642808f910cae424c194807103da3084006854d02ca4704708801f0026000c32480948007090c0018a450ad22e82047c051005a003428f80471f22193432b857d0d821ae428080211c3613944a581b7015a132403893e3023e424c6bc80c30ebe0da4122801f002622ec121808f000615a45e540c380a215f427286c1008e3e4432b8e1b0d72252c0db84c90a024f8c8498649005a008405680712382025615082b4811f2a2454c8a6b15b22b5452a82f104662072028c0470a0215f436082bf0d7200b447a8021143100b60238f910cae15f436086b90042386c9ca8b37005a1a142a7894b081a0a3c2648333248a44ea016c00d008e386c2808051166e00842be9071005a0c5c23a8094805b41c40238b37001a3e4432b857d0d821ae42808e1b057e1bdc0db86ad0aad00362908047001a102c59b400d808e00342d98c211ee20432006c00d0a42023c08684df0059023e0068021011d00b62be86c10d72008450c894a801b011c7c886571c36406400684c9005a148490f924720e100b62be80471f22195c80c8e1b001a132428082bf030e0ca4061807128de1a3426f85a3005a2762006c57d0d82011c35c85011f22386c9f18b37023e060400640718196033c9f1404780e215f4023886e816b02d40944071a0e201c439f41358306128a038c4ad0cb212b470d809d0e81008670d813f004207d43a0402182924f8c09f857d0042026c45f8071057d008609f8021026905262be919920e2386c1c08365027e1b042be83830aae4f8c0108aa5019e3cdc0a488bf1876235c0ad81911ee1056e9f1921f248d04fe2be88d70d82))))) (q (q (q (ReplayFast.packedGroup 6 0x297c33140398d8609b4639806e804b004426e868d004a146c01c87ed2466197410882308073145c26e80390f7a3d4427e4039804a00e428a85171cb2133485f83af1a6100e60128515255642fc27d911a803b1b0c28d826d01da0ee406d868d0722107c36185170022137407680810ede13f4081801d1d52501c0558184804b146c28a851704da00943618c73099a004426e826d004a1b0c639851717e6116401c801313e2145401a835109763a5c77e8e5f02b2010c09d403980220d4413680250d8631cc28a8517002213745f989c508b200e46f49480807312ec26683b9292e3a5c77e8039008a38ea012c5150a2e00441a981fb034e00e400883530a2a07ec0d3803f00ca019c28b84dd0d1a19241408085021600940b5911f228a084410e839d1ded021614093cd0a2a069c0fd84dd0d1a007c06e80e9223e451434385bd010a3a2c0b194290b1250f42f785f907aa515486b8620810b37b40b481b707a9019628a8517002a021401c404381e60554601403f8a2a466c9514039899a12ec757401da7de244a008c68d00221374108801d24f60902008c51b0a2e010c00e801111d61374346803f0c92432427e803907fd00fe28c88eb0a2a451c13687e50086004426e868d00ca0ae401f81a922f901967c484dd0d1a170477b404380861924475826d09ba0ddc0d6404391d6007400884dd0d1a43c41e384fc803b146c00e8519083e0d5200ec5170d1a004426e8e110d9e0494878864704da007427e80930fca0a1200ec26d0d1a004426e8e1121e216dc2da86470a32176c00e85f1124608f200ec68d0022137470886cf024a43c42db8f7f0b6a191c28c826d0bb617c473e81aa8023145c008826d00ca146c3a14011803a0c4418780430021019628d801d0a2a10441ed404582e60562021c64927fe021428d9145004a042c1e592748023146c00e801106220c3c34184dd0c924ffc0429145004a042c1e88d3108a206d200ec311061e010c00e8065004a0f8428d8f88803b1454187831100864f24008826d09ba145c28c84fb032a05ac00e8045223e138447293ae808b0c3c188804327921a0c008826d09f606542c583da803b3f8c3248191041a0072021c01106220c3c341826d09ba474c28a8085008601141f8803f0eae14640c8819513d608340b5801d897617fc9434011861e09b400e80110a2a146c0458045007e1d5c3538fb11bd20abc712839b0de5022e187801d0116021613684dd0c9202141bb80411fc5022e00e8515002e137427e810914b60f6a00ec5150142146c8ee801d0142022c28d939f09ba1a340538311061e1a0c35a86b90cb2412419d40a7814e191c1878b490142022c28d939f0366424c8768e2a814f028400e88290a3607ea050c08b1e7e1272045c01d04da028428a808b0c8e3c5c1ab851b2011022e136801d18e614540e585191c7e145c31c88a307360e9c0d1401d8a2a1a9c136801d275e0d5c1d681ca803b1a9c136868d0a3600741d2808b01fa07e45a480be8117007428d851703d6014a00ec30f003a146c0df86a706221a0c136868d03f6022c09f8189026a029c09381b303622d2419f833b0cb504fe28d81fb037e1a9c13684dd09c20f340dd813f0fae04d60ff86f3013a0692045c30f0a3607ec353826d09ba1a347f1865d011604d41e681ba8397381c22041bf8756146c7e641bba73a4e8496741b58622094c9d08762835f14541ed41ad9f122c4402941ab804a4b4c08541a98a2e004c28d8056834f072c0e641a596920ad20d1c53900d601a403382c511ce3bfa0d0c351093d067e0ee80ec833336f43584141821a40ec0a08870832f095c92941938ac601c20c8c4790999061e8418e2483070a040d341819f7e003209ac135030607da0b8c7790fd24da20afc14302be147c006415f82861654059414393be02dc0a1815f13b5050e4ef8171028505e6027869882e31ff49888129137d050e4ef80b702e2061c0c089bf06121a440a189d50ad205e44b24143a57e050a0c0c0030a2a0604424418782e226fc05b89df0eaa016a0b8c7eb02e2275c0c389d3121e273c001800d13be013c023818b85e637c20c3c17113ae000c0068187132e008c2b28964830f05c44eb890f139e000c00689df009e1fac3bd936882e305c44ef804f030e157c4b241878fd61dec411882102de235401189cf132e0bc48a8931b1e1e0e3c24982cf0b3213e20c0c00313ae15744e9817991aa00c20b8c55d13a5057ea518046805b27e4023802d13360bbc05b85f513a100b60168149883e020a016c0830292182c02389e105e600b431689f70c9e19943f487f11ef21e0405b911102be0d9c4e88e1d12d1057e0a4802d0d3e38120a4c0830c8e177a016c0b7010605244fd812f104a00b44f985590aba27d44f788d508ca008c4f080310b26266c4e887e113ed00b600189f50176158c4b989ef12e20fd401680bc829325a42b2855f13ea000c4f940978b2a02ea023c17102be05e40b8851f02be05c435f80b70292262c4c485650ab2257c4c385d709be25fc4bc80970616263c2d7928d0ed21f7c02341799306158c295898882e3264405b81491316057c346851700a2187c9bc8221012e05c426f8003131215942b1895f0cba260a0b8c15f130e0efc2ac855d06ce26244c186c118e5057e4c2815f017505260a485150292) (ReplayFast.packedGroup 6 0x1b32030c12b0066051c71e90e90e3e398202fc80900b501760018da8804b0094509805d0ab6283202ec0251426156428a8a1a804b050c02e8a21016e036c01280ef1f8a1d4c7d580b7144a466c00e8153268e2692012c003143642bc1fa802480bb02dc06d815f09be000c4bb86f90b12460451287f700322692022c0a100c2247c04287fb008a159c49640458f36011402f80a100c2247c031805d0a5224441eb84b908dd011602f80a100c2247c0228065071600c402188990ace024a030c05f008a04bc03040a180be011409780a100c3018484e40a18142251404280c30ff50286022812f00ca0e2c018805f0e564dec44c80a110b215a404940a1808a04bc02f82a500c9024e008892c80c347dc3ef405f80be0d7404287fb0ece01140308e470125017e04287fb0ece035c05f805f008a01941c58695014238441aa804500ca0e2c01893a71fae02aa050c5b3008a01941c580310d2a018c18780e91fae086c5a4946b0d820b448ee86090d7a0d5405085891ead03a6022806507161a541aa80ab80ba0184055405f8d160114032838b00621a5402e8061070a017c7089419064e02ae81d8e2c80bf0114032838b00620e141c385b300be1394055405f808a01941c5869500be018405e84e31f260d5474840dd8c9a3b0405d40d7810a1fec28d80bb0187000c28a80aa810b0114097869c80cb011404287d9008a035c032805f00c6018433786910186227c02788af1d0e235c326856f01d21caa061c0450d22037406188c481d31ed42a340dd818646dc3b48f67008a1a3c1ae869101ae019400788cf11b2156c465855d0a46232206bc065008a018406180d70cda19c43488589241e1b0c35c864d118a0dac21a88dc81af0114042869a818701140428128817f22dc8db88f281571d9c05580c3236e02fa061c76711d246dc05540bf8ab623b2042c065010a1fec0618045001e253405f87fb0186248c4a2856301ae159442c40d78046247a061c7dd00c6018432186410ce619d432687b30ece017c03180610d861ad435b856f06d6151c1b0901511d902fe022800f0ff61d9c02f80c3017e236444a8aaf11e502fe3ee86410c9a018403186430cea16ac02280dd017e088405e80d70ece1b0c46a86b706d64f3c47485691075035e44588d50ad220c205fcf790e8e035c05f888481bb011402d82210ece037444091b7110d03763a380d780ba018414d40c38ff61d9c04940bfa4a22202055c8ad0ab622ba042c08500c9024e049872a810b1fec04280ab0ff6021439540ab8ff61d9c049d1b711f1022e2b1800c810b1f74154864080cb01943fd87670125019602281290062011604280450116240405580650a56241a032c56500c9022e2b48064810b022c042888100ca022c04280bf0aca224205fc08500ca022c02f805d017e20540e480f302fe1c6c3bf911110c102fe29b80aa810b019404580ab00ba018417888f70e961df42b283930392030c06b80bf0109035e04580ab04520212061c8730a6e204a05fc2f100ba018447b874b0efa0e4c3a48f6702f60c6a042c0d70a6e02da032c08b0156019402e8061106202144238835017e20b411482950e923d9c18d80f7102214dc05d40bf80ca011441f808b10620bb44164085815614ac0558065008a20fc427808b1062017403080850a5e210417888f7097a1d343f892d126e6182c30a8853182e0d72045c01d0176022c03280bf0186212c2ad88468187157c2b48924817f14ac055408b817e1594001808b001902fe04580651075022e055806501ba20d404580c3108e03dc05f40c380ca037441a808b01de46dc3b48f670006213c04280c310a6445c41640dd8156159406d800300e2022c001807101e614cc41340db800602ea05fc527102102ae032885d0aca15a4055894680cb058405f800300c902fe49d806502c2156c055c515126101960b0806511f9029e08280ba80cb01140b089091182029c44d894700be01848db808b23b61d9c07782210ef21c4403240a782c2029a050cef31d5a0e34776409391c646dc4524081a30202ea022c0450a3e02ac42e80810ad224c2040c0ab10ba02fc44d895b0126253c050805f00c6017403088c111fa4d1c3b5874b0fa6020414d84b70c8502fe049894f0d16028447880448127256c84e87e30eda024c47e40a192b602ac42e80450d8e1abc46085690ad624c44908c731346226c050894e8157256c46080ab129e42743f1876d236e23f2055c0ab14ea0112055c89b014f256c43e88c100ba018411480a70e8a0a6a053c05f1f564d1c47e40a180ba018484e89572365024e8db88c0811725048db40858aca158c4214067803a02ea022c0450166019c2b2885c8103017403091b3129e15ac1fa892080cf230447e91b70ed61f4c033894f213a256a033c8d500cb158c49040458166251a021c5bf00860a2c34a80788087003c027869d0176003c743864d0086013c40086db0b7e198c25e85170105010e79e8070807f145c28a84cc804b158c501401d8a320066008826d004a00c43618c7300322fcc0128011003200c413686c318e606ba00cc26d0022009401886c318e601bc008802500621b0c1368f1718e6146c3f68af10a2e0a9c00c886b0039006610c8515006207ac00c893f0ac6246a00cc2190a2a04bc34e88010db6020c01880190c9a)) (q (ReplayFast.packedGroup 6 0x28611080ce8127001c6858ba11956024409487fb1ef24ed460440898126001c685868f000e342c04485b11a110226048804f01121cbc04881290ff63de46048b2904ce02767df8caa8127193c6844091800e00c468540879ef2527c51482f72766215a042cfbf123901de11f820c80c7000c2bf80ba80bf013c998404d8176414c1b58581009a1b04685828b1b260bc41c787790ece1f7466989950c7d013661e80bb1dc23244184873f0c9a414c1b580031b02334c361828b1266364c4ca93cf086a1dac2d887d3011a3c7c53890f51ac101160228f9a806719846ec402d802214ea013c02d004e01dc02f8033004600ac54f8569003a34ba019c04d00c6017c019805b044202140438fc924a21362043c04f02f21fec4008f790db63efc0068cad163a062c660405f82c2013419586c1010e426402f82ab04420cac09786990ff63de47df8a830ad6330202fc6c10d16017c02d86830b6a0b7c8fa8730810f32dc010830b0c4e3ecc89c87fb01de3de43b383150442016c8a48091121901de01680830a3a019a037c09d013e38d2032d4a30c320d6416c4063809a018c20f806506c61b0c09783f9044205f4037406599ae186458e822f1e363362031c04d0292018c20f832b00ca335c2d7902b16390196097832b06c61b0c18580650d32528c3fd8f79062a08840378c7301b22152032c30b025e2d6c1d0869901be1fec3fc84f107a6509c5a64063883e3674a518b5e80c331cc42a4027805a009c0b08d4300c2145c6b480d9130101861b186c302fa0584955405581221b84388402782c2350c016804d1b4601546cf80611a262d849b382f3230e4cfc8f7864f0faa1e0439d875d22223f3c0ce802680c305840268d4301ca0156323868b00aa0d9c81c8023255501564c08529254500b602a8161009a00b403c806300ca016c0259205010e01845e98ee717a10186114806100ed021e5af8ee716b901965ea8cdb1a260bc4983806480c708840318bd519b6344c17880658386368a031c22100ca2e5c7df875d100a2e8c0258ae50c4e018c7d9406580ca01da042c32b005501de65682f1025e1184146800d21be1a62032c221265201867df87590db6070c46f8d111f7e3de43bc875d100a45442cc8060805b01345d88cef196e0bc4016822103863502031c461051900b602681611a86020c178802d061604bc00a80211b8e0ac41b580dc805b2a7c0318569077a0884697810100590156026816100aa350c0418cb700ca2a7c2b48d2f00c6088402d80738202254c32283f503064522031c30b153e0c543ae856500c50196185808311aa349402d8221062a1d742b18063900a018614687d880ab01540308063025e01cc03b88d500ca02141148b590aca28da042d289049501de0378221251209fa039c32b0d3201dc3fd88d51ef201bc110807280ef14a408c40739f7e4a2462f4065971a29346db80f90a2e2f02031ce870c9a01840278063163a0ac45cb40639c3200ac19581790ff63de47df822100b6017c1e782de80ab0154030cbd500b32d8466d862f1b45015602a848b192d01565ad8bcf025e08a415892890c9a3a1c64a404d82c2306c0268c270ac61474038404d809a311457d862700aa1a742ca8c0b188a2bec02c81d100ee021a02cc8050f0244446054055988a2bec0268c0b051a3ecc402878102da013408f86c1188a2bec02a8a63098e14d41468fb31816189c29485d904b1015660582f30aca047c1468fb3100a1e041a48535010d0136622804d0a3a02ec346839116fe010c62088d52539013661381930a2a49c2025d329263e2e8a019cd250ac634ea013c26f1f7e082c165837b076e095200bc4bd03a2404200ac05b25da25c405e40018002051c02a8001009a031475880c7006638f473080630fb61b9c383813d22b239e2000c02700aa031475880c71dde027c04e80331c7a376c02b840911d6005400b8ec91cc2104c8a985e10dce0814383800122b2097473c83350a1e1e1a013c055018a3ac40638eef01923c0405780331c7a3bec025848f00b2015c20488eb2802009c7648e611df2270c5008293150200b402880b505d2071202cc04500aa013409580c91e02123c02580c51d62031c77780af006638f409e81471cf239840cd80591e06018c03087db071a1b8c77a86ef0d660b0c78240639dde38f4145829308d63fcc76440598336165c0ba4055808a00cc71e805900aa40a409580351d9239840318f0300e63bec24d80650dce1c8409e814d1cf2390c7588a8101a602c48a987db03a63d24777828b07160aec17e407380c63c0c02a80351cc201640198e3d027a053473c8e431d6202c4095852122b205d438285970dca3c0408a914e80c7021402c803311f601540098035012601cc0318f01029a133c0c6935303721abc3b1854b090d024e730814d150101ce03980858a0a3bea039c05511f63be4013801300b200cc71e83bb029a3ac405880731d3606e40b391610a7a3bfc24a84670f061122039c045006638f402c8055002a23ec77c80351cc2018c780814d1d6202c41dd90291d92009c09580d5027a133c73c845d022e01cc18e86e302ae1b2477a90d3000101960958707027a50dc73c4063808a23ec77c83bb0096015401a8e6120523b240138059006638f42369041082e1b9c028878907be04f4687822301a6) (ReplayFast.packedGroup 6 0x2bc166849300890186346800680ab1a34034806b0146029429c90ff1ba2377432c8de10c7624bc2ad893880a723bc6dd405185e63ba430e87790fd21f9c335403d81de0152015c61d18ad008601080b30a3e0086015803b00ce020c05d802b00a204a43fd8f7900a6018454d803d01c603bc010831a80c302ec097806f10d20fd403087cb0ab2254c6fd800c80df016c6fd8d2880c321a41fa87cb12a608847df8107196d014e015805102521fec3a380bb01061a2c454807116f21cac3a886df0ab20fd460d8bf70f9625cc13d895304424f4414d806d0e250146007802a80934a240bb8db6807b1b5c5d9403b8a2a001a016c01d000d00ae611802b1a5a158c2ae8d490006350a010c229004100ae65e802d1552020c011802b00a100e631b80f4805b15a46958d3880572edc3178d5480271a4c7e78f6f0e1d001e05d851d0026001c00786c12132020c290841500261b0400383670056000c80c806f0652160444b8b3d23d23e2408e86ea80573a747444007801e00ac094804f00060004016800700720cac5e088330a42267201cc001009e04a4015802d000e0c2c40086db0026156c4468bc900723eb45e3403982521fec3ee804f225a14fc43d40078ff63de43608003140e4ecc003855b165500b6360800311a6281c458402b8252013c3608003000200ac2ad8259181500ae36c800680270004009869500560da42328078805708341108003005a1d744028129005500b6042927080270004001800f009e1b041368013041a0884702857b1ab5004e829838504da160480c86c10c9211940168013099214848188896805b0c0c263883c802714043608acf0c9240640018329099201fc8458a78801f00040184005847e043a000c001083e0004009800511aa003c770802d0175003e0098001000a2354007802d81c6146c08d8072801f04bc08c4005800a1454007402b846e490c539400f800a004c007809f0152087c4b1400f801e0014000802b070604cc361801300b650442c0802d025e1a7404387fa805b0d942628b01216616a2015d0530009003e770800580260f6c009800100b60d9473f8f872122001446b8253017611344ba4005800a004c000805b21220d94053803c800b004c000805b212239fc1b2868b0d2a0d4424f93cb0176113426e92ba80031b0c024802d01e20014007802b00260004077803880030004030803b03ce004c01a914507d60fdc029403b8026000401583651c5e00ec0c7876301d602ec0988af080c300ac05d403b81de0014007802b002600e694d9131253d00d61b281eb05ea01f4713402f8d7212cc35b402d80ce00ae000836500261b0c70481ef0056007c01691af0b0629f443383b4805b0004002802b003e382400986c30b3a01bc35c809528d1007e70486c301520e0c00f819e80571a54000800501e200b4015873e805b1b0c1c18ffd033d00ae36181ef06ca01ec70484c9235e160c35980ad034201f405c400580020d9400986c31c320dfc46b8e87000a38240f78d27203201ec53e802b01e1001600280ba80570d947fe803b211e01f47f38252800b04a440187c90ff63de446b856f0002004c015801d000a00b40e085170b36020a016ce8706fe0d943618e2101da3ff42ba80c10b9d00ae000837f06ca1b0c2c883b10132028c472803906010006000802d1dc200aa016c00f0026000403b852910a9001672a80928003004c0008e87001e1b0c01a836300c1000604080011bce0832000c081005e1a540029459005a0e9c000402d806a0d8c324835701021a5404788d718fe167c016408f810200bc34a800528b21a54000814f06a102063618013006a0d8c03d802f0cb23864040407b85ae04da01ac02f0d2a001401a800f19461a643fd8f7900f6004c53d808f0c0e003c928942b0a2a2192047ca5114ce4adc51d407b806a01de0098076806b5164770804f0d2a00041a18057280200d48a3402f805e3b8403d802f0266004c007850121ea17ea03dc02f0a022a5c047836306fe406403d80ad11460df473e408f86c6004c3618081801e018603085fa803f29f417d801e805f004c0178077801e29fa017c8d70a0a1b0c0099459138a00bc46b8e8706fe013c54b94211fae02041a18076810350840278695138a0d0429d84ff0d1a0b8403bc2c5252500be28388d6803f1614a3440138b12000c00981530101004e00f8013005e04bc46b800f013a000c36186b9241e19349408339108a0dac007809d0006501c0f58dc901de43040068c63198a1a447c68698805f1b0c1c88845005d007e00988d7001e027436188b9003e0e44017c67d01c2154435c920f280e0bec86381e92381007e46b800f013a000c12d4013813a000c3618013003e192c065401f805e004e04e80770d86483c0098a971529004e27286c30d720e0c0f6844f0cb20e0c2a890771e4a044c0b2801f002602ac001808e8157235c00181330d2a144c07d9061290e451a04ec0db013a016c46a87a11459027636180ab215e1754679809c8157146c05588d5121e1fb2055c51b24fa107ca30409d87ea2fca049c18100e102462bb8170811303442a080bc800f02440038d0b02521fec7bc80890126016c60482210139024e0558d048113024c0558d050046024434580891a0e16cc9d591d5120625ac38085b88157302400384291a15))) (q (q (ReplayFast.packedGroup 6 0x2c3958ce907160bc40038ca9019a4e4c1c782210ab615743bc8d931aee3de49129148802f000400a801317c6000c005872b19d207040f78d2105e2478c2ad855d01de364c88f8d76802b0004395801317c6007c119800312ba0054690803d005a192a00ac0010e5633a41789393000e32a2009c0010006002c36080310aba35da003c00112ba001c00480030016156c2ae8d931aee145c01a8038801300046d780bb0ab2158c0058d7709be145c01190a918fa00845f1810505e2005c012400780021cac00f80071b5e02ec28b8d4d012200645f14007800233a44ae80030d82002c2ad855d1b2635dc3d78517006a2f8c6a680270119000600380090d2a0004007c01d00f10026003801d0012001c00780130afe002c01d81bc8013001c007801301c6010400e84dd0011004e34a815b0419003e009800f000e00dc00a805b0f4238fc04440378442001c09487fb1ef214540494013800e0074000869500f2004c0078007006e012c02d4037800e1a5443480f502b619142a08f8709ba3a1401b40138026001c00086950afe08340ad8078809715642bf800a8093157402140478a9e002a01ac5010e664064001832903be132401a40338a3a14841b28742803f011c00f803314d1011e00592a70ab6012a01ac07d065e38ba016c6c306ca00b415b85830b0a228401a80ac8067145400f804715a9007e00f8d1d0a7a000c02e80bb003a146c5ef802500924d2a00fc03300ce0e2c2ca895100ba007a019cbdf18a236cc672862f16d9007e1b28033003e22842c1885e803f46bc1b285950066235ca2380951142007c71a404b8a2a363a024cda90016339414587790e8e3de43b38049038e07446288fc50ac236cc4ff93470dfe23da024cc510efe1f243bc87671b523394145830b0176145c010859b0ade46040a989ff06bd011e2b48d8e808b051447540438006002a004c009257500f60048d6c806f00249dd4033801240e2018c0091d0100be0048904805b00243584029801a32c45cf82f10466172497f4027804e1f84395402786161f8438a8db28037002493d880c80271564005c161001600b4009400b803601e4017801b0066009c025800b0026001c277801b006204a43fd8f791f7e200436d812f02de19ac02f84b9097e2e5c7bc8747053a0c6c01486d28067004c0058221006d00be009800b005e08840198037802a001a019c013003600c409488050f02200436d812f18162dfc01b92cb06ea4c6a017c013003600c409487fb0e8e302c3958b7f1f6a2ff200dc0010027004c9c892aa8027002400d8d9b188a336c00580131b3e00bc5ea83911a2600cc110805116c100ce01e825e805f009c0098d9f0c36311466d830b267a368a009c01b1b36336c0098c45004e24f4005802318fa0fd432288d50f962f542ee8d1304424b442e58fbe80371454009c009001602ec3608e8117aa0164622400b80161484009400b8016006c0b08024803700cc003400b804e00cc17b801b1302002c0098595051a503ca4e400b80361054009859514c62b24146869b0ff61ec4019802f157248f47e58221001619dc27b83d307b21b4456340338a2a004a00dc51f0027006c83a929d00261594541830b004e12f40198ac9000e189434e811123fa200407782210db608347879149149a01945634033802615940098027146e0bcc3148527002e25b2009c071002636540b080331b35004e00d800d1a1a009c0098d970c2a010c5078045179a1f846cc40458a4e00b46cd4043803634340388ac500860032009c01b1a1a003456280710026283c021cdf716b1004e00d8d0d00e200340098c930086366c28d800680871afc1a3863080270c2c1b680270086366c5ac82f30026371c8078d9701422f32021c0070c4a012200dc1610002006a01bcb7f00863102019d4a305b100be07980f71571006e4c085152545002e8cb8d570ad62ae2004c6ab0d5a0024345823f006e4204107801b15a500260198061005e002434586ad0d121aac0a8843f0872110c81d82b9091201a44778db9001500ce0178151008a018401780090d161ab4344868d0d5610247c480e7057235e40198052808b052c01740338d1a0514086402f8d161a340178dd900660084022841d083637541e48dd6808b524c019c0330886376a019c0091ba600cc017c43f0d161a2431c86890d1635ca005c68b0d120482004c00b008a048c004802f0cf614248b38604808b002400580450cfe3fbc19e400980121a2c3448a148013002c123804505ca1a2402783a706860cc40048dc31b82015401280470252200439c827280ab1ab435286ab025a413c07f40098d121a2c00486a0809f002c34586ad0d4a1a2434686ab1bb6013c85e86a10996149401280f702820662004c68d0011006e34685210175002e022801b005e002c17c82fb0d4a282a005c0450d161a2411f806111de37141cb868d00150116346800b008a015438b86ab0d5a08f47fb82d529c50156344834d0d161a3411f8dc5000e23ba022c67f0d12464416a82d325f500be34586890c661a2c3448b6b008a376c1cb86a50642011403080691bb60e5c02a86a5005e29f2034c68b0d12242a022c0550d161a943448b6b0e2e3fdca5d8ddb06aa04ac0918dc1030e370c02282d72321011618e86a51bc21adc35a8611065a407c6008dcf1bbe) (ReplayFast.packedGroup 5 0xdc008400f8b5e001a006c5190006005c006800f15e2145c23c847d08e614548a28103003647fc79d84a7241d006e28b8e5909ba51e401a8023008d003e28c800b001d005e01f800d8a3614640048351001a3c02008c071002e0062006c51922ee002e005851b09ba100c27e400b8016042428d851700ad002e28c80028013146428d851700ae002426e83fb214a000a004c5190a2e002402285170022137400d805d0d4218e476440098a321454008800109ba145c27e804d07a6002400c803700161e5c010400b8f9e236c00340098a2a00440058071001200ba005c0010a2e013411985770fd2000428b804d09ba13f41e980110a06145428d8025001a00a401b82a90cc500260058041001100b62ad804280170024005802d0085010628a800a807300f4009803b0c5e0052002c351000900ce01980390a6e000a01cc5150066147c02740218842008201bc4bd004100d629e8762805b156c016402f8ac600ea005c07100961934005920f0ab2008a005c039000e012c327805f0516016c01b8071000602ec2ac80410a2e002c010802f006a4b42025c28b00b6001c03880510ab2012c00540358fd2473401a405180e2000c05d88d50082145c000802123e64d22025c007051600dc01c8003017601043f0805f00c601e2017c4df005e0a1c02d864d1d0e00e4178851b05fe0d5476f40418a2e008463e918c80070104025800300a1012e28a80418176145c0258c1300b2010405d804b000e019c02980630002019499e830b00a9018e03187a080cb02ec28b804d8c36008200bc197002d008e2c4800a803f013401140018002007a014c001005100160008004809b0004026402580020092030c00100e9017e000808c80bb0004477405b80024ec202cc001251501560008d3e80a70004537405180022602027c0011af1012e00092a280830004942403d80022efa01dc001186100e60008c14806f0004601403580022fd2016c0011879009e0008b68804700045e5401980022f7200bc001194100560008cc6802700045a5400980022e12003c001000e00246d740078002001c2b28ad880130004001800b000e157c56c40078002004c00a8d210e56005c5f18007001232a406692b1003d005e0008013002a34846d78ce90e56001c2b18ca903e635da00ac001002636bc96380010d86004c6d78ce90e562354018801f17c608cc7df87590176156436d8517001600846a684bd0c02198a009c001002a006469088d50026000c00b8289043e057409c40178002000c00c8d2106ca005c0098be30d821cac04d84c500da03041da837f19520a445b84019800200540098be30006)) (q (ReplayFast.packedGroup 2 0x10c005800f0aba00ea007c00904f600cc0218fc511a21d641b587d31d82193478f8038801b001405d400b8086157401e4009802a01240458014800b146400585170d42007428c8517001a002400580050036005c00084dd00220f4c27e80ef001e222200dc0370031005e01b8070800b14b431c80048023) (q (ReplayFast.packedGroup 1 0x2c003800d0086003c000855d001200ec0158012801f1b0484c80028017002c03080070086157401c400b800e00240058071003218bc013400b800e) (ReplayFast.packedGroup 0 0x584002800301761b040008031005a007a000c005012e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30264 : (runProg 6 (evenMask 217) (s30264,get4 s30264 0) p30264).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H4 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h56 h64 h68 h84 h90 h93 h107 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s30264 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3862,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z810,(R Z4855 u117 117),Z810,Z810⟩,⟨Z1762,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1762,Z1762⟩,⟨(R Z2660 u123 123),Z6900,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z290,(R Z4191 u90 90),Z290,Z290⟩,⟨Z1049,(R Z4969 u93 93),Z1049,Z1049⟩,⟨(R Z1971 u110 110),Z5454,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2961 121),Z7298,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z470,Z4431,Z470,Z470⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5083 u84 84) u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5609,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3417,(R Z7761 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z679,(R Z4755 u84 84),Z679,Z679⟩,⟨(R u127 Z1588 127),(R Z5201 u90 90),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u127 (R u107 Z2433 107) 127),Z5766,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3993 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z864,Z4892,Z864,Z864⟩,⟨(R (R Z1844 u4 4) u44 44),(R (R Z5359 u90 90) u117 117),(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨Z2681,(R Z6949 u28 28),Z2681,Z2681⟩⟩,⟨⟨(R u71 Z324 71),(R Z4256 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1106,Z4995,Z1106,Z1106⟩,⟨(R u71 Z2007 71),Z5492,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u108 Z3117 108),Z7423,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z522,Z4547,Z522,Z522⟩,⟨(R Z1363 u28 28),(R (R Z5109 u84 84) u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z5648 u117 117),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,Z3471⟩,⟨⟨(R u7 Z716 7),Z4778,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1643,Z5237,Z1643,Z1643⟩,⟨Z2489,Z5830,Z2489,Z2489⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4075,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4922,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u68 Z1863 68),(R Z5391 u90 90),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7038,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4307 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1137 7),(R Z5017 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2052,(R Z5534 u93 93),Z2052,Z2052⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7510,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u68 Z583 68),Z4655,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1393 u123 123),(R Z5136 u84 84),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u46 Z2302 46),(R Z5683 u117 117),(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3522⟩,⟨⟨Z758,Z4800,Z758,Z758⟩,⟨(R u1 Z1672 1),Z5269,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2570,Z6226,Z2570,Z2570⟩,Z3753⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4123 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z4942 u90 90),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u46 Z1926 46),(R Z5424 u93 93),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u56 Z2897 56),(R Z7135 u28 28),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u65 Z422 65),Z4364,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1174 71),(R Z5061 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2117 121),(R (R Z5568 u93 93) u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3341,Z7635,Z3341,Z3341⟩⟩,⟨⟨Z632,(R Z4735 u90 90),Z632,Z632⟩,⟨(R Z1473 u61 61),(R Z5170 u84 84),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5715,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3574⟩,⟨⟨Z790,Z4826,Z790,Z790⟩,⟨Z1740,Z5305,Z1740,Z1740⟩,⟨Z2613,Z6710,Z2613,Z2613⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3868,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z823 1),Z4862,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1789 u43 43),(R Z5342 u90 90),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2665 u123 123),Z6918,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z294,(R Z4200 u93 93),Z294,Z294⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4977 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z1976 u110 110),Z5465,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7309,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z484,Z4463,Z484,Z484⟩,⟨(R u57 Z1239 57),(R Z5089 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z5613 u117 117),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3427⟩,⟨⟨Z689,(R Z4761 u84 84),Z689,Z689⟩,⟨(R Z1600 u93 93),Z5211,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u127 (R u107 Z2439 107) 127),Z5772,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4024,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z875,(R (R Z4905 u84 84) u90 90),Z875,Z875⟩,⟨(R u108 Z1849 108),(R Z5366 u90 90),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u56 Z2685 56),(R Z6961 u28 28),(R u56 Z2685 56),(R u56 Z2685 56)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4268 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1118,Z5000,Z1118,Z1118⟩,⟨(R u71 Z2016 71),(R Z5504 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3203 126),Z7443,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z540 u67 67),Z4564,(R Z540 u67 67),(R Z540 u67 67)⟩,⟨Z1369,(R Z5117 u84 84),Z1369,Z1369⟩,⟨(R u108 Z2279 108),Z5657,(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3493⟩,⟨⟨(R u7 Z723 7),(R (R Z4785 u90 90) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1650,(R Z5243 u117 117),Z1650,Z1650⟩,⟨(R Z2504 u110 110),Z5841,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4084,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z924,Z4926,Z924,Z924⟩,⟨Z1893,(R Z5398 u90 90),Z1893,Z1893⟩,⟨(R u126 Z2818 126),Z7059,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),Z4327,(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u7 Z1145 7),Z5034,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2071,(R Z5543 u93 93),Z2071,Z2071⟩,⟨Z3317,(R Z7529 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u108 Z588 108),Z4668,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1439,(R Z5142 u84 84),Z1439,Z1439⟩,⟨Z2334,Z5691,Z2334,Z2334⟩,Z3530⟩,⟨⟨Z770,Z4807,Z770,Z770⟩,⟨(R u65 Z1695 65),(R Z5273 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6382,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4144 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z974,(R (R Z4948 u90 90) u117 117),Z974,Z974⟩,⟨(R u46 Z1933 46),Z5433,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R (R u56 Z2903 56) u64 64),(R Z7178 u28 28),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4383 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u56 Z1189 56),(R Z5067 u84 84),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z5582 u93 93) u117 117),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3376,(R Z7646 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R Z649 u93 93),Z4739,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5176 u84 84),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z5730,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3593⟩,⟨⟨Z797,Z4832,Z797,Z797⟩,⟨Z1746,(R Z5316 u90 90),Z1746,Z1746⟩,⟨Z2634,Z6887,Z2634,Z2634⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3975,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z845 65),Z4877,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u107 Z1805 107),(R Z5347 u90 90),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2669,(R Z6922 u28 28),Z2669,Z2669⟩⟩,⟨⟨(R u7 Z305 7),Z4227,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1082,Z4984,Z1082,Z1082⟩,⟨(R u7 Z1986 7),Z5471,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3022 57),(R Z7333 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4499 u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u121 Z1277 121),(R Z5095 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2233 107),(R Z5628 u117 117),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3441⟩,⟨⟨(R Z702 u110 110),(R Z4766 u84 84),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5218 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u127 (R u107 Z2444 107) 127),Z5781,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4055,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z881,(R Z4909 u84 84),Z881,Z881⟩,⟨(R u68 Z1854 68),(R Z5371 u90 90),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2713 u120 120),Z6980,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4284 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1124,Z5006,Z1124,Z1124⟩,⟨(R u71 Z2022 71),(R Z5519 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z7451 u28 28),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨Z575,Z4583,Z575,Z575⟩,⟨Z1375,(R (R Z5123 u84 84) u117 117),Z1375,Z1375⟩,⟨(R u108 Z2283 108),Z5665,(R u108 Z2283 108),(R u108 Z2283 108)⟩,Z3505⟩,⟨⟨(R u71 Z739 71),(R Z4789 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1654,Z5250,Z1654,Z1654⟩,⟨(R u57 Z2518 57),Z5855,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3708⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u67 67) 68) u84 84),Z4096,(R (R u68 (R Z188 u67 67) 68) u84 84),(R (R u68 (R Z188 u67 67) 68) u84 84)⟩,⟨Z940,Z4931,Z940,Z940⟩,⟨Z1902,(R Z5406 u90 90),Z1902,Z1902⟩,⟨(R u56 Z2828 56),Z7073,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨Z387,Z4340,Z387,Z387⟩,⟨(R u71 Z1158 71),Z5040,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2079 u120 120),(R (R Z5547 u93 93) u117 117),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3323,(R Z7589 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u108 (R u68 Z592 68) 108),Z4688,(R u108 (R u68 Z592 68) 108),(R u108 (R u68 Z592 68) 108)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5151 u84 84),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5698 u117 117),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3547⟩,⟨⟨Z777,(R Z4814 u93 93),Z777,Z777⟩,⟨Z1706,Z5287,Z1706,Z1706⟩,⟨Z2596,Z6486,Z2596,Z2596⟩,Z3778⟩⟩,⟨⟨⟨Z268,(R Z4160 u84 84),Z268,Z268⟩,⟨(R (R Z994 u4 4) u28 28),Z4954,(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨Z1951,(R Z5439 u117 117),Z1951,Z1951⟩,⟨(R u57 Z2941 57),(R Z7217 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z446,(R Z4396 u93 93),Z446,Z446⟩,⟨(R u56 Z1197 56),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u46 Z2141 46),Z5591,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3384,Z7725,Z3384,Z3384⟩⟩,⟨⟨Z653,Z4745,Z653,Z653⟩,⟨Z1556,(R (R Z5188 u84 84) u117 117),Z1556,Z1556⟩,⟨(R Z2423 u43 43),Z5736,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3610⟩,⟨⟨Z802,Z4839,Z802,Z802⟩,⟨Z1753,(R Z5321 u90 90),Z1753,Z1753⟩,⟨Z2643,(R Z6891 u28 28),Z2643,Z2643⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3987 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z853 65),(R Z4885 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1821,(R Z5353 u90 90),Z1821,Z1821⟩,⟨(R u56 Z2677 56),(R Z6936 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4239 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4989,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),(R Z5484 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7359 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z515 u43 43),Z4528,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5103 u84 84) u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z5636,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3447⟩,⟨⟨(R u7 Z707 7),Z4771,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1638,(R Z5228 u93 93),Z1638,Z1638⟩,⟨(R u46 Z2469 46),(R Z5819 u117 117),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3656⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4064,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z897,(R Z4914 u84 84),Z897,Z897⟩,⟨(R u108 (R u68 Z1859 68) 108),(R Z5377 u90 90),(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6995 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4292 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1128,Z5013,Z1128,Z1128⟩,⟨(R u56 Z2042 56),(R Z5525 u93 93),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u127 (R (R Z3260 u123 123) u125 125) 127),Z7489,(R u127 (R (R Z3260 u123 123) u125 125) 127),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u108 Z579 108),(R Z4636 u117 117),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R Z1389 u123 123),(R Z5130 u84 84),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u108 Z2288 108),Z5670,(R u108 Z2288 108),(R u108 Z2288 108)⟩,Z3512⟩,⟨⟨(R u71 Z746 71),(R Z4794 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1658,Z5258,Z1658,Z1658⟩,⟨(R u121 Z2547 121),Z6046,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3742⟩⟩,⟨⟨⟨(R (R u68 (R Z192 u67 67) 68) u84 84),(R Z4107 u117 117),(R (R u68 (R Z192 u67 67) 68) u84 84),(R (R u68 (R Z192 u67 67) 68) u84 84)⟩,⟨Z958,(R (R Z4938 u90 90) u93 93),Z958,Z958⟩,⟨(R Z1922 u117 117),(R Z5418 u93 93),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z2874 u117 117) u120 120),Z7084,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u1 Z398 1),Z4347,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1167 71),(R Z5052 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2083,(R (R Z5562 u93 93) u117 117),Z2083,Z2083⟩,⟨Z3333,(R Z7594 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z621,Z4704,Z621,Z621⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5165 u84 84),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5710,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3568⟩,⟨⟨Z783,(R Z4819 u93 93),Z783,Z783⟩,⟨Z1726,Z5293,Z1726,Z1726⟩,⟨Z2608,(R Z6550 u28 28),Z2608,Z2608⟩,Z3789⟩⟩,⟨⟨⟨Z272,(R Z4172 u84 84),Z272,Z272⟩,⟨Z1030,Z4959,Z1030,Z1030⟩,⟨Z1962,Z5447,Z1962,Z1962⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7255 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z459,(R (R Z4407 u93 93) u117 117),Z459,Z459⟩,⟨Z1210,(R (R Z5078 u84 84) u90 90),Z1210,Z1210⟩,⟨Z2171,Z5598,Z2171,Z2171⟩,⟨Z3390,(R Z7746 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z663,(R Z4751 u84 84),Z663,Z663⟩,⟨(R Z1578 u63 63),(R Z5196 u90 90),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u107 Z2428 107),Z5761,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3615⟩,⟨⟨Z806,(R Z4845 u117 117),Z806,Z806⟩,⟨Z1757,(R (R Z5329 u90 90) u93 93),Z1757,Z1757⟩,⟨Z2651,Z6895,Z2651,Z2651⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3863,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z811,Z4857,Z811,Z811⟩,⟨Z1765,(R (R Z5338 u90 90) u93 93),Z1765,Z1765⟩,⟨(R Z2661 u123 123),Z6901,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z291,Z4193,Z291,Z291⟩,⟨(R Z1072 u117 117),(R Z4971 u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1972 u110 110),Z5456,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2962 121),Z7302,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z473,Z4432,Z473,Z473⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5084 u84 84) u90 90) u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z5610,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3422,(R Z7766 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z680,(R Z4757 u84 84),Z680,Z680⟩,⟨(R u127 Z1589 127),(R Z5203 u90 90),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u127 Z2435 127),Z5768,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3995 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z868,Z4896,Z868,Z868⟩,⟨(R u108 Z1846 108),(R Z5361 u90 90),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2682,Z6950,Z2682,Z2682⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4260 u90 90) u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1112,Z4996,Z1112,Z1112⟩,⟨(R u71 Z2010 71),Z5494,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z3119 u123 123),(R Z7434 u28 28),(R Z3119 u123 123),(R Z3119 u123 123)⟩⟩,⟨⟨(R u107 Z529 107),Z4548,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R Z1364 u28 28),(R (R (R Z5111 u84 84) u93 93) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z5653,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z3472⟩,⟨⟨(R u7 Z719 7),(R Z4780 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1644,Z5239,Z1644,Z1644⟩,⟨(R u108 Z2497 108),(R Z5833 u117 117),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4079,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z915 u90 90),(R Z4923 u93 93),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u108 (R u68 Z1864 68) 108),(R (R Z5393 u90 90) u117 117),(R u108 (R u68 Z1864 68) 108),(R u108 (R u68 Z1864 68) 108)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7055,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4308 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1139 7),Z5019,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2058,(R Z5535 u93 93),Z2058,Z2058⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7512 u28 28),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u108 Z585 108),(R Z4657 u117 117),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1426,(R Z5138 u84 84),Z1426,Z1426⟩,⟨(R u46 Z2304 46),Z5685,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3524⟩,⟨⟨Z764,Z4801,Z764,Z764⟩,⟨(R u65 Z1689 65),Z5270,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2576,Z6342,Z2576,Z2576⟩,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4128 u84 84) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z968 u67 67) u84 84),(R Z4944 u90 90),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1928,(R Z5425 u93 93),Z1928,Z1928⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),Z7158,(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4371 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1175 71),(R Z5063 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2119 121),(R Z5570 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3372,Z7637,Z3372,Z3372⟩⟩,⟨⟨Z638,Z4736,Z638,Z638⟩,⟨(R u126 Z1541 126),(R Z5172 u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5725,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3579⟩,⟨⟨Z794,Z4827,Z794,Z794⟩,⟨Z1741,(R Z5308 u117 117),Z1741,Z1741⟩,⟨Z2619,Z6884,Z2619,Z2619⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3875,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z825 1),(R Z4864 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1790 u43 43),(R Z5344 u90 90),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2666,Z6919,Z2666,Z2666⟩⟩,⟨⟨Z295,Z4215,Z295,Z295⟩,⟨Z1076,Z4979,Z1076,Z1076⟩,⟨Z1977,Z5466,Z1977,Z1977⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7310 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z487 u90 90),Z4476,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u57 Z1242 57),(R Z5090 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2226 107),Z5615,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3428⟩,⟨⟨Z692,(R Z4762 u84 84),Z692,Z692⟩,⟨Z1606,Z5212,Z1606,Z1606⟩,⟨(R u107 Z2440 107),Z5774,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4028,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z876,(R Z4906 u84 84),Z876,Z876⟩,⟨(R u68 Z1851 68),(R Z5367 u90 90),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2686,Z6971,Z2686,Z2686⟩⟩,⟨⟨(R u71 Z332 71),(R Z4272 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1119,Z5002,Z1119,Z1119⟩,⟨(R u71 Z2018 71),(R Z5511 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3204 126),(R Z7444 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z546,Z4571,Z546,Z546⟩,⟨Z1370,(R Z5119 u84 84),Z1370,Z1370⟩,⟨(R u108 Z2280 108),Z5658,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3500⟩,⟨⟨(R u7 Z725 7),(R Z4786 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1651,Z5245,Z1651,Z1651⟩,⟨Z2507,(R Z5843 u117 117),Z2507,Z2507⟩,Z3692⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4091,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z926,Z4927,Z926,Z926⟩,⟨Z1894,(R (R Z5399 u90 90) u117 117),Z1894,Z1894⟩,⟨(R (R Z2821 u117 117) u120 120),Z7063,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z368 71),Z4331,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1146 7),Z5036,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2074,(R Z5544 u93 93),Z2074,Z2074⟩,⟨Z3319,(R Z7568 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u68 Z589 68),Z4675,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5146 u84 84),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2336,Z5693,Z2336,Z2336⟩,Z3531⟩,⟨⟨Z771,Z4808,Z771,Z771⟩,⟨(R u65 Z1698 65),Z5275,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6394,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4148 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z977,(R Z4950 u90 90),Z977,Z977⟩,⟨(R u46 Z1935 46),Z5435,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),Z7200,(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4384 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u56 Z1191 56),(R (R Z5069 u84 84) u117 117),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u121 Z2126 121),Z5587,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3378,(R Z7650 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R Z650 u93 93),Z4741,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1553,(R Z5178 u84 84),Z1553,Z1553⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5732,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3594⟩,⟨⟨Z798,(R Z4834 u117 117),Z798,Z798⟩,⟨Z1749,(R Z5317 u90 90),Z1749,Z1749⟩,⟨Z2635,Z6888,Z2635,Z2635⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3979 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z847 65),Z4881,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1814 u67 67),(R (R Z5348 u90 90) u117 117),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u56 Z2671 56),Z6923,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u7 Z312 7),Z4228,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1088,Z4985,Z1088,Z1088⟩,⟨(R u7 Z1987 7),Z5481,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3033 57),Z7341,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z492 u90 90),Z4508,(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5096 u84 84),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R u107 Z2241 107) u123 123),Z5630,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3443⟩,⟨⟨(R Z703 u110 110),(R Z4768 u90 90),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5224 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u127 (R u107 Z2446 107) 127),(R Z5784 u117 117),(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,Z3649⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4056,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z882,(R Z4910 u84 84),Z882,Z882⟩,⟨(R u108 Z1855 108),(R Z5374 u90 90),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6990,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4285 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1125,Z5007,Z1125,Z1125⟩,⟨(R u71 Z2023 71),(R Z5521 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 Z3257 127),Z7481,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u108 Z576 108),Z4584,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1379,(R Z5125 u84 84),Z1379,Z1379⟩,⟨(R u108 Z2284 108),Z5666,(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3506⟩,⟨⟨(R u71 Z740 71),(R Z4791 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1655,Z5251,Z1655,Z1655⟩,⟨(R u121 Z2535 121),(R Z5858 u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),Z4099,(R u68 (R Z189 u67 67) 68),(R u68 (R Z189 u67 67) 68)⟩,⟨Z942,(R Z4933 u117 117),Z942,Z942⟩,⟨Z1919,(R (R Z5408 u90 90) u117 117),Z1919,Z1919⟩,⟨(R u56 Z2829 56),Z7076,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u1 Z389 1),Z4341,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1161 71),(R Z5043 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2080 u120 120),(R Z5549 u93 93),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3325,(R Z7590 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z599,(R Z4695 u117 117),Z599,Z599⟩,⟨(R Z1445 u84 84),(R Z5152 u84 84),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5700,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3563⟩,⟨⟨Z779,(R Z4815 u93 93),Z779,Z779⟩,⟨Z1712,(R Z5288 u117 117),Z1712,Z1712⟩,⟨Z2602,(R Z6494 u28 28),Z2602,Z2602⟩,Z3780⟩⟩,⟨⟨⟨Z269,(R Z4163 u84 84),Z269,Z269⟩,⟨(R (R Z995 u4 4) u28 28),Z4955,(R (R Z995 u4 4) u28 28),(R (R Z995 u4 4) u28 28)⟩,⟨Z1953,Z5443,Z1953,Z1953⟩,⟨(R u57 Z2945 57),Z7225,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z452,(R Z4399 u93 93),Z452,Z452⟩,⟨(R u56 Z1200 56),(R (R Z5075 u84 84) u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u46 Z2143 46),Z5592,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3385,(R Z7735 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z654,Z4746,Z654,Z654⟩,⟨Z1558,(R Z5193 u90 90),Z1558,Z1558⟩,⟨(R Z2425 u63 63),Z5741,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3611⟩,⟨⟨Z803,Z4841,Z803,Z803⟩,⟨Z1754,(R (R Z5323 u90 90) u117 117),Z1754,Z1754⟩,⟨Z2645,Z6892,Z2645,Z2645⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3988 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z854 65),Z4887,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1824,(R Z5355 u90 90),Z1824,Z1824⟩,⟨(R u56 Z2678 56),Z6937,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u71 Z320 71),Z4247,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4991,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),Z5488,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7360 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z517 u43 43),Z4532,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5105 u84 84) u93 93),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z5639 u117 117),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,Z3456⟩,⟨⟨(R u7 Z710 7),Z4772,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1640,(R Z5229 u93 93),Z1640,Z1640⟩,⟨(R (R Z2479 u44 44) u64 64),Z5821,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4067 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z909,(R Z4915 u84 84),Z909,Z909⟩,⟨(R u68 Z1860 68),(R (R Z5378 u90 90) u117 117),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2735,(R Z6996 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z344 7),(R Z4295 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1129,Z5014,Z1129,Z1129⟩,⟨(R u56 Z2044 56),(R Z5526 u93 93),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7491 u28 28),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R u68 Z580 68),Z4643,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1390 u123 123),(R Z5131 u84 84),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u108 Z2294 108),Z5680,(R u108 Z2294 108),(R u108 Z2294 108)⟩,Z3515⟩,⟨⟨(R u71 Z748 71),(R (R Z4795 u90 90) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1663 1),Z5260,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2548 121),Z6114,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3749⟩⟩,⟨⟨⟨(R (R u68 Z193 68) u84 84),(R Z4108 u117 117),(R (R u68 Z193 68) u84 84),(R (R u68 Z193 68) u84 84)⟩,⟨Z961,(R Z4939 u90 90),Z961,Z961⟩,⟨(R Z1923 u117 117),(R Z5420 u93 93),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u56 Z2884 56),(R Z7097 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u65 Z415 65),Z4352,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1169 71),(R (R Z5057 u84 84) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2105 u43 43),(R Z5564 u93 93),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨Z3335,(R Z7595 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z625,(R Z4715 u117 117),Z625,Z625⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5166 u84 84),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5711,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3569⟩,⟨⟨Z785,(R Z4820 u93 93),Z785,Z785⟩,⟨Z1729,(R Z5294 u117 117),Z1729,Z1729⟩,⟨Z2610,(R Z6562 u28 28),Z2610,Z2610⟩,Z3801⟩⟩,⟨⟨⟨Z287,(R (R Z4176 u84 84) u117 117),Z287,Z287⟩,⟨Z1032,Z4960,Z1032,Z1032⟩,⟨Z1963,Z5448,Z1963,Z1963⟩,⟨(R u121 Z2951 121),Z7294,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z461,(R (R Z4408 u93 93) u117 117),Z461,Z461⟩,⟨Z1222,(R (R Z5080 u84 84) u90 90),Z1222,Z1222⟩,⟨(R u108 Z2177 108),Z5600,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3412,(R Z7752 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u46 Z665 46),(R (R Z4752 u84 84) u90 90),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R Z1579 u63 63),(R Z5197 u90 90),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2429,Z5762,Z2429,Z2429⟩,Z3616⟩,⟨⟨Z807,Z4847,Z807,Z807⟩,⟨Z1758,(R (R Z5330 u90 90) u93 93),Z1758,Z1758⟩,⟨Z2652,Z6896,Z2652,Z2652⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3864,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z814 1),Z4860,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1787 u43 43),(R Z5340 u90 90),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2663 u123 123),Z6902,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨Z292,Z4195,Z292,Z292⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z4972 u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z1974 u110 110),Z5457,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2963 121),Z7307,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z479,Z4440,Z479,Z479⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5086 u84 84) u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z5611,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3424,(R Z7768 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z683,(R Z4758 u84 84),Z683,Z683⟩,⟨(R u127 Z1597 127),(R Z5206 u90 90),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u127 Z2437 127),Z5769,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3632⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4004,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z869,(R Z4899 u117 117),Z869,Z869⟩,⟨Z1847,(R Z5363 u90 90),Z1847,Z1847⟩,⟨(R u56 Z2683 56),Z6957,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4263 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1114,Z4997,Z1114,Z1114⟩,⟨(R u71 Z2012 71),(R Z5495 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3200 126),Z7439,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u107 Z535 107),Z4559,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1365 u28 28),(R Z5115 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R u107 Z2277 107) 108),Z5655,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,Z3475⟩,⟨⟨(R u7 Z720 7),Z4782,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1646,Z5240,Z1646,Z1646⟩,⟨(R u108 Z2498 108),Z5838,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4080,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4924,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1871,(R Z5395 u90 90),Z1871,Z1871⟩,⟨(R u126 Z2815 126),Z7056,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R Z4315 u93 93),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R u7 Z1141 7),Z5029,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2061,(R Z5536 u93 93),Z2061,Z2061⟩,⟨(R u126 Z3303 126),Z7513,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4659 u117 117),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1427,(R Z5140 u84 84),Z1427,Z1427⟩,⟨Z2310,Z5687,Z2310,Z2310⟩,Z3527⟩,⟨⟨Z765,Z4805,Z765,Z765⟩,⟨(R u65 Z1692 65),Z5271,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6362 u28 28),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4136 u84 84) u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z969 u67 67),(R Z4945 u90 90),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u46 Z1929 46),(R (R Z5427 u93 93) u117 117),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),Z7173,(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4372 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1182,(R Z5065 u84 84),Z1182,Z1182⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5575 u93 93),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3373,Z7638,Z3373,Z3373⟩⟩,⟨⟨(R Z646 u93 93),(R Z4737 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u126 Z1542 126),(R Z5173 u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5726,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3589⟩,⟨⟨Z795,Z4828,Z795,Z795⟩,⟨Z1743,(R Z5314 u90 90),Z1743,Z1743⟩,⟨Z2623,Z6885,Z2623,Z2623⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3881,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z840 65),Z4866,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1791 u43 43),(R Z5345 u90 90),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u56 Z2667 56),Z6920,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨Z296,Z4216,Z296,Z296⟩,⟨Z1077,Z4981,Z1077,Z1077⟩,⟨(R u7 Z1981 7),Z5467,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7322 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z489 u90 90),Z4488,(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R u57 Z1248 57),(R Z5091 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2228 107),Z5625,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3430⟩,⟨⟨(R Z700 u110 110),(R Z4763 u84 84),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1614,Z5214,Z1614,Z1614⟩,⟨(R u127 Z2441 127),(R Z5775 u117 117),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4051 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z877,(R (R Z4907 u84 84) u93 93),Z877,Z877⟩,⟨(R u108 Z1852 108),(R Z5368 u90 90),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2694,(R Z6972 u28 28),Z2694,Z2694⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4275 u90 90),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1121,Z5004,Z1121,Z1121⟩,⟨(R u71 Z2019 71),(R Z5513 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3206 126),(R Z7447 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z547,(R Z4575 u117 117),Z547,Z547⟩,⟨Z1372,(R Z5120 u84 84),Z1372,Z1372⟩,⟨(R u108 Z2281 108),Z5661,(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3501⟩,⟨⟨(R u71 Z733 71),(R Z4787 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1652,Z5247,Z1652,Z1652⟩,⟨(R u57 Z2509 57),Z5845,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z178 68),Z4092,(R u68 Z178 68),(R u68 Z178 68)⟩,⟨Z935,Z4929,Z935,Z935⟩,⟨Z1897,(R Z5401 u90 90),Z1897,Z1897⟩,⟨Z2825,Z7070,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z369 71),Z4332,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1148 7),Z5037,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2077 u120 120),(R Z5545 u93 93),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3321,(R Z7578 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u108 (R u68 Z590 68) 108),(R Z4679 u117 117),(R u108 (R u68 Z590 68) 108),(R u108 (R u68 Z590 68) 108)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5149 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2339,(R Z5694 u117 117),Z2339,Z2339⟩,Z3534⟩,⟨⟨Z774,(R Z4809 u117 117),Z774,Z774⟩,⟨(R u65 Z1700 65),Z5285,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2589,(R Z6410 u28 28),Z2589,Z2589⟩,Z3775⟩⟩,⟨⟨⟨Z247,(R Z4151 u84 84),Z247,Z247⟩,⟨Z983,(R Z4952 u93 93),Z983,Z983⟩,⟨Z1937,Z5436,Z1937,Z1937⟩,⟨(R u57 Z2939 57),Z7203,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z436,(R Z4391 u93 93),Z436,Z436⟩,⟨Z1193,(R Z5071 u84 84),Z1193,Z1193⟩,⟨(R u121 Z2128 121),Z5588,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3380,(R Z7691 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R Z651 u93 93),Z4743,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1554,(R Z5181 u84 84),Z1554,Z1554⟩,⟨(R u46 Z2370 46),Z5733,(R u46 Z2370 46),(R u46 Z2370 46)⟩,Z3596⟩,⟨⟨Z799,Z4836,Z799,Z799⟩,⟨Z1750,(R Z5319 u90 90),Z1750,Z1750⟩,⟨Z2640,Z6889,Z2640,Z2640⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3983,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z849 65),Z4883,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1818,(R Z5350 u90 90),Z1818,Z1818⟩,⟨(R u56 Z2672 56),Z6927,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u7 Z316 7),Z4231,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1097 u30 30),Z4986,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1990 7),Z5482,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3071,(R Z7353 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z493,Z4516,Z493,Z493⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5097 u84 84),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z5632,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3445⟩,⟨⟨(R Z704 u110 110),Z4769,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1634,(R Z5225 u93 93),Z1634,Z1634⟩,⟨Z2454,Z5817,Z2454,Z2454⟩,Z3651⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4059 u90 90),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z884,(R Z4911 u84 84),Z884,Z884⟩,⟨(R u68 Z1857 68),(R Z5375 u90 90),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6992 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4288 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1126,(R Z5008 u117 117),Z1126,Z1126⟩,⟨Z2030,(R Z5522 u93 93),Z2030,Z2030⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),Z7482,(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u68 Z577 68),Z4624,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1381,(R Z5127 u84 84),Z1381,Z1381⟩,⟨(R u108 Z2286 108),Z5667,(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3509⟩,⟨⟨(R u71 Z742 71),(R Z4792 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1656,Z5252,Z1656,Z1656⟩,⟨(R u121 Z2541 121),(R Z5864 u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3737⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z4100,(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨Z943,Z4935,Z943,Z943⟩,⟨(R Z1920 u117 117),(R Z5410 u90 90),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u127 Z2868 127),Z7077,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u1 Z392 1),Z4343,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1163 71),Z5045,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2081 u120 120),(R Z5559 u93 93),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3326,(R Z7591 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z609,(R Z4696 u117 117),Z609,Z609⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5153 u84 84) u117 117),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5703 u117 117),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3564⟩,⟨⟨Z780,(R Z4816 u93 93),Z780,Z780⟩,⟨Z1723,Z5290,Z1723,Z1723⟩,⟨Z2605,(R Z6538 u28 28),Z2605,Z2605⟩,Z3783⟩⟩,⟨⟨⟨Z270,(R Z4168 u84 84),Z270,Z270⟩,⟨(R (R Z996 u4 4) u28 28),Z4956,(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨Z1954,Z5444,Z1954,Z1954⟩,⟨(R u57 Z2946 57),(R Z7249 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z453,(R Z4400 u93 93),Z453,Z453⟩,⟨(R u56 Z1202 56),(R (R Z5076 u84 84) u90 90),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u46 Z2154 46),(R Z5594 u117 117),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3386,(R Z7739 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u46 Z656 46),(R Z4747 u117 117),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1559,(R (R Z5194 u90 90) u93 93),Z1559,Z1559⟩,⟨(R (R Z2426 u43 43) u63 63),Z5745,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3613⟩,⟨⟨Z804,Z4842,Z804,Z804⟩,⟨Z1755,(R Z5325 u90 90),Z1755,Z1755⟩,⟨Z2646,Z6893,Z2646,Z2646⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3989,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z856 65),Z4889,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1830,(R Z5356 u90 90),Z1830,Z1830⟩,⟨(R u56 Z2679 56),Z6940,(R u56 Z2679 56),(R u56 Z2679 56)⟩⟩,⟨⟨(R u71 Z321 71),Z4248,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4992,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),Z5489,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z7401 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z518 u43 43),Z4535,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1341,(R (R Z5107 u84 84) u93 93),Z1341,Z1341⟩,⟨(R u108 (R u107 Z2273 107) 108),Z5641,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z3469⟩,⟨⟨(R u7 Z713 7),Z4776,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1641,(R (R Z5231 u93 93) u117 117),Z1641,Z1641⟩,⟨(R u108 Z2485 108),(R Z5824 u117 117),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4068 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4917 u84 84) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u108 Z1861 108),(R Z5380 u90 90),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6999 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z4296 u90 90),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u7 Z1132 7),Z5015,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u56 Z2047 56),(R Z5530 u93 93),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z7501,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u108 (R u68 Z581 68) 108),Z4644,(R u108 (R u68 Z581 68) 108),(R u108 (R u68 Z581 68) 108)⟩,⟨(R Z1391 u123 123),(R Z5132 u84 84),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2295,Z5681,Z2295,Z2295⟩,Z3519⟩,⟨⟨(R u71 Z749 71),(R Z4797 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1666 1),Z5261,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2556 u117 117),(R Z6130 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3750⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4115,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z964 u67 67) u84 84),(R Z4940 u90 90),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1924,(R Z5421 u93 93),Z1924,Z1924⟩,⟨(R u56 Z2885 56),Z7107,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4355 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1171 71),(R Z5058 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5566 u93 93),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3337,(R Z7596 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z626,(R Z4716 u117 117),Z626,Z626⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5167 u84 84),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5712,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3570⟩,⟨⟨Z787,(R (R Z4822 u93 93) u117 117),Z787,Z787⟩,⟨Z1734,Z5296,Z1734,Z1734⟩,⟨Z2611,Z6666,Z2611,Z2611⟩,Z3803⟩⟩,⟨⟨⟨Z288,(R Z4183 u84 84),Z288,Z288⟩,⟨Z1044,(R Z4962 u117 117),Z1044,Z1044⟩,⟨Z1966,(R Z5450 u117 117),Z1966,Z1966⟩,⟨(R u121 Z2952 121),Z7295,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z462,(R Z4415 u93 93),Z462,Z462⟩,⟨(R Z1229 u84 84),(R (R Z5081 u84 84) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2187 u110 110),Z5601,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3413,(R Z7754 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u46 Z667 46),(R Z4753 u84 84),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1585,(R Z5198 u90 90),Z1585,Z1585⟩,⟨(R u127 Z2430 127),Z5763,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3617⟩,⟨⟨Z808,Z4852,Z808,Z808⟩,⟨Z1760,(R (R Z5332 u90 90) u93 93),Z1760,Z1760⟩,⟨Z2655,Z6898,Z2655,Z2655⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3866,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z817 1),Z4861,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1788,(R Z5341 u90 90),Z1788,Z1788⟩,⟨(R Z2664 u123 123),Z6905,(R Z2664 u123 123),(R Z2664 u123 123)⟩⟩,⟨⟨Z293,(R Z4199 u93 93),Z293,Z293⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z4975 u93 93) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z1975 u110 110),(R Z5460 u117 117),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z7308,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨Z481,Z4443,Z481,Z481⟩,⟨Z1235,(R (R Z5088 u84 84) u93 93),Z1235,Z1235⟩,⟨(R u108 (R u107 Z2222 107) 108),Z5612,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3425⟩,⟨⟨Z684,(R Z4760 u84 84),Z684,Z684⟩,⟨(R u127 Z1598 127),Z5209,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u107 Z2438 107),(R Z5770 u117 117),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3633⟩⟩,⟨⟨⟨Z35,Z4023,Z35,Z35⟩,⟨Z873,(R Z4904 u84 84),Z873,Z873⟩,⟨(R u68 Z1848 68),(R Z5365 u90 90),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u56 Z2684 56),Z6959,(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4264 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1115,(R Z4998 u117 117),Z1115,Z1115⟩,⟨(R u71 Z2013 71),Z5501,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3201 126),Z7442,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u107 Z538 107),Z4560,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1368,(R Z5116 u84 84),Z1368,Z1368⟩,⟨(R u108 (R u107 Z2278 107) 108),Z5656,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,Z3491⟩,⟨⟨(R u7 Z722 7),(R Z4784 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1649,Z5241,Z1649,Z1649⟩,⟨(R u108 Z2499 108),(R Z5839 u117 117),(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4083,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z917,Z4925,Z917,Z917⟩,⟨Z1879,(R Z5397 u90 90),Z1879,Z1879⟩,⟨(R u126 Z2816 126),(R Z7058 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R Z4316 u93 93),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R u7 Z1143 7),Z5030,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2067,(R Z5540 u93 93),Z2067,Z2067⟩,⟨(R u126 Z3306 126),Z7520,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u108 (R u68 Z587 68) 108),Z4667,(R u108 (R u68 Z587 68) 108),(R u108 (R u68 Z587 68) 108)⟩,⟨Z1430,(R Z5141 u84 84),Z1430,Z1430⟩,⟨(R Z2321 u61 61),(R Z5689 u117 117),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3528⟩,⟨⟨Z768,Z4806,Z768,Z768⟩,⟨(R u65 Z1694 65),Z5272,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6370,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4143 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z971,(R Z4946 u90 90),Z971,Z971⟩,⟨Z1931,Z5432,Z1931,Z1931⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z7174,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4380 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1184,(R Z5066 u84 84),Z1184,Z1184⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5579 u93 93),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3375,Z7641,Z3375,Z3375⟩⟩,⟨⟨Z647,Z4738,Z647,Z647⟩,⟨(R u126 Z1546 126),(R (R Z5174 u84 84) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z5728 u117 117),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3591⟩,⟨⟨Z796,Z4831,Z796,Z796⟩,⟨Z1744,(R Z5315 u90 90),Z1744,Z1744⟩,⟨Z2632,Z6886,Z2632,Z2632⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3973,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z843 65),Z4876,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u107 Z1799 107),(R Z5346 u90 90),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2668,Z6921,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z304 7),Z4224,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1079,Z4983,Z1079,Z1079⟩,⟨(R u7 Z1984 7),(R Z5469 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3020 57),Z7332,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z490 u90 90),Z4492,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u121 Z1276 121),(R Z5092 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2230 107),Z5627,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3437⟩,⟨⟨(R Z701 u110 110),(R (R Z4764 u84 84) u117 117),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5215,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2443 127),Z5777,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4052 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z879,(R Z4908 u84 84),Z879,Z879⟩,⟨(R u108 (R u68 Z1853 68) 108),(R (R Z5369 u90 90) u117 117),(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨Z2695,Z6973,Z2695,Z2695⟩⟩,⟨⟨Z334,(R Z4283 u90 90),Z334,Z334⟩,⟨Z1123,Z5005,Z1123,Z1123⟩,⟨(R u71 Z2021 71),(R Z5514 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3208 126),(R Z7448 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R (R Z570 u4 4) u28 28) u44 44),(R Z4576 u117 117),(R (R (R Z570 u4 4) u28 28) u44 44),(R (R (R Z570 u4 4) u28 28) u44 44)⟩,⟨Z1373,(R Z5121 u84 84),Z1373,Z1373⟩,⟨(R u108 Z2282 108),Z5664,(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z3503⟩,⟨⟨(R u71 Z736 71),(R Z4788 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1653,Z5248,Z1653,Z1653⟩,⟨(R u57 Z2512 57),(R Z5848 u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3703⟩⟩,⟨⟨⟨(R u68 Z185 68),Z4095,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z938,Z4930,Z938,Z938⟩,⟨Z1899,(R (R Z5404 u90 90) u117 117),Z1899,Z1899⟩,⟨(R u56 Z2826 56),(R Z7072 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 Z370 71),Z4339,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1149 7),(R Z5038 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2078,(R Z5546 u93 93),Z2078,Z2078⟩,⟨Z3322,(R Z7588 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u108 Z591 108),Z4687,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R Z1443 u90 90),(R Z5150 u84 84),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5696,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3545⟩,⟨⟨Z775,(R Z4813 u93 93),Z775,Z775⟩,⟨(R u65 Z1704 65),Z5286,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2592,Z6442,Z2592,Z2592⟩,Z3776⟩⟩,⟨⟨⟨Z267,(R Z4152 u84 84),Z267,Z267⟩,⟨(R Z992 u28 28),Z4953,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z1947 u54 54),Z5437,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u57 Z2940 57),(R Z7205 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z440,(R Z4392 u93 93),Z440,Z440⟩,⟨(R u56 Z1195 56),(R (R Z5073 u84 84) u90 90),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2136,Z5590,Z2136,Z2136⟩,⟨Z3382,(R Z7695 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z652,Z4744,Z652,Z652⟩,⟨Z1555,(R Z5185 u84 84),Z1555,Z1555⟩,⟨Z2401,(R Z5734 u117 117),Z2401,Z2401⟩,Z3609⟩,⟨⟨Z800,Z4838,Z800,Z800⟩,⟨Z1752,(R Z5320 u90 90),Z1752,Z1752⟩,⟨Z2642,Z6890,Z2642,Z2642⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3985 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z851 65),Z4884,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1819,(R Z5352 u90 90),Z1819,Z1819⟩,⟨(R u56 Z2673 56),Z6934,(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨(R u7 Z317 7),Z4235,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4987 u117 117),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),Z5483,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z7357 u28 28),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z514,Z4524,Z514,Z514⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5098 u84 84) u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z5634 u117 117),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3446⟩,⟨⟨Z705,(R Z4770 u93 93),Z705,Z705⟩,⟨Z1637,(R Z5227 u93 93),Z1637,Z1637⟩,⟨Z2463,Z5818,Z2463,Z2463⟩,Z3653⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4060 u90 90),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z887,(R Z4913 u84 84),Z887,Z887⟩,⟨(R u108 Z1858 108),(R Z5376 u90 90),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6993 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4291 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1127,Z5010,Z1127,Z1127⟩,⟨(R u56 Z2036 56),(R Z5524 u93 93),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u127 (R (R Z3259 u123 123) u125 125) 127),Z7488,(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩⟩,⟨⟨Z578,Z4631,Z578,Z578⟩,⟨Z1384,(R Z5128 u84 84),Z1384,Z1384⟩,⟨(R u108 Z2287 108),(R Z5668 u117 117),(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3510⟩,⟨⟨(R u71 Z745 71),(R Z4793 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1657,Z5256,Z1657,Z1657⟩,⟨(R u121 Z2542 121),Z6030,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3738⟩⟩,⟨⟨⟨(R (R u68 (R Z191 u67 67) 68) u84 84),Z4103,(R (R u68 (R Z191 u67 67) 68) u84 84),(R (R u68 (R Z191 u67 67) 68) u84 84)⟩,⟨Z954,(R Z4937 u90 90),Z954,Z954⟩,⟨(R Z1921 u117 117),(R (R Z5413 u90 90) u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u127 Z2869 127),Z7083,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u1 Z396 1),Z4344,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1165 71),Z5049,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2082 u120 120),(R Z5560 u93 93),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3328,(R Z7592 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z620,Z4703,Z620,Z620⟩,⟨Z1461,(R Z5155 u84 84),Z1461,Z1461⟩,⟨(R Z2347 u125 125),Z5709,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3566⟩,⟨⟨Z782,(R Z4818 u93 93),Z782,Z782⟩,⟨Z1724,Z5292,Z1724,Z1724⟩,⟨Z2607,(R Z6542 u28 28),Z2607,Z2607⟩,Z3784⟩⟩,⟨⟨⟨Z271,(R Z4171 u84 84),Z271,Z271⟩,⟨Z1023,Z4958,Z1023,Z1023⟩,⟨Z1957,Z5446,Z1957,Z1957⟩,⟨(R u57 Z2947 57),(R Z7254 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z456,(R Z4403 u93 93),Z456,Z456⟩,⟨Z1203,(R (R Z5077 u84 84) u90 90),Z1203,Z1203⟩,⟨(R (R Z2160 u44 44) u58 58),Z5596,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3388,(R Z7742 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z657,Z4749,Z657,Z657⟩,⟨Z1574,(R Z5195 u90 90),Z1574,Z1574⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z5748 u117 117),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3614⟩,⟨⟨Z805,Z4844,Z805,Z805⟩,⟨Z1756,(R (R Z5328 u90 90) u93 93),Z1756,Z1756⟩,⟨Z2649,Z6894,Z2649,Z2649⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3991,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z859,(R Z4890 u117 117),Z859,Z859⟩,⟨(R (R Z1843 u4 4) u44 44),(R Z5357 u90 90),(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,⟨Z2680,Z6941,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z322 71),(R Z4255 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1105,Z4994,Z1105,Z1105⟩,⟨(R u7 Z1997 7),(R Z5490 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u108 Z3114 108),(R Z7413 u28 28),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4539 u117 117),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1358,(R (R Z5108 u84 84) u93 93),Z1358,Z1358⟩,⟨(R u108 (R u107 Z2274 107) 108),Z5645,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3470⟩,⟨⟨(R u7 Z714 7),Z4777,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1642,(R Z5233 u93 93),Z1642,Z1642⟩,⟨(R u108 Z2487 108),Z5826,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4071,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4921 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u108 (R u68 Z1862 68) 108),(R Z5390 u90 90),(R u108 (R u68 Z1862 68) 108),(R u108 (R u68 Z1862 68) 108)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7037,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4300 u90 90) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1135 7),Z5016,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u56 Z2049 56),(R Z5532 u93 93),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7503,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u108 Z582 108),Z4652,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R Z1392 u123 123),(R Z5133 u84 84),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u46 Z2300 46),Z5682,(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3521⟩,⟨⟨(R u71 Z751 71),(R Z4799 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1668 1),Z5266,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2560,Z6162,Z2560,Z2560⟩,Z3752⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4116,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z4941 u90 90),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1925,(R Z5423 u93 93),Z1925,Z1925⟩,⟨(R u56 Z2888 56),(R Z7132 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4356 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1172 71),(R Z5060 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2115 121),(R Z5567 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3339,(R Z7633 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z629,(R Z4733 u84 84),Z629,Z629⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5168 u84 84) u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5713 u117 117),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3572⟩,⟨⟨Z788,(R Z4824 u93 93),Z788,Z788⟩,⟨Z1735,Z5301,Z1735,Z1735⟩,⟨Z2612,Z6682,Z2612,Z2612⟩,Z3805⟩⟩,⟨⟨⟨Z289,(R Z4184 u84 84),Z289,Z289⟩,⟨Z1046,(R Z4968 u93 93),Z1046,Z1046⟩,⟨Z1969,Z5452,Z1969,Z1969⟩,⟨(R u121 Z2953 121),(R Z7297 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z467,(R Z4416 u93 93),Z467,Z467⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5082 u84 84) u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z5604 u117 117),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3415,(R Z7757 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4754 u84 84) u93 93),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u127 Z1586 127),(R Z5200 u90 90),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2431,(R Z5764 u117 117),Z2431,Z2431⟩,Z3618⟩,⟨⟨Z809,Z4854,Z809,Z809⟩,⟨Z1761,(R (R Z5333 u90 90) u93 93),Z1761,Z1761⟩,⟨Z2658,Z6899,Z2658,Z2658⟩,Z3861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30264 ok30264)
