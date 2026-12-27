import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s25332 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 117658213859356) (lf 90117) (lf 90117)) (node (lf 26940786663433) (lf 8412724203990356328502) (lf 26940786663433) (lf 26940786663433)) (node (lf 14430134467) (lf 7453250294686092181516) (lf 14430134467) (lf 14430134467)) (lf 3162391)) (node (node (lf 109960827576454) (lf 128656551526476) (lf 109960827576454) (lf 109960827576454)) (node (lf 11437512784544503578662) (lf 8634103157169387765832) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1008925627905638600) (lf 7231871356900223533078) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3244363)) (node (node (lf 14161207443) (lf 7822338307344378200092) (lf 14161207443) (lf 14161207443)) (node (lf 13624729795) (lf 1117019159478976602) (lf 13624729795) (lf 13624729795)) (node (lf 13134604257418382180388) (lf 855785095410728998) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3383707)) (node (node (lf 14966595743) (lf 1026943867054456872) (lf 14966595743) (lf 14966595743)) (node (lf 1646729) (lf 7305676339897124077576) (lf 1646729) (lf 1646729)) (lf 958565) (lf 125351036780555))) (node (node (node (lf 1204359) (lf 15301640232) (lf 1204359) (lf 1204359)) (node (lf 26941055131661) (lf 8486421113790339317824) (lf 26941055131661) (lf 26941055131661)) (node (lf 972894631594852500) (lf 7969885229540465754124) (lf 972894631594852500) (lf 972894631594852500)) (lf 3244321)) (node (node (lf 112711552868493) (lf 15301640282) (lf 112711552868493) (lf 112711552868493)) (node (lf 1107989974220062870) (lf 1053954470105006156) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123159531061404) (lf 6125039693076896153626) (lf 123159531061404) (lf 123159531061404)) (lf 3473755)) (node (node (lf 10256777044239291965446) (lf 1026906483659063324) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 125908377182403) (lf 7305541231908302716936) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805189808295) (lf 107764488110128) (lf 135805189808295) (lf 135805189808295)) (lf 12214255627)) (node (node (lf 123708011454623) (lf 7527172396562072010796) (lf 123708011454623) (lf 123708011454623)) (node (lf 1495254455082893324) (lf 7969876220142187741192) (lf 1495254455082893324) (lf 1495254455082893324)) (lf 16577781943) (lf 100061598367755))) (node (node (node (lf 2483134469) (lf 105565330604086) (lf 2483134469) (lf 2483134469)) (node (lf 1433647) (lf 1035933474257322048) (lf 1433647) (lf 1433647)) (node (lf 122609976631447) (lf 7231844334202947633172) (lf 122609976631447) (lf 122609976631447)) (lf 3522861)) (node (node (lf 1302667) (lf 900805692213231644) (lf 1302667) (lf 1302667)) (node (lf 1564735) (lf 1008922871206723668) (lf 1564735) (lf 1564735)) (node (lf 53332690018337) (lf 7969741125347505913888) (lf 53332690018337) (lf 53332690018337)) (lf 3408231)) (node (node (lf 1286173) (lf 1116987273641295912) (lf 1286173) (lf 1286173)) (node (lf 98531217821732469624815622) (lf 6124994647185017716744) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13355938164705535475786) (lf 107764488454212) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 15301640203)) (node (node (lf 15235080355) (lf 954857685043019820) (lf 15235080355) (lf 15235080355)) (node (lf 1695947) (lf 828743704692031500) (lf 1695947) (lf 1695947)) (lf 210014640652350) (lf 954875276826345483))) (node (node (node (lf 73735) (lf 128655746220096) (lf 73735) (lf 73735)) (node (lf 35737416572945) (lf 8265096218100487585864) (lf 35737416572945) (lf 35737416572945)) (node (lf 66526963769431) (lf 7453367392674450538516) (lf 66526963769431) (lf 66526963769431)) (lf 3473729)) (node (node (lf 3288604689) (lf 7527091322972686172188) (lf 3288604689) (lf 3288604689)) (node (lf 1441187619047702560) (lf 1053959967663145046) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 7181492323) (lf 972865487824945184) (lf 7181492323) (lf 7181492323)) (lf 3408249)) (node (node (lf 10537312397) (lf 1053952271081603112) (lf 10537312397) (lf 10537312397)) (node (lf 1477229061188665412) (lf 7305631303900850290696) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 7449927759) (lf 8191327254005001420868) (lf 7449927759) (lf 7449927759)) (lf 954848888546885643)) (node (node (lf 30239724216359) (lf 9150593961442522431532) (lf 30239724216359) (lf 30239724216359)) (node (lf 1679505) (lf 7453178237092054122508) (lf 1679505) (lf 1679505)) (lf 3260681) (lf 1117010364392734806)))) (node (node (node (node (lf 155659) (lf 126454307012636) (lf 155659) (lf 155659)) (node (lf 1333091880732491784) (lf 7822320312737077985344) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 48933972254741) (lf 882782497342357516) (lf 48933972254741) (lf 48933972254741)) (lf 3293463)) (node (node (lf 352267) (lf 123159530176596) (lf 352267) (lf 352267)) (node (lf 105015777091735) (lf 7896161338824648720460) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909840411) (lf 101165136478230) (lf 52232909840411) (lf 52232909840411)) (lf 3457357)) (node (node (lf 1243008891726479364) (lf 8412634117704157593628) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 15235375299) (lf 9150621011627589025888) (lf 15235375299) (lf 15235375299)) (node (lf 15369543845) (lf 972878685722574886) (lf 15369543845) (lf 15369543845)) (lf 3506559)) (node (node (lf 12819095703) (lf 1117021358502264872) (lf 12819095703) (lf 12819095703)) (node (lf 50032947060803) (lf 972852292208689160) (lf 50032947060803) (lf 50032947060803)) (lf 8121147495) (lf 954857684640038923))) (node (node (node (lf 1335435) (lf 100067101294636) (lf 1335435) (lf 1335435)) (node (lf 33538393350157) (lf 954868680159297600) (lf 33538393350157) (lf 33538393350157)) (node (lf 48934106488855) (lf 8191327223218675843084) (lf 48934106488855) (lf 48934106488855)) (lf 3260711)) (node (node (lf 7527046280383705464964) (lf 125359358771296) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16711688377) (lf 8634085144969901506636) (lf 16711688377) (lf 16711688377)) (node (lf 6510338135) (lf 7969714100451206758426) (lf 6510338135) (lf 6510338135)) (lf 3375457)) (node (node (lf 118209782210711) (lf 8486511165991677591580) (lf 118209782210711) (lf 118209782210711)) (node (lf 7822338331541218279556) (lf 5903624711100845686792) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15504023753) (lf 891820483057057840) (lf 15504023753) (lf 15504023753)) (lf 13422911560)) (node (node (lf 1008911880453079196) (lf 8412616112101741101100) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1679563) (lf 7969885227341442498568) (lf 1679563) (lf 1679563)) (lf 1693419988264583256) (lf 954868679756480523))) (node (node (node (lf 9463472261) (lf 12214550582) (lf 9463472261) (lf 9463472261)) (node (lf 7449485359) (lf 8486511185782886891584) (lf 7449485359) (lf 7449485359)) (node (lf 135804653068439) (lf 8191093040436098662420) (lf 135804653068439) (lf 135804653068439)) (lf 3309873)) (node (node (lf 1433735) (lf 1008892084880736284) (lf 1433735) (lf 1433735)) (node (lf 11732417495893667069982) (lf 8412724220483030745172) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 193520556769312) (lf 882806692772347936) (lf 193520556769312) (lf 193520556769312)) (lf 3391851)) (node (node (lf 18143888187405) (lf 900825483422728232) (lf 18143888187405) (lf 18143888187405)) (node (lf 118211393167559) (lf 7453160220494521352200) (lf 118211393167559) (lf 118211393167559)) (node (lf 15772434634) (lf 972888582535184458) (lf 15772434634) (lf 15772434634)) (lf 15704342539)) (node (node (lf 55528088969251) (lf 8634031084182186917932) (lf 55528088969251) (lf 55528088969251)) (node (lf 14966972619) (lf 7453151215494289850380) (lf 14966972619) (lf 14966972619)) (lf 3187075) (lf 1008918473160097803))) (node (node (node (lf 1122439) (lf 117661166649416) (lf 1122439) (lf 1122439)) (node (lf 11215908654132681310224) (lf 9150539933640156676168) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 66526426865737) (lf 7969885233938512265236) (lf 66526426865737) (lf 66526426865737)) (lf 3178821)) (node (node (lf 10805715081) (lf 7527136358968959959068) (lf 10805715081) (lf 10805715081)) (node (lf 106115624272032) (lf 8634085150467459645526) (lf 106115624272032) (lf 106115624272032)) (node (lf 15369789603) (lf 101166076002340) (lf 15369789603) (lf 15369789603)) (lf 3506553)) (node (node (lf 2214846487) (lf 1008918473160097832) (lf 2214846487) (lf 2214846487)) (node (lf 119310502125765) (lf 7969732104954111623176) (lf 119310502125765) (lf 119310502125765)) (node (lf 958515) (lf 909835983762571334) (lf 958515) (lf 958515)) (lf 85767946993675)) (node (node (lf 88859811084653856798556166) (lf 7527136373262611120182) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1843345) (lf 7231844329804901122060) (lf 1843345) (lf 1843345)) (lf 3195149) (lf 128649974726667)))) (node (node (node (node (lf 548883) (lf 12214255656) (lf 548883) (lf 548883)) (node (lf 11611234467) (lf 8486403099391829803072) (lf 11611234467) (lf 11611234467)) (node (lf 12544308436063486509076) (lf 76973196312588) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3244315)) (node (node (lf 1400971) (lf 136353669906516) (lf 1400971) (lf 1400971)) (node (lf 135802102669463) (lf 8634031101774372962380) (lf 135802102669463) (lf 135802102669463)) (node (lf 1558295504352788506) (lf 909828289865531414) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3424597)) (node (node (lf 14295408787) (lf 8486457122796149047324) (lf 14295408787) (lf 14295408787)) (node (lf 55530236715075) (lf 999876090942701580) (lf 55530236715075) (lf 55530236715075)) (node (lf 13208400242012121219110) (lf 7305793449980110340134) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 117656804573195)) (node (node (lf 53328528793629) (lf 8486322023603420708908) (lf 53328528793629) (lf 53328528793629)) (node (lf 129206509478091) (lf 909828288926007304) (lf 129206509478091) (lf 129206509478091)) (lf 974935) (lf 1008900880973791243))) (node (node (node (lf 1597603) (lf 116559775957036) (lf 1597603) (lf 1597603)) (node (lf 90673421238057828838834188) (lf 8634031095177303195712) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 119311441748119) (lf 8191029990041315360788) (lf 119311441748119) (lf 119311441748119)) (lf 3424553)) (node (node (lf 647185) (lf 126459138850916) (lf 647185) (lf 647185)) (node (lf 1556634) (lf 9150611993433217990732) (lf 1556634) (lf 1556634)) (node (lf 105784551419033653416149022) (lf 7305793443383040573466) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3514795)) (node (node (lf 7896026205551422750854) (lf 864785690750451752) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8412670172896167501956) (lf 7231790284410349322248) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 2040037) (lf 972886377069330480) (lf 2040037) (lf 2040037)) (lf 14227767307)) (node (node (lf 1335331) (lf 7896125292435443646508) (lf 1335331) (lf 1335331)) (node (lf 1679501) (lf 972852293685411848) (lf 1679501) (lf 1679501)) (lf 16712130777) (lf 1026926274868150283))) (node (node (node (lf 10000375941) (lf 109964048269376) (lf 10000375941) (lf 10000375941)) (node (lf 4228243495) (lf 7822338331533634011208) (lf 4228243495) (lf 4228243495)) (node (lf 9076770979996205891734) (lf 7969741118750436147220) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3244349)) (node (node (lf 1695919) (lf 7379472334386467536924) (lf 1695919) (lf 1695919)) (node (lf 106115691372703) (lf 8486529211176512684116) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101321377) (lf 999900283084193824) (lf 15101321377) (lf 15101321377)) (lf 3162479)) (node (node (lf 88521223397525) (lf 105559156588584) (lf 88521223397525) (lf 88521223397525)) (node (lf 8486466154191170060422) (lf 5903651732698609958920) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315742821) (lf 7305793463174249873470) (lf 7315742821) (lf 7315742821)) (lf 16644137080)) (node (node (lf 15369281699) (lf 1008900880974168108) (lf 15369281699) (lf 15369281699)) (node (lf 1695949) (lf 828744804203675660) (lf 1695949) (lf 1695949)) (lf 3318163) (lf 1053954470104891403))) (node (node (node (lf 40134926016521) (lf 126457259802696) (lf 40134926016521) (lf 40134926016521)) (node (lf 1507492) (lf 9150548940839411433544) (lf 1507492) (lf 1507492)) (node (lf 123709622509781) (lf 7231817313704694988822) (lf 123709622509781) (lf 123709622509781)) (lf 3227975)) (node (node (lf 1543675923) (lf 8412580074508629049372) (lf 1543675923) (lf 1543675923)) (node (lf 1597507) (lf 9150621006130030886998) (lf 1597507) (lf 1597507)) (node (lf 15772442819) (lf 7453376408669798318116) (lf 15772442819) (lf 15772442819)) (lf 3375485)) (node (node (lf 4228112411) (lf 1026937269984591912) (lf 4228112411) (lf 4228112411)) (node (lf 13490512009) (lf 7231871349203642138632) (lf 13490512009) (lf 13490512009)) (node (lf 811091) (lf 972888577569128522) (lf 811091) (lf 811091)) (lf 94567328481320)) (node (node (lf 127005875298467) (lf 7896107283534492270646) (lf 127005875298467) (lf 127005875298467)) (node (lf 6107603027) (lf 7969732107153134878732) (lf 6107603027) (lf 6107603027)) (lf 3211535) (lf 1053967664244621323)))) (node (node (node (node (lf 1138821) (lf 14227767336) (lf 1138821) (lf 1138821)) (node (lf 15771984035) (lf 7896125303430559924288) (lf 15771984035) (lf 15771984035)) (node (lf 14564368581) (lf 7969849200743446724620) (lf 14564368581) (lf 14564368581)) (lf 3490077)) (node (node (lf 42334217805837) (lf 126458199326806) (lf 42334217805837) (lf 42334217805837)) (node (lf 1107989974287311014) (lf 8634040108973627719756) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1843357) (lf 7305793441184017317910) (lf 1843357) (lf 1843357)) (lf 3277145)) (node (node (lf 954848892909928580) (lf 8265105201110486532124) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 55531042086981) (lf 5903588682303826657288) (lf 55531042086981) (lf 55531042086981)) (node (lf 16577781959) (lf 8191246172719034187814) (lf 16577781959) (lf 16577781959)) (lf 327691)) (node (node (lf 53330676293649) (lf 864785692495446060) (lf 53330676293649) (lf 53330676293649)) (node (lf 1053955576127045770) (lf 7231979435594699227144) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16712130791) (lf 1053936880133685292))) (node (node (node (lf 1409359877) (lf 125355869110316) (lf 1409359877) (lf 1409359877)) (node (lf 11611226276) (lf 8486466149786613104704) (lf 11611226276) (lf 11611226276)) (node (lf 135804250415303) (lf 7969687075554907602964) (lf 135804250415303) (lf 135804250415303)) (lf 3326251)) (node (node (lf 1187975) (lf 136354877866086) (lf 1187975) (lf 1187975)) (node (lf 4362575917) (lf 8265105231896812109908) (lf 4362575917) (lf 4362575917)) (node (lf 123160269275294) (lf 747685502295261216) (lf 123160269275294) (lf 123160269275294)) (lf 3457381)) (node (node (lf 10671595675) (lf 963864884028997672) (lf 10671595675) (lf 10671595675)) (node (lf 56630151028807) (lf 8191020976244990836744) (lf 56630151028807) (lf 56630151028807)) (node (lf 136354878750920) (lf 891817192172601406) (lf 136354878750920) (lf 136354878750920)) (lf 1138778)) (node (node (lf 11208532131) (lf 8486421102795223040044) (lf 11208532131) (lf 11208532131)) (node (lf 7449731147) (lf 6051198665889813790732) (lf 7449731147) (lf 7449731147)) (lf 892989) (lf 954873077803057163))) (node (node (node (lf 13221666949) (lf 12885639232) (lf 13221666949) (lf 13221666949)) (node (lf 12819226795) (lf 8633995070778330677320) (lf 12819226795) (lf 12819226795)) (node (lf 53332287348821) (lf 891794094777827348) (lf 53332287348821) (lf 53332287348821)) (lf 3350935)) (node (node (lf 2214731789) (lf 8264916049926136627228) (lf 2214731789) (lf 2214731789)) (node (lf 1581121) (lf 9150639019429028773972) (lf 1581121) (lf 1581121)) (node (lf 1859683) (lf 7453376406470775062560) (lf 1859683) (lf 1859683)) (lf 3482023)) (node (node (lf 10537361549) (lf 954873077803057192) (lf 10537361549) (lf 10537361549)) (node (lf 48933166964805) (lf 6125039683181291503624) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693613) (lf 7453376426261984362564) (lf 7315693613) (lf 7315693613)) (lf 819740897712504843)) (node (node (lf 15369281669) (lf 1116987273641672748) (lf 15369281669) (lf 15369281669)) (node (lf 1679561) (lf 6272586616372495335436) (lf 1679561) (lf 1679561)) (lf 3383707) (lf 1053958868151468043))) (node (node (node (lf 9740205152083120300038) (lf 13690945612) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 12349374612) (lf 8486511190180933402696) (lf 12349374612) (lf 12349374612)) (node (lf 136904298930391) (lf 7969714098252183502870) (lf 136904298930391) (lf 136904298930391)) (lf 3408201)) (node (node (lf 10134659219) (lf 7822320292945868685340) (lf 10134659219) (lf 10134659219)) (node (lf 13356277955) (lf 1117015860944044122) (lf 13356277955) (lf 13356277955)) (node (lf 13134604257418382426180) (lf 882796790993518630) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3473789)) (node (node (lf 6375858207) (lf 123151745499176) (lf 6375858207) (lf 6375858207)) (node (lf 1646789) (lf 8191102041038283653128) (lf 1646789) (lf 1646789)) (lf 2023635) (lf 117656804573224)) (node (node (lf 1035927981531652230) (lf 8486457137089800208438) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6107586579) (lf 7969741114352389636108) (lf 6107586579) (lf 6107586579)) (lf 3326223) (lf 105563585773596))))) (node (node (node (node (node (lf 155653) (lf 10469720092) (lf 155653) (lf 155653)) (node (lf 26940786647049) (lf 8486511180285328752694) (lf 26940786647049) (lf 26940786647049)) (node (lf 14430134419) (lf 7969759128750899150860) (lf 14430134419) (lf 14430134419)) (lf 3211543)) (node (node (lf 1138699) (lf 136353133035596) (lf 1138699) (lf 1138699)) (node (lf 11437512784544503578646) (lf 9150611991234194735176) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1117012018962530504) (lf 7305658333195195957270) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3293515)) (node (node (lf 14161240211) (lf 7896125283639350624284) (lf 14161240211) (lf 14161240211)) (node (lf 14161600707) (lf 1117021358502264922) (lf 14161600707) (lf 14161600707)) (node (lf 15369789637) (lf 882806693175001126) (lf 15369789637) (lf 15369789637)) (lf 3408255)) (node (node (lf 10671579287) (lf 1035951066443415592) (lf 10671579287) (lf 10671579287)) (node (lf 14564270217) (lf 7969759126551875895304) (lf 14564270217) (lf 14564270217)) (lf 958549) (lf 128652189450280))) (node (node (node (lf 1335431) (lf 15435874344) (lf 1335431) (lf 1335431)) (node (lf 24741897609229) (lf 8633995066380284166208) (lf 24741897609229) (lf 24741897609229)) (node (lf 1761367) (lf 8191246158425383026700) (lf 1761367) (lf 1761367)) (lf 3277089)) (node (node (lf 112711552966797) (lf 15435874394) (lf 112711552966797) (lf 112711552966797)) (node (lf 12953526455) (lf 1117004865827717196) (lf 12953526455) (lf 12953526455)) (node (lf 1826911) (lf 720660605996105754) (lf 1826911) (lf 1826911)) (lf 3490139)) (node (node (lf 84023517546408279781031942) (lf 1035913683048022044) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 117111478853765) (lf 7969624018563054534664) (lf 117111478853765) (lf 117111478853765)) (node (lf 1108012517094375590) (lf 108863999754288) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 12886007872)) (node (node (lf 106113677893777) (lf 7822320301741961707564) (lf 106113677893777) (lf 106113677893777)) (node (lf 12249124496039062568972) (lf 8191237149027105013768) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 16577650871) (lf 1026920777309929483))) (node (node (node (lf 4630618117) (lf 109963377180726) (lf 4630618117) (lf 4630618117)) (node (lf 3288719403) (lf 1053947873035239488) (lf 3288719403) (lf 3288719403)) (node (lf 118211661586583) (lf 7305631310497920057364) (lf 118211661586583) (lf 118211661586583)) (lf 3178801)) (node (node (lf 1433739) (lf 918820090991149084) (lf 1433739) (lf 1433739)) (node (lf 4362592311) (lf 1035944469373599828) (lf 4362592311) (lf 4362592311)) (node (lf 193520556818520) (lf 882793492458635296) (lf 193520556818520) (lf 193520556818520)) (lf 3424615)) (node (node (lf 18143888236565) (lf 900819985864507432) (lf 18143888236565) (lf 18143888236565)) (node (lf 98531217821735768226848774) (lf 6272568599774962565128) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13355938164705535475754) (lf 972886383511928902) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 15436144742)) (node (node (lf 15235113123) (lf 8265096202707324796972) (lf 15235113123) (lf 15235113123)) (node (lf 1695943) (lf 7010429357724455305228) (lf 1695943) (lf 1695943)) (lf 210014640521278) (lf 963882476215304203))) (node (node (node (lf 188423) (lf 136352327729216) (lf 188423) (lf 188423)) (node (lf 91880723694654925561987088) (lf 8412670170690432434248) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526426882121) (lf 7969876226739257507860) (lf 66526426882121) (lf 66526426882121)) (lf 3506497)) (node (node (lf 9731940489) (lf 7822239228152575868956) (lf 9731940489) (lf 9731940489)) (node (lf 1441187619047604256) (lf 1117010363385856086) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504023779) (lf 828753601907441700) (lf 15504023779) (lf 15504023779)) (lf 3424633)) (node (node (lf 720662262378037388) (lf 1117002666804314152) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1477229061188665352) (lf 7969714090555602108424) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 7449927727) (lf 972885279034245188) (lf 7449927727) (lf 7449927727)) (lf 963856091224653852)) (node (node (lf 56628540153895) (lf 8486529189186280128556) (lf 56628540153895) (lf 56628540153895)) (node (lf 1843401) (lf 7969687071156861091852) (lf 1843401) (lf 1843401)) (lf 3293449) (lf 123154362794074)))) (node (node (node (node (lf 286731) (lf 128653330300956) (lf 286731) (lf 286731)) (node (lf 1400875) (lf 900825484630753344) (lf 1400875) (lf 1400875)) (node (lf 12544308436063486623812) (lf 891789696731316236) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3326231)) (node (node (lf 614411) (lf 125358553464916) (lf 614411) (lf 614411)) (node (lf 135802505339063) (lf 8265096220299510841420) (lf 135802505339063) (lf 135802505339063)) (node (lf 1558297154224275530) (lf 882787994900496406) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3490125)) (node (node (lf 10182981046450943836164) (lf 8486421093999130017820) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 8338874188302428700867) (lf 9150639026026098540640) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 125909249589412) (lf 999900283486847014) (lf 125909249589412) (lf 125909249589412)) (lf 3539327)) (node (node (lf 14966579351) (lf 7527091331768779194412) (lf 14966579351) (lf 14966579351)) (node (lf 58829040083011) (lf 855785093397463048) (lf 58829040083011) (lf 58829040083011)) (lf 8121147479) (lf 94564040146951))) (node (node (node (lf 1597579) (lf 105564659515436) (lf 1597579) (lf 1597579)) (node (lf 59926672416781) (lf 8265096213702441074752) (lf 59926672416781) (lf 59926672416781)) (node (lf 52232641372183) (lf 999876090472939532) (lf 52232641372183) (lf 52232641372183)) (lf 3309863)) (node (node (lf 7527046286980976582794) (lf 126458870415456) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 136352328261814) (lf 9150593979034708475980) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510338127) (lf 828753601236353050) (lf 6510338127) (lf 6510338127)) (lf 3408225)) (node (node (lf 819742003734659206) (lf 8634085118581622439964) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8412634141899923931268) (lf 6051198663690790535176) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2040039) (lf 972885277557686320) (lf 2040039) (lf 2040039)) (lf 13691314252)) (node (node (lf 8265006124671624773776) (lf 8633977040986658373676) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 13758980237) (lf 8191246156226359771144) (lf 13758980237) (lf 13758980237)) (lf 206716307161204) (lf 105562176700480))) (node (node (node (lf 10000343173) (lf 125356540198966) (lf 10000343173) (lf 10000343173)) (node (lf 3154468903) (lf 8634085138372831739968) (lf 3154468903) (lf 3154468903)) (node (lf 9076798002144061571270) (lf 828753600833699860) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3359031)) (node (node (lf 1695879) (lf 1026906483658653724) (lf 1695879) (lf 1695879)) (node (lf 12953575607) (lf 8486511196778003169364) (lf 12953575607) (lf 12953575607)) (node (lf 1843423) (lf 891813892027105312) (lf 1843423) (lf 1843423)) (lf 3441003)) (node (node (lf 10478020867438799962132) (lf 918839882200645672) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 127008023060679) (lf 7969669054559328321544) (lf 127008023060679) (lf 127008023060679)) (node (lf 15772434602) (lf 999917876880851032) (lf 15772434602) (lf 15772434602)) (lf 16643981319)) (node (node (lf 24741763391493) (lf 963864884297777196) (lf 24741763391493) (lf 24741763391493)) (node (lf 14966972615) (lf 7969660049559096819724) (lf 14966972615) (lf 14966972615)) (lf 3195139) (lf 1026932871938015243))) (node (node (node (lf 1237127) (lf 13422510152) (lf 1237127) (lf 1237127)) (node (lf 3691405347) (lf 963880277460566088) (lf 3691405347) (lf 3691405347)) (node (lf 66526963769417) (lf 8191246162823429537812) (lf 66526963769417) (lf 66526963769417)) (lf 3342661)) (node (node (lf 1187977) (lf 7822284264148849655836) (lf 1187977) (lf 1187977)) (node (lf 12953567416) (lf 9150593984532266614870) (lf 12953567416) (lf 12953567416)) (node (lf 15772475619) (lf 972867685371478052) (lf 15772475619) (lf 15772475619)) (lf 3539321)) (node (node (lf 4228128799) (lf 1026932871938015272) (lf 4228128799) (lf 4228128799)) (node (lf 13490512069) (lf 6272640657369000624136) (lf 13490512069) (lf 13490512069)) (node (lf 974947) (lf 8191327255104513048646) (lf 974947) (lf 974947)) (lf 1008892084880637963)) (node (node (lf 88859811120685952419553286) (lf 7822284278442500816950) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1008919579920498832) (lf 7305631306099873546252) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 3244301) (lf 136348502523994)))) (node (node (node (node (lf 548899) (lf 12885426216) (lf 548899) (lf 548899)) (node (lf 15772000427) (lf 8633977051981774651456) (lf 15772000427) (lf 15772000427)) (node (lf 14564368595) (lf 882806691430170636) (lf 14564368595) (lf 14564368595)) (lf 3277083)) (node (node (lf 1663115) (lf 14362034262) (lf 1663115) (lf 1663115)) (node (lf 105015642742935) (lf 9150539935839179931724) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765570287405265141786) (lf 972878684648833046) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3473749)) (node (node (lf 10537312389) (lf 8634031075386093895708) (lf 10537312389) (lf 10537312389)) (node (lf 46734412161093) (lf 5460866824533992112136) (lf 46734412161093) (lf 46734412161093)) (node (lf 13208400238163494748198) (lf 7969876236634862157862) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 10469212167)) (node (node (lf 53330676293663) (lf 7379562415175108132908) (lf 53330676293663) (lf 53330676293663)) (node (lf 927853687049044106) (lf 972878683709308936) (lf 927853687049044106) (lf 927853687049044106)) (lf 974903) (lf 1026915279751708683))) (node (node (node (lf 7158066364012550996100) (lf 117659287601196) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238059478307602444) (lf 9150539929242110165056) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 122610110881991) (lf 6125012668180596998164) (lf 122610110881991) (lf 122610110881991)) (lf 3457321)) (node (node (lf 647199) (lf 128658162139236) (lf 647199) (lf 647199)) (node (lf 12752076954) (lf 8634112166567665778764) (lf 12752076954) (lf 12752076954)) (node (lf 123160269340878) (lf 7969876230037792391194) (lf 123160269340878) (lf 123160269340878)) (lf 3375461)) (node (node (lf 1269787) (lf 900814488306286632) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 7305577260705321746440) (lf 1630279) (lf 1630279)) (node (lf 1876169) (lf 999907975236206640) (lf 1876169) (lf 1876169)) (lf 14362402902)) (node (node (lf 2617548835) (lf 918828888023990316) (lf 2617548835) (lf 2617548835)) (node (lf 1695823) (lf 5534689831825006821388) (lf 1695823) (lf 1695823)) (lf 16712130745) (lf 1053947873035026443))) (node (node (node (lf 11074117765) (lf 112163071557696) (lf 11074117765) (lf 11074117765)) (node (lf 7449468967) (lf 8265060189303468556360) (lf 7449468967) (lf 7449468967)) (node (lf 9076798002144061472918) (lf 8191102047635353419796) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3162431)) (node (node (lf 7600842271574581133446) (lf 7527046286976412385308) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819292335) (lf 9150611997831264501844) (lf 12819292335) (lf 12819292335)) (node (lf 1843417) (lf 7969849211738563002400) (lf 1843417) (lf 1843417)) (lf 3285391)) (node (node (lf 10805813403) (lf 1008911876090232872) (lf 10805813403) (lf 10805813403)) (node (lf 8486466157489772093574) (lf 828747002958528520) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7315742797) (lf 7969876249829001691198) (lf 7315742797) (lf 7315742797)) (lf 85770966990876)) (node (node (lf 11611185285) (lf 1026915279752085548) (lf 11611185285) (lf 11611185285)) (node (lf 15101190345) (lf 7231799293808627335180) (lf 15101190345) (lf 15101190345)) (lf 3350935) (lf 1053954472319729740))) (node (node (node (lf 9740061023700435124228) (lf 128656283091016) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1507476) (lf 1008916274136957000) (lf 1507476) (lf 1507476)) (node (lf 119311441764553) (lf 7305604289999667413014) (lf 119311441764553) (lf 119311441764553)) (lf 3260743)) (node (node (lf 1812111379) (lf 8486367050803601473564) (lf 1812111379) (lf 1812111379)) (node (lf 4765294659) (lf 1026943867054456922) (lf 4765294659) (lf 4765294659)) (node (lf 15772442787) (lf 8191327236412815376420) (lf 15772442787) (lf 15772442787)) (lf 3391869)) (node (node (lf 6375596059) (lf 1026938369496236072) (lf 6375596059) (lf 6375596059)) (node (lf 14564270279) (lf 7305658325498614562824) (lf 14564270279) (lf 14564270279)) (node (lf 679987) (lf 999917871914795096) (lf 679987) (lf 679987)) (lf 100059182333963)) (node (node (lf 819750800901554310) (lf 8265060179407863906358) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5704933443) (lf 747674507178983436) (lf 5704933443) (lf 5704933443)) (lf 3244303) (lf 10469310492)))) (node (node (node (node (lf 1204357) (lf 14362001448) (lf 1204357) (lf 1204357)) (node (lf 8633859947400709554314) (lf 918839883140268096) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14564368533) (lf 7305793435686459179020) (lf 14564368533) (lf 14564368533)) (lf 3522845)) (node (node (lf 80999653353768227677749252) (lf 128657222615126) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1107989974287310998) (lf 1008918473160212556) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1745101) (lf 7453367393773962166294) (lf 1745101) (lf 1745101)) (lf 3359067)) (node (node (lf 10256632915856606773254) (lf 8486466129995403804700) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 55531042021381) (lf 6124949611188743929864) (lf 55531042021381) (lf 55531042021381)) (node (lf 16577781927) (lf 8191327237512327004198) (lf 16577781927) (lf 16577781927)) (lf 11543830572)) (node (node (lf 10625612834976808796176) (lf 8412580083304722071596) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1679437) (lf 7305766411889671651336) (lf 1679437) (lf 1679437)) (lf 16712130775) (lf 864791188308672523))) (node (node (node (lf 2483101701) (lf 126455380754476) (lf 2483101701) (lf 2483101701)) (node (lf 11611226252) (lf 9150548936441364922432) (lf 11611226252) (lf 11611226252)) (node (lf 119311441649815) (lf 8191048004439824875540) (lf 119311441649815) (lf 119311441649815)) (lf 3391789)) (node (node (lf 1302673) (lf 136355146301546) (lf 1302673) (lf 1302673)) (node (lf 4362575901) (lf 8412679184486756958292) (lf 4362575901) (lf 4362575901)) (node (lf 1008928926440472734) (lf 828753601639006240) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3506533)) (node (node (lf 10537361555) (lf 94564040146984) (lf 10537361555) (lf 10537361555)) (node (lf 56630687899719) (lf 666607519023661064) (lf 56630687899719) (lf 56630687899719)) (node (lf 1925227) (lf 972881985465417790) (lf 1925227) (lf 1925227)) (lf 15033491552)) (node (node (lf 11476967587) (lf 8633995055385167888428) (lf 11476967587) (lf 11476967587)) (node (lf 6375989319) (lf 6124985642184786214924) (lf 6375989319) (lf 6375989319)) (lf 208914994790460) (lf 963880280480464968))) (node (node (node (lf 13221798021) (lf 123158187999296) (lf 13221798021) (lf 13221798021)) (node (lf 12819226791) (lf 9150503904843137646664) (lf 12819226791) (lf 12819226791)) (node (lf 48934106603593) (lf 972858889278455828) (lf 48934106603593) (lf 48934106603593)) (lf 3375425)) (node (node (lf 3288473613) (lf 8412490002516081475612) (lf 3288473613) (lf 3288473613)) (node (lf 35738356260897) (lf 1008923970718351446) (lf 35738356260897) (lf 35738356260897)) (node (lf 6913040483) (lf 7969885240535582031904) (lf 6913040483) (lf 6913040483)) (lf 3359091)) (node (node (lf 88521223348365) (lf 109957203165224) (lf 88521223348365) (lf 88521223348365)) (node (lf 40136939708425) (lf 720650710391455752) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315497005) (lf 7969885260326791331908) (lf 7315497005) (lf 7315497005)) (lf 864776894657298443)) (node (node (lf 1026915284114751620) (lf 8412724198492798189612) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13758963857) (lf 828747003226963980) (lf 13758963857) (lf 13758963857)) (lf 3178761) (lf 1117009264881107028))) (node (node (node (lf 79174032212100) (lf 123158993305676) (lf 79174032212100) (lf 79174032212100)) (node (lf 1499191) (lf 8634085142770878251080) (lf 1499191) (lf 1499191)) (node (lf 136903762043081) (lf 8191075027137100775446) (lf 136903762043081) (lf 136903762043081)) (lf 3457353)) (node (node (lf 10403094675) (lf 8412616103305648078876) (lf 10403094675) (lf 10403094675)) (node (lf 13624713411) (lf 1035953265466703962) (lf 13624713411) (lf 13624713411)) (node (lf 13134604257418382426148) (lf 891803990382477350) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3506557)) (node (node (lf 10805829787) (lf 125351037190184) (lf 10805829787) (lf 10805829787)) (node (lf 14564270277) (lf 747672312316477448) (lf 14564270277) (lf 14564270277)) (lf 1859795) (lf 6040125451)) (node (node (lf 8486322024707295297670) (lf 1008906378532306998) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430150867) (lf 8191102043237306908684) (lf 14430150867) (lf 14430150867)) (lf 3178773) (lf 109961632350236))))) (node (node (node (node (node (lf 286725) (lf 123155772080156) (lf 286725) (lf 286725)) (node (lf 1333091880732508196) (lf 9150620988537844842550) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 963886882651390098) (lf 8191120057635816423436) (lf 963886882651390098) (lf 963886882651390098)) (lf 3227927)) (node (node (lf 106507) (lf 117661971955796) (lf 106507) (lf 106507)) (node (lf 11437512784544503480342) (lf 9150620998433449492552) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1117015867454570696) (lf 8191102048734865047574) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3375437)) (node (node (lf 945840594210685075) (lf 918820091930968092) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 15235342531) (lf 8486529217773582450784) (lf 15235342531) (lf 15235342531)) (node (lf 15369789605) (lf 891813892429758502) (lf 15369789605) (lf 15369789605)) (lf 3441023)) (node (node (lf 12819095707) (lf 1117015860944044072) (lf 12819095707) (lf 12819095707)) (node (lf 1663051) (lf 101164196954120) (lf 1663051) (lf 1663051)) (lf 2023543) (lf 136348502523944))) (node (node (node (lf 1597575) (lf 15704342568) (lf 1597575) (lf 1597575)) (node (lf 33538124898317) (lf 9150503900445091135552) (lf 33538124898317) (lf 33538124898317)) (node (lf 52232775721031) (lf 8191264172823892541452) (lf 52232775721031) (lf 52232775721031)) (lf 3162407)) (node (node (lf 6346382602072256233604) (lf 15704342618) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16711622839) (lf 8412724216084984234060) (lf 16711622839) (lf 16711622839)) (node (lf 53332690034775) (lf 7231844337501482516506) (lf 53332690034775) (lf 53332690034775)) (lf 3318163)) (node (node (lf 118208171532435) (lf 1053928081825939484) (lf 118208171532435) (lf 118208171532435)) (node (lf 125908377182341) (lf 5534689829625983565832) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892581) (lf 118759604551728) (lf 1892581) (lf 1892581)) (lf 12885426187)) (node (node (lf 864779649745649808) (lf 900814489514475564) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1495254455082844172) (lf 882780301137838088) (lf 1495254455082844172) (lf 1495254455082844172)) (lf 1117028512710705334) (lf 918839882200645639))) (node (node (node (lf 4630683653) (lf 112162400469046) (lf 4630683653) (lf 4630683653)) (node (lf 3288719399) (lf 1116998268757950528) (lf 3288719399) (lf 3288719399)) (node (lf 135804653068487) (lf 7969714097152671875092) (lf 135804653068487) (lf 135804653068487)) (lf 3211569)) (node (node (lf 1695883) (lf 954848888546983964) (lf 1695883) (lf 1695883)) (node (lf 4362592287) (lf 1053958868151517268) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401457315872) (lf 891800691847594016) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3457383)) (node (node (lf 18143888236557) (lf 100061598367784) (lf 18143888236557) (lf 18143888236557)) (node (lf 98531217821735768159698950) (lf 828744803935240200) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13355929156955920744490) (lf 999907981276201030) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 15435874315)) (node (node (lf 1017906985415508131) (lf 8412670155297269645356) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 1827023) (lf 7231790286609372577804) (lf 1827023) (lf 1827023)) (lf 210014103650366) (lf 112156226453515))) (node (node (node (lf 319495) (lf 112163608428616) (lf 319495) (lf 319495)) (node (lf 11215841098488869093392) (lf 8486457146985404858440) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53332287332425) (lf 8191237155624174780436) (lf 53332287332425) (lf 53332287332425)) (lf 3522881)) (node (node (lf 10805715085) (lf 819740900128636956) (lf 10805715085) (lf 10805715085)) (node (lf 1441187618913386528) (lf 8412724221582542372950) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15772459235) (lf 7969741127546529169444) (lf 15772459235) (lf 15772459235)) (lf 3449251)) (node (node (lf 1302559) (lf 954875276826345512) (lf 1302559) (lf 1302559)) (node (lf 1477229061188648968) (lf 828752500516749320) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 13503516619794991923246) (lf 7969903275824812474438) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 963856087935844363)) (node (node (lf 30239724199971) (lf 8634103141776224976940) (lf 30239724199971) (lf 30239724199971)) (node (lf 15101141137) (lf 6125039685380314759180) (lf 15101141137) (lf 15101141137)) (lf 3326217) (lf 123151745499147)))) (node (node (node (node (lf 548875) (lf 136349911810076) (lf 548875) (lf 548875)) (node (lf 90068884478223274941366282) (lf 8265042170506912530496) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12544308436063486623764) (lf 909804095509233676) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3162395)) (node (node (lf 1155211) (lf 126458065109076) (lf 1155211) (lf 1155211)) (node (lf 101717107859607) (lf 8412670172889455689804) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558297154224275482) (lf 891795194289455126) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3375445)) (node (node (lf 1243039678052057092) (lf 8633995046589074866204) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1613893) (lf 8634112179761805312100) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 101166210727974) (lf 1892455) (lf 1892455)) (lf 1105931)) (node (node (lf 14966841503) (lf 7822239236948668891180) (lf 14966841503) (lf 14966841503)) (node (lf 58829979623499) (lf 882806691161735176) (lf 58829979623499) (lf 58829979623499)) (lf 8121147447) (lf 94567060422700))) (node (node (node (lf 1335443) (lf 109962706092076) (lf 1335443) (lf 1335443)) (node (lf 90671650296583557193433100) (lf 8412670166292385923136) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 122610110882003) (lf 7231799298206673846292) (lf 122610110882003) (lf 122610110882003)) (lf 3326247)) (node (node (lf 7527046286980775231620) (lf 128657893703776) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819194011) (lf 8486529206778466173004) (lf 12819194011) (lf 12819194011)) (node (lf 6510338079) (lf 909828290133966874) (lf 6510338079) (lf 6510338079)) (lf 3440993)) (node (node (lf 963857191810515078) (lf 8634112140179386712092) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8412670170696942895236) (lf 6124985639985762959368) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892553) (lf 999906875724562480) (lf 1892553) (lf 1892553)) (lf 13690830859)) (node (node (lf 1008911880453079184) (lf 9150485875051465343020) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1679557) (lf 7969903241739952013320) (lf 1679557) (lf 1679557)) (lf 1693419988264583256) (lf 105559156588555))) (node (node (node (lf 11074084997) (lf 128655075131446) (lf 11074084997) (lf 11074084997)) (node (lf 4228243499) (lf 9150593972437638709312) (lf 4228243499) (lf 4228243499)) (node (lf 8191327264458147414166) (lf 7231871355800711905300) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3424567)) (node (node (lf 1433759) (lf 1053928081825529884) (lf 1433759) (lf 1433759)) (node (lf 12953575599) (lf 8634085149367948017748) (lf 12953575599) (lf 12953575599)) (node (lf 15101321433) (lf 909828290536620064) (lf 15101321433) (lf 15101321433)) (lf 3457387)) (node (node (lf 10478020867438799962124) (lf 954868679756480552) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 7896134315035445444742) (lf 8191029983444245594120) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15772237994) (lf 118759604731992) (lf 15772237994) (lf 15772237994)) (lf 16644104312)) (node (node (lf 55528357437477) (lf 8265105209906579554348) (lf 55528357437477) (lf 55528357437477)) (node (lf 13893214409) (lf 8191020978444014092300) (lf 13893214409) (lf 13893214409)) (lf 3227907) (lf 1026932874555457612))) (node (node (node (lf 1368199) (lf 123158724870216) (lf 1368199) (lf 1368199)) (node (lf 3691405331) (lf 8265105225299742343240) (lf 3691405331) (lf 3691405331)) (node (lf 12691792317210438565960) (lf 8191264177221939052564) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3162439)) (node (node (lf 1319057) (lf 864776896402423836) (lf 1319057) (lf 1319057)) (node (lf 12953567392) (lf 8486529212276024311894) (lf 12953567392) (lf 12953567392)) (node (lf 15504007363) (lf 7305793448880598712356) (lf 15504007363) (lf 15504007363)) (lf 3187075)) (node (node (lf 6375612447) (lf 1053954470104891432) (lf 6375612447) (lf 6375612447)) (node (lf 14564270279) (lf 747672308155727880) (lf 14564270279) (lf 14564270279)) (node (lf 974931) (lf 972886378545872966) (lf 974931) (lf 974931)) (lf 1026906483658555403)) (node (node (lf 88859811120685952352403462) (lf 864791190053584950) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1728595) (lf 7453205258689818394636) (lf 1728595) (lf 1728595)) (lf 3260685) (lf 1026943867054456843)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13422362664) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745452195) (lf 9150485886046581620800) (lf 11745452195) (lf 11745452195)) (node (lf 119311307530437) (lf 891813890684928012) (lf 119311307530437) (lf 119311307530437)) (lf 3375389)) (node (node (lf 1155085) (lf 123159664394326) (lf 1155085) (lf 1155085)) (node (lf 135801968320663) (lf 8265105227498765598796) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843413) (lf 101165136986134) (lf 1843413) (lf 1843413)) (lf 3490133)) (node (node (lf 14295474325) (lf 9150539909450900865052) (lf 14295474325) (lf 14295474325)) (node (lf 55530505183301) (lf 5534653800828964536328) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007367) (lf 8191237165519779430438) (lf 15504007367) (lf 15504007367)) (lf 10470088732)) (node (node (lf 35736342732817) (lf 7527136367765052981292) (lf 35736342732817) (lf 35736342732817)) (node (lf 1053955576194228362) (lf 999900281473581064) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 7986798647) (lf 1026915282369413164))) (node (node (node (lf 1089541) (lf 11543461932) (lf 1089541) (lf 1089541)) (node (lf 95119232770189) (lf 963875879414054976) (lf 95119232770189) (lf 95119232770189)) (node (lf 135804653084887) (lf 7231817312605183361044) (lf 135804653084887) (lf 135804653084887)) (lf 3522857)) (node (node (lf 81605370723245044590002182) (lf 136354743648356) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1392794) (lf 9150621000632472748108) (lf 1392794) (lf 1392794)) (node (lf 1008928926440472734) (lf 6125057710773940551712) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3391845)) (node (node (lf 10404098780955983101962) (lf 918828887084204072) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 47833655337027) (lf 7453151213295266594824) (lf 47833655337027) (lf 47833655337027)) (node (lf 16711983305) (lf 999917870841004080) (lf 16711983305) (lf 16711983305)) (lf 1106010)) (node (node (lf 2885984291) (lf 8265060173910305767468) (lf 2885984291) (lf 2885984291)) (node (lf 5302214727) (lf 5682263784414951669772) (lf 5302214727) (lf 5302214727)) (lf 16711884985) (lf 954873077803057159))) (node (node (node (lf 13221601413) (lf 116561118134336) (lf 13221601413) (lf 13221601413)) (node (lf 7449600047) (lf 8412634141893413404744) (lf 7449600047) (lf 7449600047)) (node (lf 9076798001593970114710) (lf 7231889370199221420052) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244351)) (node (node (lf 1187857) (lf 7822194192156302082076) (lf 1187857) (lf 1187857)) (node (lf 12819292319) (lf 8634112170965712289876) (lf 12819292319) (lf 12819292319)) (node (lf 1843361) (lf 7969876233336327274528) (lf 1843361) (lf 1843361)) (lf 3309935)) (node (node (lf 86322065875085) (lf 1035933474257109032) (lf 86322065875085) (lf 86322065875085)) (node (lf 8486466157489704943750) (lf 7305604282303086018568) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742765) (lf 7969885257028256448574) (lf 7315742765) (lf 7315742765)) (lf 85764591550475)) (node (node (lf 15369347237) (lf 1035922479141044268) (lf 15369347237) (lf 15369347237)) (node (lf 1695945) (lf 7969669056758351577100) (lf 1695945) (lf 1695945)) (lf 3514795) (lf 116554273030155))) (node (node (node (lf 9740205138888510980100) (lf 136352864600136) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12349374612) (lf 1035937872303833160) (lf 12349374612) (lf 12349374612)) (node (lf 136903762043093) (lf 828750302432985110) (lf 136903762043093) (lf 136903762043093)) (lf 3293511)) (node (node (lf 1812127763) (lf 8633941003393546321948) (lf 1812127763) (lf 1812127763)) (node (lf 5033730115) (lf 1035951066443415642) (lf 5033730115) (lf 5033730115)) (node (lf 8634112179769926238370) (lf 828755801064947750) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3416479)) (node (node (lf 4228112407) (lf 1035945568885194792) (lf 4228112407) (lf 4228112407)) (node (lf 13490512009) (lf 7453232278088559411208) (lf 13490512009) (lf 13490512009)) (lf 13651122103079349665842) (lf 109960223064104)) (node (node (lf 1035923583015338118) (lf 8633995060882726027318) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5704933395) (lf 828753600296828940) (lf 5704933395) (lf 5704933395)) (lf 3260687) (lf 94568469331996)))) (node (node (node (node (lf 1335429) (lf 737320) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 8265060184905422045248) (lf 1417261) (lf 1417261)) (node (lf 119311307415701) (lf 7969876222341210996748) (lf 119311307415701) (lf 119311307415701)) (lf 3178785)) (node (node (lf 81000833945388945089052676) (lf 136353804124246) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1107986675685179542) (lf 1026932871938129996) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1745053) (lf 7969876227838769135638) (lf 1745053) (lf 1745053)) (lf 3391835)) (node (node (lf 10256777031044682629126) (lf 8634040082585348653084) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 97926090784102505085681668) (lf 630578717843881992) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15503777959) (lf 972870983906361386) (lf 15503777959) (lf 15503777959)) (lf 11543085067)) (node (node (lf 10625756950164884652048) (lf 8486367059599694495788) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 42336231399437) (lf 7969849198544423469064) (lf 42336231399437) (lf 42336231399437)) (lf 16712130743) (lf 900819990092513334))) (node (node (node (lf 4630585349) (lf 128654404042796) (lf 4630585349) (lf 4630585349)) (node (lf 95119165653132) (lf 1008911876090445888) (lf 95119165653132) (lf 95119165653132)) (node (lf 135804250415255) (lf 6125039689778361270292) (lf 135804250415255) (lf 135804250415255)) (lf 3440941)) (node (node (lf 1433745) (lf 774704900767809564) (lf 1433745) (lf 1433745)) (node (lf 4094009373) (lf 8634040113371674230868) (lf 4094009373) (lf 4094009373)) (node (lf 122609909481630) (lf 7231871362397781671968) (lf 122609909481630) (lf 122609909481630)) (lf 3539301)) (node (node (lf 10671579283) (lf 1026915279751708712) (lf 10671579283) (lf 10671579283)) (node (lf 98530627489893313900199942) (lf 5682272789415183171592) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61030211084363) (lf 891820490707484740) (lf 61030211084363) (lf 61030211084363)) (lf 15033171979)) (node (node (lf 15235063971) (lf 9150503889449974857772) (lf 15235063971) (lf 15235063971)) (node (lf 7449731143) (lf 6272559594774731063308) (lf 7449731143) (lf 7449731143)) (lf 7449862207) (lf 109960223211592))) (node (node (node (lf 7231862348606289805445) (lf 125357211287616) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 35737416605737) (lf 7896161336625625464904) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526426882133) (lf 7969849205141493235732) (lf 66526426882133) (lf 66526426882133)) (lf 3408193)) (node (node (lf 2214731785) (lf 8486276978811053899804) (lf 2214731785) (lf 2214731785)) (node (lf 35738356162593) (lf 1026938369496268886) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181475939) (lf 8191264183819008819232) (lf 7181475939) (lf 7181475939)) (lf 3252619)) (node (node (lf 10805813397) (lf 1008916274136809512) (lf 10805813397) (lf 10805813397)) (node (lf 48933166964745) (lf 828750301493461000) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449960551) (lf 8191246189211708604484) (lf 7449960551) (lf 7449960551)) (lf 918820090991050763)) (node (node (lf 1368103) (lf 8486511174787770613804) (lf 1368103) (lf 1368103)) (node (lf 1843405) (lf 7231817308207136849932) (lf 1843405) (lf 1843405)) (lf 3211529) (lf 1026938369496236043))) (node (node (node (lf 900799099506311300) (lf 125358016593996) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 34638307581975) (lf 9150593976835685220424) (lf 34638307581975) (lf 34638307581975)) (node (lf 136904298930377) (lf 8191093041535610290198) (lf 136904298930377) (lf 136904298930377)) (lf 3490121)) (node (node (lf 14161191059) (lf 8633977032190565351452) (lf 14161191059) (lf 14161191059)) (node (lf 14161584323) (lf 1053967664244621402) (lf 14161584323) (lf 14161584323)) (node (lf 13134604253569890156580) (lf 972868784883105830) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3539325)) (node (node (lf 10805829783) (lf 126450683035688) (lf 10805829783) (lf 10805829783)) (node (lf 1777865) (lf 765686706665242632) (lf 1777865) (lf 1777865)) (lf 16510632146) (lf 123154362794024)) (node (node (lf 26940786663461) (lf 1026920777310224438) (lf 26940786663461) (lf 26940786663461)) (node (lf 14295916739) (lf 828755799320117260) (lf 14295916739) (lf 14295916739)) (lf 3195157) (lf 112160655638556))))) (node (node (node (node (node (lf 548869) (lf 125354795368476) (lf 548869) (lf 548869)) (node (lf 1333088032240467976) (lf 7527172407557188288576) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1744981) (lf 765688909849247756) (lf 1744981) (lf 1744981)) (lf 3277079)) (node (node (lf 221195) (lf 14227816532) (lf 221195) (lf 221195)) (node (lf 105015777091751) (lf 9150639012831959007304) (lf 105015777091751) (lf 105015777091751)) (node (lf 1117015867454554312) (lf 828755799991205910) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3391821)) (node (node (lf 1220629) (lf 8265060165114212745244) (lf 1220629) (lf 1220629)) (node (lf 14161633475) (lf 8634103170363527299168) (lf 14161633475) (lf 14161633475)) (node (lf 125909316706469) (lf 909828290939273254) (lf 125909316706469) (lf 125909316706469)) (lf 3473791)) (node (node (lf 14966579355) (lf 1117019159478976552) (lf 14966579355) (lf 14966579355)) (node (lf 58829174317131) (lf 891787497708060680) (lf 58829174317131) (lf 58829174317131)) (lf 991351) (lf 918828891312324652))) (node (node (node (lf 1204363) (lf 16643981352) (lf 1204363) (lf 1204363)) (node (lf 26941055082509) (lf 7896161332227578953792) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232775720983) (lf 909804097925365772) (lf 52232775720983) (lf 52232775720983)) (lf 3227943)) (node (node (lf 7526974222789667537028) (lf 16643981402) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 136902151184567) (lf 8486511192379956658252) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510338139) (lf 7305631313796454940698) (lf 6510338139) (lf 6510338139)) (lf 3342687)) (node (node (lf 118209782145171) (lf 1116978477548650524) (lf 118209782145171) (lf 118209782145171)) (node (lf 8412670172896167502018) (lf 5682263782215928414216) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16711999717) (lf 972881979022753840) (lf 16711999717) (lf 16711999717)) (lf 13422878792)) (node (node (lf 1008894837821505680) (lf 8265042159511796252716) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13758980293) (lf 7453376393276635529224) (lf 13758980293) (lf 13758980293)) (lf 2039929) (lf 918839882200645643))) (node (node (node (lf 4630814725) (lf 116560447045686) (lf 4630814725) (lf 4630814725)) (node (lf 4228259887) (lf 8412724209487914467392) (lf 4228259887) (lf 4228259887)) (node (lf 122609976533143) (lf 8191075026037589147668) (lf 122609976533143) (lf 122609976533143)) (lf 3244337)) (node (node (lf 1302663) (lf 85767947091996) (lf 1302663) (lf 1302663)) (node (lf 4228309023) (lf 1117009263874228308) (lf 4228309023) (lf 4228309023)) (node (lf 193520556818464) (lf 972865486348222496) (lf 193520556818464) (lf 193520556818464)) (lf 3359083)) (node (node (lf 15944730714125) (lf 1026920777309929512) (lf 15944730714125) (lf 15944730714125)) (node (lf 118210990497987) (lf 7305586267904576503816) (lf 118210990497987) (lf 118210990497987)) (node (lf 13355938164155175485482) (lf 108864000081990) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 15704580202)) (node (node (lf 1351717) (lf 8486457131592242069548) (lf 1351717) (lf 1351717)) (node (lf 13893198023) (lf 7305577262904345001996) (lf 13893198023) (lf 13893198023)) (lf 3162371) (lf 1008918473160097799))) (node (node (node (lf 581639) (lf 116561655005256) (lf 581639) (lf 581639)) (node (lf 11215908654132681342992) (lf 8634031099575349706824) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526963769429) (lf 882786898207604756) (lf 66526963769429) (lf 66526963769429)) (lf 3547567)) (node (node (lf 1187981) (lf 7379562406379015110684) (lf 1187981) (lf 1187981)) (node (lf 106115691389089) (lf 8486511197877514797142) (lf 106115691389089) (lf 106115691389089)) (node (lf 15369789635) (lf 7969759141945038684196) (lf 15369789635) (lf 15369789635)) (lf 3473785)) (node (node (lf 2214846491) (lf 112156226453544) (lf 2214846491) (lf 2214846491)) (node (lf 13490512069) (lf 7305649318299359805448) (lf 13490512069) (lf 13490512069)) (node (lf 958547) (lf 8191264204709729747014) (lf 958547) (lf 958547)) (lf 85770967400476)) (node (node (lf 88858040197222780681601030) (lf 9150638997438796218412) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1646737) (lf 720652909414711308) (lf 1646737) (lf 1646737)) (lf 3178765) (lf 125351037190155)))) (node (node (node (node (lf 286739) (lf 11543085096) (lf 286739) (lf 286739)) (node (lf 11745468587) (lf 8412616123096857378880) (lf 11745468587) (lf 11745468587)) (node (lf 12544308434414017740820) (lf 972854491231944716) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3195163)) (node (node (lf 1269899) (lf 128657088397396) (lf 1269899) (lf 1269899)) (node (lf 135802102669479) (lf 8486457149184428113996) (lf 135802102669479) (lf 135802102669479)) (node (lf 1558297154224209946) (lf 999881586956959766) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3391829)) (node (node (lf 10537312403) (lf 9150503880653881835548) (lf 10537312403) (lf 10537312403)) (node (lf 46734143692867) (lf 747674511809495052) (lf 46734143692867) (lf 46734143692867)) (node (lf 61029808136231) (lf 7969849215037097885734) (lf 61029808136231) (lf 61029808136231)) (lf 85770966892555)) (node (node (lf 35736342749213) (lf 819749696221659180) (lf 35736342749213) (lf 35736342749213)) (node (lf 99740291179273090748661770) (lf 891813890416492552) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 974951) (lf 94564040146955))) (node (node (node (lf 1597587) (lf 112161729380396) (lf 1597587) (lf 1597587)) (node (lf 90673421238059478307651620) (lf 8486457142587358347328) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 119311441748167) (lf 7969669061156398088212) (lf 119311441748167) (lf 119311441748167)) (lf 3408169)) (node (node (lf 253969) (lf 136354475212896) (lf 253969) (lf 253969)) (node (lf 1556650) (lf 8634103159368411021388) (lf 1556650) (lf 1556650)) (node (lf 6376087639) (lf 999900282681540634) (lf 6376087639) (lf 6376087639)) (lf 3490145)) (node (node (lf 963870386419851398) (lf 9150638988642703196188) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8412670172895966150788) (lf 666607514862911496) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16711999689) (lf 909835981346619440) (lf 16711999689) (lf 16711999689)) (lf 14228185172)) (node (node (lf 1008911880453062800) (lf 7822338316140471222316) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 13758931085) (lf 8191327221019652587528) (lf 13758931085) (lf 13758931085)) (lf 206716307144792) (lf 1008911876090232843))) (node (node (node (lf 13221568645) (lf 136351656640566) (lf 13221568645) (lf 13221568645)) (node (lf 7449468971) (lf 8634103152771341254720) (lf 7449468971) (lf 7449468971)) (node (lf 9076798002144061571222) (lf 7305658332095684329492) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3522871)) (node (node (lf 1695903) (lf 1116978477548240924) (lf 1695903) (lf 1695903)) (node (lf 12953575583) (lf 9150593983432754987092) (lf 12953575583) (lf 12953575583)) (node (lf 123710025179297) (lf 972878685319921696) (lf 123710025179297) (lf 123710025179297)) (lf 3506539)) (node (node (lf 10478020867438799912972) (lf 963875879145439272) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 8486430125394151096454) (lf 675614718278418440) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 129207784521898) (lf 122058139615326) (lf 129207784521898) (lf 129207784521898)) (lf 16643981323)) (node (node (lf 11611185315) (lf 8486466138791496826924) (lf 11611185315) (lf 11611185315)) (node (lf 15101190349) (lf 666609718046916620) (lf 15101190349) (lf 15101190349)) (lf 3260675) (lf 1053954470104891399))) (node (node (node (lf 1630343) (lf 125357748158536) (lf 1630343) (lf 1630343)) (node (lf 12416491669) (lf 8634040106774604464200) (lf 12416491669) (lf 12416491669)) (node (lf 12691900407449987498056) (lf 8191327227616722354196) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3211591)) (node (node (lf 1204243) (lf 8265006121918684200988) (lf 1204243) (lf 1204243)) (node (lf 12953518240) (lf 8634112172065223917654) (lf 12953518240) (lf 12953518240)) (node (lf 15504007331) (lf 7969876235535350530084) (lf 15504007331) (lf 15504007331)) (lf 3219847)) (node (node (lf 2080595991) (lf 1117004865827602472) (lf 2080595991) (lf 2080595991)) (node (lf 1646791) (lf 828753600028393480) (lf 1646791) (lf 1646791)) (node (lf 974899) (lf 8191327257303536304202) (lf 974899) (lf 974899)) (lf 1053928081825431563)) (node (node (lf 127005338427555) (lf 7822320307239519846454) (lf 127005338427555) (lf 127005338427555)) (node (lf 5839167571) (lf 7969714092754625363980) (lf 5839167571) (lf 5839167571)) (lf 3162383) (lf 1053965465221333003)))) (node (node (node (node (lf 1106053) (lf 13690830888) (lf 1106053) (lf 1106053)) (node (lf 15772016811) (lf 7822338327135587500096) (lf 15772016811) (lf 15772016811)) (node (lf 14295916693) (lf 7453340366678639755276) (lf 14295916693) (lf 14295916693)) (lf 3391773)) (node (node (lf 42334217707533) (lf 125358687682646) (lf 42334217707533) (lf 42334217707533)) (node (lf 855785096552431766) (lf 8486466156383682871372) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1843405) (lf 7969849206241004863510) (lf 1843405) (lf 1843405)) (lf 3178841)) (node (node (lf 14295408773) (lf 963856088204754972) (lf 14295408773) (lf 14295408773)) (node (lf 55531042054213) (lf 5682227753418909384712) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007335) (lf 7969885243834116915238) (lf 15504007335) (lf 15504007335)) (lf 1105960)) (node (node (lf 53330676293661) (lf 7822284272944942678060) (lf 53330676293661) (lf 53330676293661)) (node (lf 1053954476615417994) (lf 101164197462024) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 7986667575) (lf 1053936877918584843))) (node (node (node (lf 872488965) (lf 123156845821996) (lf 872488965) (lf 872488965)) (node (lf 95119165653132) (lf 8265105220901695832128) (lf 95119165653132) (lf 95119165653132)) (node (lf 122610110881943) (lf 7305604288900155785236) (lf 122610110881943) (lf 122610110881943)) (lf 3195179)) (node (node (lf 1187979) (lf 128658296356966) (lf 1187979) (lf 1187979)) (node (lf 12752076954) (lf 9150639015030982262860) (lf 12752076954) (lf 12752076954)) (node (lf 123160269340830) (lf 738678303040503840) (lf 123160269340830) (lf 123160269340830)) (lf 3424613)) (node (node (lf 10404368998033136959498) (lf 954857684640038952) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 47834058006599) (lf 7969660047360073564168) (lf 47834058006599) (lf 47834058006599)) (node (lf 2040009) (lf 118754638495792) (lf 2040009) (lf 2040009)) (lf 737291)) (node (node (lf 2886000675) (lf 8412634126500250615852) (lf 2886000675) (lf 2886000675)) (node (lf 6375989323) (lf 5903624713299868942348) (lf 6375989323) (lf 6375989323)) (lf 136905708208312) (lf 954873081225707592))) (node (node (node (lf 11074183301) (lf 117660629778496) (lf 11074183301) (lf 11074183301)) (node (lf 11745452199) (lf 8486421118188385828936) (lf 11745452199) (lf 11745452199)) (node (lf 1777753) (lf 882786895388868628) (lf 1777753) (lf 1777753)) (lf 3309887)) (node (node (lf 1140957193) (lf 774704903854850076) (lf 1140957193) (lf 1140957193)) (node (lf 864796144030826654) (lf 9150621005030519259220) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101272225) (lf 8191237162221244547104) (lf 15101272225) (lf 15101272225)) (lf 3342703)) (node (node (lf 10537361557) (lf 918844280247222312) (lf 10537361557) (lf 10537361557)) (node (lf 1646665) (lf 6051252706886319079432) (lf 1646665) (lf 1646665)) (node (lf 7315693645) (lf 8191327250706466537534) (lf 7315693645) (lf 7315693645)) (lf 774704900767711243)) (node (node (lf 125905692565637) (lf 1053936877918961708) (lf 125905692565637) (lf 125905692565637)) (node (lf 1843407) (lf 6125012663782550487052) (lf 1843407) (lf 1843407)) (lf 3547567) (lf 1026937269984591883))) (node (node (node (lf 79791760605864921497911300) (lf 116561923440716) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1343636) (lf 1117002666804461640) (lf 1343636) (lf 1343636)) (node (lf 123709622509769) (lf 7231844335302459260950) (lf 123709622509769) (lf 123709622509769)) (lf 3342663)) (node (node (lf 3422740499) (lf 7527172387765978988572) (lf 3422740499) (lf 3422740499)) (node (lf 5033746499) (lf 1053965465221333082) (lf 5033746499) (lf 5033746499)) (node (lf 1876069) (lf 101166210220070) (lf 1876069) (lf 1876069)) (lf 3441021)) (node (node (lf 6375596055) (lf 1117010363385823272) (lf 6375596055) (lf 6375596055)) (node (lf 14564270277) (lf 7969741112153366380552) (lf 14564270277) (lf 14564270277)) (lf 2023651) (lf 116553870016523)) (node (node (lf 1035927981061849222) (lf 8265096208204882935862) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6107619411) (lf 7305658327697637818380) (lf 6107619411) (lf 6107619411)) (lf 3293455) (lf 100066027552796)))) (node (node (node (node (lf 1597573) (lf 15033172008) (lf 1597573) (lf 1597573)) (node (lf 26941055131685) (lf 8412634137495366893632) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295802005) (lf 7453376395475658784780) (lf 14295802005) (lf 14295802005)) (lf 3211553)) (node (node (lf 81000834017446539126980612) (lf 15033172058) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9076653869361651826838) (lf 1035940071327088716) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1679517) (lf 8191246163922941165590) (lf 1679517) (lf 1679517)) (lf 3440987)) (node (node (lf 10256777044238822162438) (lf 1008892084881145884) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 117111478853827) (lf 828739306377019400) (lf 117111478853827) (lf 117111478853827)) (node (lf 127008828350631) (lf 882806693443436586) (lf 127008828350631) (lf 127008828350631)) (lf 12214919222)) (node (node (lf 10625756967207516225552) (lf 8633941012189639344172) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1495254455082893380) (lf 7305793433487435923464) (lf 1495254455082893380) (lf 1495254455082893380)) (lf 16577781975) (lf 963870384875814966))) (node (node (node (lf 1409392645) (lf 136350985551916) (lf 1409392645) (lf 1409392645)) (node (lf 11611177100) (lf 1026926274868363328) (lf 11611177100) (lf 11611177100)) (node (lf 122609976631495) (lf 720657307461222420) (lf 122609976631495) (lf 122609976631495)) (lf 3457325)) (node (node (lf 1695889) (lf 864776894657396764) (lf 1695889) (lf 1695889)) (node (lf 1423172670715166748) (lf 9150548947436481200212) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 1843297) (lf 7305658338692754096160) (lf 1843297) (lf 1843297)) (lf 3359079)) (node (node (lf 711654513434574986) (lf 1053936877918584872) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 98531217785703672605851654) (lf 5903633718300100444168) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076604459) (lf 972885284000301124) (lf 61030076604459) (lf 61030076604459)) (lf 15301927012)) (node (node (lf 11476983971) (lf 7896161321232462676012) (lf 11476983971) (lf 11476983971)) (node (lf 7449862223) (lf 666609713886167052) (lf 7449862223) (lf 7449862223)) (lf 210014640652382) (lf 1035937874518523976))) (node (node (node (lf 1105927) (lf 126456722931776) (lf 1105927) (lf 1105927)) (node (lf 26941055115281) (lf 954873078205808712) (lf 26941055115281) (lf 26941055115281)) (node (lf 53332287348809) (lf 7305793440084505690132) (lf 53332287348809) (lf 53332287348809)) (lf 3440961)) (node (node (lf 3288473609) (lf 8633850931400998748188) (lf 3288473609) (lf 3288473609)) (node (lf 1441187619047702576) (lf 1035945568885227606) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6778806339) (lf 8191327234213792120864) (lf 6778806339) (lf 6778806339)) (lf 3375481)) (node (node (lf 10805813389) (lf 1026930672914726952) (lf 10805813389) (lf 10805813389)) (node (lf 48933166948361) (lf 7231844327605877866504) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449960495) (lf 8191264203610218119236) (lf 7449960495) (lf 7449960495)) (lf 954848891969896476)) (node (node (lf 30239321546787) (lf 8634085127377715462188) (lf 30239321546787) (lf 30239321546787)) (node (lf 15101173905) (lf 7305604284502109274124) (lf 15101173905) (lf 15101173905)) (lf 3227913) (lf 1035945571099918422))) (node (node (node (lf 109960357789828) (lf 126457528238156) (lf 109960357789828) (lf 109960357789828)) (node (lf 11437260579116744491030) (lf 8486529204579442917448) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9150593986187843240136) (lf 828753600967917590) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3195211)) (node (node (lf 10403111059) (lf 9150485866255372320796) (lf 10403111059) (lf 10403111059)) (node (lf 15235326147) (lf 1053968763756265562) (lf 15235326147) (lf 15235326147)) (node (lf 107598678076771388835266596) (lf 91266847473702) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3359103)) (node (node (lf 12819112095) (lf 136347495645224) (lf 12819112095) (lf 12819112095)) (node (lf 14564270217) (lf 828755799051681800) (lf 14564270217) (lf 14564270217)) (lf 991349) (lf 123151745089547)) (node (node (lf 22542605918217) (lf 1116992771199811638) (lf 22542605918217) (lf 22542605918217)) (node (lf 14295916691) (lf 7010528436916257636364) (lf 14295916691) (lf 14295916691)) (lf 3227925) (lf 116558702215196))))))
set_option maxRecDepth 524288 in
private def p25332 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b1a35fc7010d7d196632c86d68d4f1964353466b8cb219aa352c6a50da91a6636986988c471b4c31145cb8dde172a2ddc6fd0b751bde37d85ba8de71bcc2dd46f18de216ea328c6f90b75173e37b85ba857f194415f40158b9e00522e6c5cd0029172e2e580148b8f171c00a4e7b82e209341644e4d80c2059c06f82010072050c7264e0b81ea018c7054e65878639926f4c59b1bd1374e0488dd28727024c1c940ad811a02b2054c08d015107ce03681f2872f024c1cb41f780da07da0fac06d03e907e603681f88437024410d434f80de0d3a095c06b025504be035812e826301ac098408180d20202053c08d014d029604680a481570234055412d80d604b203ec06900f935f60478d7c827f023c09f435180de0d421a9c06f06a50d36037834c9b470c046d14e2381d6388a0fdc06d03f5393672680729cf305f4700c06b1c0139de27880328c7f1b6431f40e381be038a73ac06b02fa04aa739c4d7035139c626781a886ab01bc1aa46578d4a195a737c4a913951836376860c9cdb021406d82270082026a735c0f102350cbe017832e9cb706e40ed45f58696114205ac069009a01f203dc5f501690126024806900f518161e280d28ba7174c04f45f380c202d403085f30dba181472d811a9cd319b42ed4e67884612f2732c06d06de14741a94e6395ee12a4570464f8afe193a70cce19016919fe377867e872b024c1ca45ef80c202d42f786ed0bb601dc0028df49c3702d470d811c8ce302d42f785f30dda1b742ed867100ea001c19e439981260e62730c7030b7d18ae13e862a9cbf02d42f985df00ed17e62fc80b49cbb018408e4e5b84f607ca72cc5ef016937d66fa81e89caf01840ff803b00e539562ef86469ca7037410082450c5537fe16e82689bdb03340638dec8c57018471286a50c56079c00780051bfd389603085e30c12389270cce1903d5380e05a8e03033d184670e86109c0f005405a8e070b95394607c8df68cef196433b45d38ba602d22f8c5f10169393e71f82e49c9b38a40cd4e0d83723832725c06101ae026c03a8e498bbe17aa723c3f7094a1232722cafb071a2ab2721ce39040a18cc3734e398afe38e2720c2b904ba0b9271fc6e30cbd38f62d58e3b8b761b8437a86f28c671b6431945d58baa1a5271cc5870b5538de381869d8dea1a72371c6e50dc517de2fb80b49c6b041c139468f8dea1a3a719c5910952170a6fbc06b031237da1c1c04d070538c603480eb07020202313c6dd0c4d38a631085df8dba177a071c065040238a203dc0e300f538be03180b51c36048a714c03900e517a637785e89be737cc1324d8d8db6170a37fc57f1bce1b6e2dd8d8d0dfd15d62ba86db0d6518de37786369c3338643134e1180ca38a2312c167028a02d404e85d38bde1bb42f345d18cee02d42e985f88b93189431585c90ba2176c33a8e109c5b17cc05a4e119c2201da715c6dd0ce138a60db81e89c4f0bdc21583449c4b01cc001811a9c4701346cd4e21809601ea70fc0930782034a70bce170169387636e86049c37181470cc6dd0be5385e2fa8daf0235385606f8e13816a17dc13386498ba21922708c007067d180637686009c1f01cc6f8c0b51be2176a706c25b00da0a1c0f946138da6184a705c16f0235382637686248c1f1bbc307466d8dda19b2703c6ef0be1381630e819c9c0737c430e4e0181f204aa303c6070da618a26ffc11b00e637f630086ed0bb517f637785fc8db71c0436d4dfb8ba218aa6fcc7030d931bd43644df7851204aa6fac62b016a17442fb4df3816a190c6f8c6ed0bdd37be036825b1bdb06e40f9407f80d201fa6f5c06d04b606e40fa4d818b0e17046c085a89b070f2c25e464f8b0e360a2ebc5d70c9d37a623a85b6838307042be45d58baa1ba22ecc6df0bb21bfc6f3c5870b8537962ce82a50b6d378e6d280328cb7196c2ec86ff1bbd37860dd805303b5377e2c985c28c971c043254ddd8986376e34786f50d551a4637286908d371a6c38086148d1b1a346ecc7010d35375e34d87010dbd3756016802f09e9374e12b821a9ba316a46e7c4c31b9b1b8c37286ac8503164c16182809b97160c22d83ef0815372600d802f0651371e60e82271a5537160dd82b49b870ac415a8dc1812206ec12c821a9b7f111c21f81049b7712546dd438380d20e0c03f4dbd892e36ee0d481a702fe0baa229c30108a536e604983c706020e626dbc0bb017e12e2329c6ed0ca536d605f80cf034d36ce037834f0b3e0d326d8c6731b5f1b4c3034dad869e36ae28a85190af9031606280cb006536a62c085011b4f16ec35b86e50ded36960de857c9b4701bc1e3834c9b4316d42434d9f81fa10126cec5770af6113a0d7c0f9023106ae05c80c7035506a60d780bb0351366e034838100f9114e04983c70725113622985790899365604982fb1b2936661e184b780de0d9c17c834e896712dc06784b29b2f0f1425c4d95874e0f041c94d938802100c6c782709b2316ec16f86f30dea19726c7c1d903a200ca6c6c7010de1362e2bf85ab09f6362637086b58dea1ad26c3c5bb0c7e1b6437c4d85871a12421f2c11304e50f4e1e983e501a5360e2d585c11b031b7c6bfc7010dfd35f6081813e9af715fc23585ae8b5b15fc2c685ac9af30ff41ff803283f706fc12b81fa9aef0fdc2454d7583c608122d4c57f0b51) (q (ReplayFast.packedGroup 6 0x1b342a04fab8d9a1a827d4c82901321fda7d3c6e10d6a13e234dc48d0d3605327d2c3fb1f47168c2be4f9d8aae3e727d0c04b00fd3e7e26e84f89f3b0c5427c4f9b862e3c727ccc6510d120e927cbc5a308953e5608882769f27129c245432f80360cba7aac2c31ea93a8602a80ac9a8f024c0488ea09a8335045cb835b1a8d3e465b78d0306b634127c7c55d0a213e3605b83ea88f711ec7b74f8b88f23dba3e6c69508151e662ad87cc8f2b024c04885570aa61e5474987989eef02340488f768beb167c2fa4f898d4a17da7c3c4dd09f53e162e78f838dc616ba77cc57f08ce1bdc2e786951df11f3604980910aaa15643e64f81871a122a7bfc3f108193df6013801902313dee32886b909f13de636685429eef075411e4ef59dea150a36dc6db0b813dd6046809104751f363e98e930f99175e2c682830b52175c3754f73894e12327b8c5d508193dbe2cd85b69e4b3c942054f6d8afe3bb27b5c14717dd3da612b81bf03e925966fe811a92b325c44b2831512b13d9e2aa855d0da21c0c7ac4f65838615f27b1c57d03860ad27b0c1b903e9133e26784ba8b8f01940d985c69ebf0ee417b850f06893d7606d80e116313d6e29d821a9eb3163c2e04f579b1216aa7aac2b905c10a1603582849ea7137427f4f519e9a034c04782b49d7f3afc19e4f4f9c6e1232142c06f089909fe13f856f05093d36048825901a53d2e12d81f2969f03c407a8bb496932d3c29f8b489c37018c70d461182de04d4308811c9e93016c0194f4789da3d162d0857c836b090c0da821f04193d0e21983cb06a53ca61e38f289e83150c79fc2c11e7b082c157447188e211dc1944f3b85960aba79cc1e31a013cde26d84fa9e6b0fbc22c840c9e671afc3594f2f87de3cba798c4c50d5e1c22797c4591c66103434887049e5b03ec09f4f2b84b20b5a794c301069d0cc67928410864f0c9c00f83309e4f039c0544f258d2a1bda791c68907453c8625384c49e3f1b8471c4ee78aa23b9a78ec68f0d6a13e42b8840a9e370c641d14493895e124a78cc1d504ed3c5e2d184549e2b168c14d4f1387f61082788c6510d9a1512787c6e10b5d3c3610982b49e1713942a44f0985820ac2783c6190ded3c1634784a91e071aac2614f01894e123a77fcedb0d593bf634a86e90b513bee37085a89df31b8c206856d0b513bde27484e700653bd636386f09de738fc1704ef1822a09da777c2130a953bb671d85a89dd7084c1574ee98376086a773c08b01123b62772c6e30d953b8e04380851dc30aec76fc19702993b76723869f1db71b8c2d44ed989ba1512248c3f109213b5e03286751c5637ec76ace2d001607a2769c08b07721ac21b4c2f906d20d32768c055014d3b3e2f4866e9d9b0cfc73480769d97060407686049b63018c21586ef1b62048a764c14901353b1e12382dd05913b1627585489d87091c16e85f70cae0b22760c0db073a010c04f4ebf9cd201d2694cebd1a620d7c6944ebd86b60d74695461f8136187c0ce4ebb830604aa75cc17504fa046a747c2f9088e3a3a73bc4f31ced3ade27a857c9d6b0c14181857c82bf0ec40af80a69d670f0c1a74eb187020202757c3f109153ab603a8e499c920272755c18b02553aa606681a49d4f03441f54ea582e204d2751c2cf01a53a86275854e9d3f0bcc19e4e9d884604b274dc5650cb218b274cc12d005e0d3274bc19d013a187e2f4861e9d2b0bf41964e9389ca153a748c5ff0bd53a1e0288e869d1f0f2c1a64d719ae20efc6b74e0b8bbe17fc70e8e0b00e93a362da82aa9d170f0c1a64015823a36bc00a4e8987860faa743c0e702c23a161d880a69d0701140844e8185f20ca273fc031065539f66d281da9cd7047430085fa9c0b1ac47024e5d884612d272cc437025d394e16c82d69c0306247004e4b82fe13540d64e278a120cb26cdc0eb1b35388607a81670bce183409a4e1985f20cb2705c10b08b604726ffc0ed034d37d62dd866505c10bf617f82fd0af936f60398dfd1c1536ee0258d9a9b5b03b41f5470180e6178c32482688dfb177c03945f380da17ca2e9c0850ba51bee0328df48df3019470c462581b2189237ac06f1b59172603385c88de7091c6ff46ef876e389a376c0851c951b9624f8dbc8dbb12746dd46d982d239aa36bc1691cb91b560b48e5280ef018403b407380c201ca03ac06100e901e6030807889fb160427e44ff8b0213fa09ac0870269079e03281e6813f021404f420d8112083209bc087026d0d060338340867f019c19f409b810a026a1c7c08b071d0cf6033833c868b019c1a2434380ce0d0a0f6c06503d907a603281e883d701940f5412380c6048a08ec0630239047e031811e8243018c090411b80c6046a04ec085013910462c18410881f160c207440d8b0610322d5c57f0b5516be2bf85ae8817160c20545018b02140227cc58109f113ee2c084fa8da701ac71046c38dca1b0a326c6e50c9918c637286308d6f1b9435b46d18dea1bca343c6f50d0d18ee37a863a8c2f1bd430b45cd8dba17322ffc6dd0bfd1ac63768e588b8f1bb42e346678dda1b42332c6670cc9190633386408c6b199c31a461b8cce186a357c6b10d5d1a8e35886a28d2b1ac434a468b8d621a2a33ec6b10cf9186635886188d9b1b6436646c58db21b12344c6d90d1119ee36c867a8d731b6435c46c78e02) (ReplayFast.packedGroup 6 0x50c38a45fb893a1cba085c06900de01ac5a380f102162d540b78e6b18d5042e01f806900de01ac5a380f100da2dcc0638021027e050408585fb0bfe18042f58eb9023a2e6c05782ad01362e041108b8698d700fc0a3810a9653009400b8495165131960a48e9697573194269806900de01ac5a38ba9084e132c5d54c6586ae108c0378069190a2ea4242829f0e76129439a4c6187d616d47ef4c59810a091406d85f896fb09141258b7c98a7032c05c83eb018e313e24f81a6989309f436a4c478932121a312c2450c4930ee28482768bab17542d7477d80de01ac2bd857708a907863be84d303c21cd4253873a96572c945c7835f1a792c961ae835917191df61ab80250042005c5928497093212541948b2b02321df2618c58b0b512cae0108017023201bc0348b2b16660d7c62f4b2b86ba0d645984b2583c2128c1428357019602e41f583ad18c232143bec06f00d22cdc634835b18c51c461dd805f02ee10ac388868381be080412286b11c36176c001807288e30d5c64241e186ae07842388683164a1df41ad835d1656132c6b04ba3836e1bea59cc24b1c211df6592847103c21a0c265835700de35ac1af877d1ab92cd62ec8e389657009400b841f1653125c1944b2588e2078434184cb16492c9e0fe8fc2964b0d5c0378069175e2eac1ac8ba30efb009400b83ad083e0ca2341c4d308e31a0c39d41e180de078463584cb0d060784034806f166601b4627847118b1078634181e10e7511c6100877c83c30d5c592835b06ba11c40f080cb018e12f20f0c47100da01ac02f8c6f18a630c463284d7188e2c9c0f08fc718752c9e0128017065614947e741e181ea05a406e839b074e0ebc6368bcd076a05140f0447180da01ac02f8025002e12545938c6f18a630c463284d708e2389c62383a71892037472b870d18da00ec0d985dd1f8e0bdc61d80f50b952c9e24a8025002e13342688c63188a0ca41d78fc71796058c61c81450e292c960348b39164a2ca414f8479166e0d647ee8b2716612ca60348b390d0601a47f1835916623f7439d8b2780d20d5c02f8025002e12542688d951c4e0ca45948b3516560e6c1d78fc701160ed45898ce5164d3f8e0348b37099a01a47f14b2580d22ce41ab8b25053e32142428b36964b01a40358b251fae133459b4fdd80d201b4596825316753f5e21487328d0701a425f8683053e3f5c7ee8fe39fc62cda7f2c6731c5636bc716800902393f8e1ab80cb01723f861f58fdf8936121a7eec4bf18c13f5e25f87e1853e032c063806f00d6115c235845f0fc2353625c844c98c30d5c06580b918c20faa698c4dd0aa213ea67ec5af0e993396020862498cf15ec2bb845098c3126c01080170f0b127c08c467d8b5e0d9433e86e88d071a0c3c28357053e1f6e20d84868f0b1f6c1ae8fcd0f09315626d84f8989b094431547858fb60d743418d4d053e01b41378785185b30b40ff820319f930b6672820119d51f6e14f8fd7053e01bc0368d17185a34c23bcc59f0ef11a0e1ab829f019602e434183eb189a11ac232849b0fb53136036806f189e3164616c2011f9a1e12341c35706b6032c05c83eb00da0eb46268c6718ae037c100868307523182341c06d189a143c12983bd00d630b406580b907d60e6c06480c700be0084011808b05ee1a0c29d853f18aa086c10e8df302de127c09f8c349f8b2edc0b48bb29a9b35341ab86a89a9b0d5c14f80cb017201bc036806b1fba1d342358d4319263424667835b02d20fac06e8d3f0b5e0e9c36f8d4d1a4a35246bf83bd04a6143c10082f70c563f1471983449fbb0a7c22b8fdb8e9a3f366e785ae9c4f009400b8e269d2333a47e641e1810a00dc04e85eb0bce177c70e86b100e6078408d4ca782923a425efcbdf194e051c5f54bdf8292050c5ef4fd98b0e16fa7ebc46b0e993f5617381ac882b105423f4fc7818e008424f813e96332c5c5948b13028a2c9a58bcb171632051c5a84b178292050c58b4e91813a3a440854d4f84a62e5a699cddb0821346600980051d99323e2ce82a51f8d0a7e6a7829e990b1cec393845f0e651de6037806b07f6114214fc29f190a1de43ef806d1a361c5c1008d34990b0a7c3bc8d190fbe01ac0368c850e2e08046474d198ef210a414f87df0e2e01b40378d19040234ca3efc06f00d601a45d78b4d08522eaa3bcc06b053e1de23cfc06b0ef301bc22687328c0f1f7c3cf81e30ef1048e0f686070245353e06580c709711aa605c80cb0dca0faa14fc5371faa16c42da845700da01ac01280171a9e11d439d87270e5e163c26186a91afe170c160829f0e3e14c438b873f065a078c18b8d029a9f16d406580c700da12ec6858fd5018e032c25d85b500de35142878d4e9fab14ac3a14fd38586377c16f8fd18cca1c2a7e7c7430e4e0cec3994fcd80da01a45b78cf70406338a674c20103fe33a27e5c2010e2d3f260ea82709f8f01b4035829c9d8f05ac7634fc5848a3b5a7e1c2450df517262e481e89f830bcc1ac833c9f7f094c0f44fbd803e009401580311af210827ddc0c5069d3ee628e8f609f6f033c05f81ac9f6b092406d8e2c8d070e3c2b286a50d0502a6052849f01513ece24481369f63018c0bb85f69f5f100431cc3090af90836045853f036e083474d81e8841b3ebc10686390cb215927d7c25f1f133e242b24fad8ca2))) (q (ReplayFast.packedGroup 6 0x19fe02280230b6a0c3422b874d0e8616242d486e10dd21a3c35785c7092a1cbc39a85cb87e2102a2e3c45709921cea0f2c6e107e20792238c03f18c906ce0d98b26866f133425d433582d2038470d430f82d203c41878e1d0c4206740a48c08821712fc0b480dd0172005c204830f1c3a18840ce814102150c3e2f68d2c81c705a406e80f101c6080412285db0bbe180470486d706760cdc76a41e58d1e102a022c0a503ca07840788045066a132c18743398292050c5f1430f86ae02941ae835b1ac2365420480a503c200e41ae835700da346c6148d6f1a6a021417b80e30bb617742e385fd061e33ca0f2c0a503ca0cd6251842b0f3d07960f2829f0e9907960f08045014a0d6c1ae80f100da079475e8d1301c6176c30085ed1d722cd20f2c357019602e4354415f88e2036e06580c700de01ac6a6404583c20114052842901b601bc0358733089a128c26881e481b710a41ab806f00d61ccc22684a303ca125406d8025002e10240af8fc7065107963f0873a82bf041c0348b1702c61c5206dc73306b2041c03680691e262dc439784690e9a14ac3a1850f174901160f080f1014a01a40af8b6302d2036c19c8337076a1d0c399811d175a1de43018d950e5e17a45d08313008a1cac2fd83ab1645036e03481e102be1c345b1806d16ee02940f2827b04fa2e740b4806d00d22ddc07880cb018e017c5c4824501c201ec70d8623084610ac3ef84bb0192031c25f80da83cb1c340b4806901e2017c0f28e1701c22e220f2c06d00d22ddc1228b8882bf02941ab8c5300d213441428335175d036e729819e804701a40af81e50046182c6d7867701b62d74386806900d62d140b480a500da2dbc037805f1a9e35045c283bd01c201ea06dc0a500d22e341798b25172601ac5a2806d16de032c063806f1a820ef42878345084610ac36c402380d2057c05281e5164a2e4c1ab80cb0172036c26b83eb00d2057c1d88b1f0752008a06dc06902be02940f28b25172607840358b4501e20d5c5ae8169023a108c21585cb053e1212011c0a500d2057c5c883b501160e6c0f081e5171a0114179806b168a03c40368b6f00be008c6a78fc7170a2d4c06d816f0be107961d681e4804701b40348b6f0192017c011867f0bd22d541c78b7f0a76086c10e809f01b62e1236cc4cf172907961ab80cb01720792333c4250e65172e034806b02be2d140528fd70e662e4c21584cd1729102606580b9075e079659483ea82bf057c038871682bf07840af80a506b601b40f28d0301c634820f2c1e10072057c0398357004a005c7488509075a0caa0afc40903ca17742f485db0cce078401c80a506ba0d5c06580c9017201b4035802302be172c63f8c9317a2135c1f5839b074e325404f8c9119120ef428782490aca14fc10e853b0436321a2e5c357014a0d7406580b90b96135c354c3ad07d5172e05283570d5213441428d4b066b10ac39941e58bb618042ee81e1007202941ae806d00d6017c3868335199e324c6848d950db205a40788d49076a0bdc0f285ca866b078403583570bba17a4052803906ba032c05c84d307d61cec1cd83af0e1e0cd4251829f1fb51c3e63a85fb17a10cd60f0870d0bb6180405280f1066a33442f6c1770856047219ac1e101e2176c30085dd00720294036805f0dae1b640b4833508560cdc2e58d0b03cb07943584409814a0d6c0368d030bc619242ed86671c12032403780690046350469083bd0a1e092410082651c22159410e8f5b1a3d0c3e71384070219057e05c801702bd029618780a483bf032c06380b909ae077a187c3570196031c05c84d503bf313c1f540a580de077c66280a503be01bc0368fcb197d077e0ef816900d601bc0b68c9f02ce31cc2658357019602e47e383ea83bf02940f0803906ae032c06380b900de008420483eb073617b43b3849b093e0eb409f8bdf0e1e1d7c5b3830f03be17ac2fd8c0b04021d4a0efc0dd007201bc035805f0bbe01cc0718c8d1c3a03c436c81df0b992d9e037806b183632646588e210bf51d9e06580b906ae0ec41f545ed819602e41ab83eb014a01bc0f0806d0bda0ec45fb45ed80d601bc0368c8301e2032c05c83eb0736037401c81490bf6329c2f585ed080e387470586230dae345c0ce842308fe0a7c252849f0ecd17fe24c87148813126438a80c70282008403781e1081204fc5ef4409828202e400b810b892e029a052c06f00d207845d5810b1752134c034806f00d62d1c0f08bab08122d840b480f1023a1824324860306ae01a40378b61019602e41f585ff014a00fc0228b21075e2e7a052c39b0bd201a4037806b168e03c40368b7300be17ec59083af173e0eac0528ba717020bd45aa40a58172005c052821d00da01bc0348b7318d62d9c5c381fd048a038413245fb829217ea635c0b9002e08d405245ff873617f42f4806900de01ac5a38b6101e205042ff8b21075e3a0c5cf4b55811206dc2e545ff807e17ee06c809c881301bc034810b17520d5c06580b9081217ec24f83ea8bf701a4037810b09ae2ea2204c0c70172135c0d3410b80d201bc1ab80c70172009400b810b080e10245cf83290bf617fc24b81a68bff01a403780c7004217fc09f8b548bf70d5c0858407004a005c037806908122e7c24f8328821701a4037810b164202e400b85fb1d0917fe034806f16c2) (q (ReplayFast.packedGroup 6 0x32427f6c38d0a890ace047809105653fae230846b10d13fa60198fe782763e9a7f1c86d08c622527eec0bf0969030606280c109713f6e270855d1e823d624decfdb0aa615544de4fdb93ce156c55b41a383460bb27ebc9d70ab62a827e7c4a914693f2e1c68e969ed7122c2578a368a8b1bc46ec86510d9a129c7808f93026615c42b685451b1a082c7b54db19e760b2c6d84fc785f60e5a7dfc20b170d2b762538adc9f6b0b0c7194fb393fe0b0c5224faf8b4213bc2be4fad82be0aba7cbc57b0af23e5a725ce4b01f60ad27d3c2b50562096410d4f9783e2148a7b5c2c105652b962578ae49ebb01641954d5d8ea6353a584caab1aba2c227adc57f1f093d5e2cf857c930309744c04f5385a60aba792c0e10365196e32d82e08d871b2c36185109e2f129c34f87051e023c466f381331e113c3e1618d909e0709746c84eff8aba353c6fc8f589dbf16742be4c5398a6086a76cc5511eae3e7a74bcd4f1bf23a5a76ac5590da13b2618b8f9f0f9b1f3435d4ebf8856386a75ec3c10729314e2748c529d77119418b840a9c9f0f047274eb980b60cb274bc55d0b1e16fa748c3f11ba53a1618c8f1c9d0707346c54e6b88ce395e2c38e5385723bb237bc2b90ded393e1ee83949c970ad4662813e9c4f166c2be4e218416321a68acd150d75384626d85891b15382e35784a90985375e2d0829c989f12a46274dd38b063c926d8c15f0531368623485ac9b0716242d54d5d8aa635726b7c3190aa6160c37b85cf16ce1a2c35b83a30446183231cc3070c71357632886cd1a9d29fe295853714fd35362a88d4c9a9f13842ae8540955f0b2c15849bb955e15642ab89ba955f27942ad8aae9a9b15542a989b69a97361c1184d498a1614cc194479d80461e7269ec053014d34b60cb8df48c370b0c17040958c360aec15a81331dbe025411d4aa58aa615445524d1f81ce029a68ccd890b5d345634a841099fb3c747874ce58aae017a66bc13f0569331616a82ae99870abc0c2813e997f13742a88cbd9b4e13ea658c4dd0aa23eb2387c70f089932a60cb88a8994f167c2914c9f88d621ba64ec0cf05ad2ba62578ae89937065c4054c999dfe131256ec4a915b932561618be299231a747814c8d8d9a321a1edc3db01a5322e20080329913393c2d44c878aa23b622e0c59305861702642c56b0b51320e2078c818d2a1aea5e9cbd30e0931e6233846914f531de2bd8577089531ce14d8c71830603fc09f47538b0e1d4c365414f832e053a636cfab18d931be2cd8fae94bb11842358a5c98db0fc47c94c5987e23e4c2c38c5898d7100c2be468d87e21244346840a95cf12bc5734c658806049c78b4c61894e2cd262ccdd70b5517662ec85a88a8f13842ae854698a706ec2854c4f9e6238ca60dc3171b95302677e840a97ef065c5f1cef30b592f4e3718e3897a305ec0694bab8da23c7a5d2c46508ce2a1a5cac5871b151ede01187b6970f16045b3414b832e052a538c46508ce11645384b8188ca11644344b7f88c222125b3c55109ba3c4230fc0d90c3d11c606c847096ab02147da4b5381ba06725a6c1771b6118362a8860c968b019462c4b2982e63eca267c181099d184607a8610964f00fc764449387ee124a379c0e10de51bbe03386ee8ddb00dc376410b830e042a592c187027d036e24a80da8bf700fc2fd4b1582fa04b23f0c5511ea51f7e06f8f5c8f3f0b0c6ef479581fe3aea3bcc55b0f291d9e28785c886d30f2c21983688ebf0ab417647538dc616aa395c1b903e51c3e7cb8e788d5307342ac8f368c5f081c79b86b50c5d19c63388001001a3afa353c1b903ed19fe75a8eb28ccf37f403a462585ce392a055c0e70155172668c85c88c1b0c647a945ff8ffe1fec234880c86730ce47b58ca88bcf168c2d083508b8f0c6418b8956896310fc6c14409809606ba187c1bb03b50786277803283bf0be4745415f837e374a085c3c9097103ce0c482d681c7084c11c40a58aae13e202fc58909b63e9c2d540458aae362a012c50f1f7d008e06580b900d60d5c0528023004a01141ae835b193a1aa40128023014a07841ab806b008a0d741ad8c9d08122f5426a8c79029217fa022c06b00d22d2c0af84cb050a199c5a6402580d601a401180a506ae134c012804503be2cfa022c357019602e41f5835706b601ac0ef83ad18ed00962698023014a0784012803906b601143b3839b00d601b402f8fc7075a0ea46408bd318e2326c04283b50c4a322a022c357019602e41f5402589a60d5c06580b907d60784011806b00d2009458a8149007e0e6c2fd85e70c1a3f1c59e80f302ce04d2012c4d30ecd008e022835703be01140118357019602e463081e10b8e1c34052835b004a0114078835700da017c25f84cd0cfe05a406e84b11a2a038c085830e896312fc0f085c7014a0d6c022845701e20eec21585ed0e66125430584790e5e1a9c3a684b103cb07942d7467f80da017c66b8cbd02ee0eec21586831985171e022802303c20d5c2e38da1018e02e40348021002e127424d81a70e2a04fc0538b168cfb125424145c789a60112012c04508ae008c18685b50e9a19f402280230b6a0784012816901e20d5c01c85c7090a121c2118407021b047430185fd0219171e1ab8b28804b0d5c01280170cfe1b6424a8023008a16d422b85c71b9a33f236cc5250659) (ReplayFast.packedGroup 6 0x160c44549b79fda22ca346c9bb07b61a3415c89b713ca12744e290010a6e26a2346c49d145a14dc34647e1862a1f8253bce3305b613121c3c581012e127c4dd838714ee12742538acf15ae0e347f68e9705722b0256bc88f0a6e37744394acf905e21dc15c853707e2219423283171ba52b361c68d6e958314ac41d4ab7822a09ca53bc387012e127c4dd8879114a12742c08835110e0ae41c5c319150d0e1e24f809710b212742538387144628c429b8ddd14250e1e25389bb070e0e3474b8ab7071614dc53b4ab78a5628ba1c3ca170a6e0e1a55ac56d09192a6e2538e6e9127129c25488929523129c7e7454389ba150a544cf631f4d2a1e6d38f9e950b08c453ec6410d7929ee2768fe894ef11944284a758ca213747bc4a4f83c614421edca3f0572274a1e6c3cd07b515067d58540943f103c6408f9e8d270e341cf468d943e283c8008a4e87170e3418c85cb0d1a1a4c09986cd1c420ad21c3c9bb071621f48008a0f13520e1c4af438b87e2160c53a8865105a20541c5885094eb119476449bb9a9a26ea52fc999039a2542528cdd90d65292e2c08cbe946b0c642e589df990214024e1c44f08a20f2c25c49a585523fca3f5cf230d411f8e7a088668f6f128c59a47ab9ece21b237bc5550ded1e362c18f848e13162c76e46cb819e0faa2b7c4011b1d0e1e12e83868abf10041a3830a8a8b1e342bf8e570f550e1e2c182b9070d0e2e15c825d070f1bc46c88dd9058219bc7fe40978a66025a084c3c90729025e04b88a50212025c24e838714f62b3423485af0dc21a3c2e58313093e2aa21c3c4a703ca299c2358fcc8213025c298849d15b22a1c5818b0b093e129c1c54097821215143658f051fde127404b8a7313a21f8c56085551fea11a42d786e10dbe1a3c3648d7f1fb62bd424f8ac115360c4c6e5840b15b60fb47ab4097893e1274384846b1fae1fac7eb870908d6161c2af815704e60a8c2d486e10dbe1b246bf8fdb070e025c41a43878a4a2a7a04bc46b0b0e16a43748e0b0dc21a3c343857f062615bc1cf840b01160e1c2b883f5012e2122384ca5f08ce26942aa85870b521b8436f86c91afe3f6c2928a748d97151429888a68bfb10042be45458bfa127c24e87091fee1b2c545838d1aba1512365cff70b0e127443684691db61a7c36587051fb6157c0998ffd0a4a2a9a384c5871e0a3fbc24e84a703ca2a44384846b0abe04cc3db85a91fea1b8436f86e30d3a1b246bf8f17091a391c7ed838d07da2a247ab8a8e8e1312740f28a91094e14947e545fd893e14c424e85fd155629f4567838d0626157c0998a710d1917f64de849d0e122a4c534838d0bf91c264de85250abe04cc7b986a10d461b343848fdb150a400455a47eb8a4a16bc7358ac28cdf04cc1584109893e04220f2c4a70b0e119c76d869f0e0a3c447b941098a6212740848ff703ca2b3c4e18acd145615fc15c86f10d8e08942a2c525159507960848ff70a6215140f28b0b14962aa453d89df18f20c4c60445458b0629cc4e88a3d0cde2be20f2c58302123fdc24e85310a8a07945558a1d0cde26d20f2c58306261fac23481e48fd70e344f08a4d05721494584466f8b0e11a472945458b063fdc5068a53134e0ae4378855f1bb204cc7fe4109893a14c40848a91110e15144e48a67146219bc56c45458a8a17f41c68a17152626bc337c57f08d6395a2fec4a71d2e17f423585af0dc63c5a2fec52515ad0426298858302122e942fe8b031fae290c72b89d68bfb2e942538c590dc216bc543838b9bba2ada084c53114a23f5c2c18f0514ee11940848a1b1546395c4d9410988ca05041898a350fd616bc37086e70dbe1a1c34786c90cf635fc1cf83a5081610447ed836107160e1c1fa803f068a04242fe866e8fd7160c7f789d90fd6291457182b91fea1bc46e986c707da08942be859f160129462988a509fe7370c1384a51894e29442328ddd18b21b842d7888298b30fc4347869d08163dcc18681331fe529465288a5b140e26842c384670aaa0ae47b64a51894e0e342a98c591d2e14945424545941229444d18a69071a0ae42bf85449cd71b8436f86c91afe3f6a53bc58314ee26947358a0a9f97299c5288fcb14c93fee15282729fa737642464f6788b622527a0c45f11093c1608981d904ed28d62328f051b95272e51a82b91395377618984651bba172a795c287055d3bb615a8f2b0561398612e8fd28baf1b44730455f856a0ac412c8ffa844b3d9c2ae84e11e81025e2c68eed0b521b8437486870d921abc1d284c3012e089425685430abe16f470d85d6a0030fc41c684650626102c1cf86890d253bf62c68efd0b952a46548855b0aa62722548ca910aaa26ba7f9cff31b86142a7ffc3f1091936165558aeb15f236145854ffd87e236127fdcc530436007401883289ff3138c7a24fd79fae154c2aa89b29ee70fc47b94ff79fee154c2aa89b49fef2aa42ad89de9feb13a42738fe89d23119c234886c98130ae4748456f8ae615bc6044ff389d23e9a55ccab914553fc612e82de95d72be41f88ace957f103c5674ab988d62822538c8af10ea1194448472780461c9a52ecab914e2297455f4ab995723fc45754ab995722b3c2318a609fe311742348a6c9fdf023c0148fa695d729f422d8aea957f2afc22f8a6899232abc1658139025a0a5a252ce47094a)))) (q (q (ReplayFast.packedGroup 6 0x28041f544a5830604b2148c499012e14946ab84e5080a127468c8d5d1e0a01fc5d2826f1926058c157808f026604e409d8f6909721c9c2b78a5d025a0a842bc84e50932127c24e8f0b070a12941488894974b127c24e850b04ee2e940ab8d6f85160ac26aec4050555324e272826f0516058c2be82ad1925101624c849d080a054c0ae8d4d04e5355e1e08f0a9a9b0b9c1584d25817a3a9a202cd2503aa025c6928d191e16121c2728525080a352613782ee880b127c229816304e604e409d810b054604ac22685a50afa0c1c2024d3785f600ca69ac2fb1a4f0f041c94d259a3208fc24f80971e0a13946a4850b05f63c2a68cc49f1e0a058413b81d51e4d32ce66a8d13174234ac6318e4d1965324e2bd854a99230c1c1c94c8d853a0a640c4812c8adf15bc7d144a5890e3e8c64942918afa16bc370869d1f460a4464684a5147a28ac1f88c908adf29342b74d0f85723fc2502c5c31bbe2812674cb931a4a080468443cf81760f3a516c5911459334e12d81f4992f0f2c1a74c919f263daa646c27b090e325c64885bd1919325e6878d27173a334c36a8c96997f208c2ae88249927224c648ccdf1aae0b7469a4c8d99c234dc16e864e9903324c5c98d251a121b546674c7d9b1e043c1394c798ab608ca5b3c2f91f752d965b38b6519d2338a62ccfeb1fc53026087803297a7033c1a74b81887a10c42be4b6796ce2f4a56dc3c507d52a46433846710d90836129820c8d0701943414a3b8816172c1f78ada894b2a446e78e39148a129451d4b67840607f45b74ac1822a09e255ccac110c529362d18c6a912b22545264a3383aa08fa512ca25142a28cc2328a4c944b2ae42348467141928162c78a04912b2d9c51248939126227c25788948fc72e043f14bd399ee33a45c2467180ce19c25d2c05905fa0ca25b3ca45094e2932585c0fd0af92c260f18280944b28945228a331bba2852567c2c3159d2c062728eee95e307542854aeb97a63f62571c2c31b012b5e1668ea295932154428845b10ad2b0642a845d10ad2afe2c08baa957b223c22e889a94f729ec4474a6194c22242555c88f08d221ca442c469110929be418845d1065299e533846908ba29ba533ca6708c62af253ec317150d27361f889cc94f7226c22d887294c321d422d889c94bf3ba41574a5188a23aac2254a2d8b1e2bc2500c0bd01760b5a4f3c3d707d23d42348c5870d21089618c822493c3371c67749cd9fa61bc24e5ca7d04650f7e24c8096879f02fc25e4225862e296a0e1c3df079e034a04bc097044a22a424e81c29393118444b41c3812e08940e188a103ca222a4c2c4671115259e350838d19191e362cf857d03c313b40f0478b9f5e00ca2ecc1c71b15089611288ad0386161c11288370bb2207a384c4af13991c16257869e8d7316342ec41c3893a070a351c3f10d3f1b8436f869d1afe3c4424646918aa207344e545d989ba154474145cd8b0e17621f6cd1909f50afe7198f830e090896112849d03861a441f681e5057e22922a2c2b91cc10fd62a889ca87e71184384431b80b639f215fc2d908ce07942c381410aa21e344e585a9038e1b8450086c91e3a0fcc1fa8ee706320c6c2a2878b12760afc0e485cc8a8b073424f896687db119c0f283ed13ae290c2ac82b90f190fb623381e50b0e3fbc2a8869f0f1a272c2d481c70dc21b7c13b8a010d9235fc083811307da3f6c35c8a5f0a8a168c15c857d13aa13bc53d469f8aa2119c2c38a608d23223c0e184dd1392161c4188e83103118461c68f1689633b9464341c3812e089445a8ac9044a070c58589e10962071c6e18133093e2aac6c28a510c1912c65758277130a041c0e6849f15560c643068c81157d070e11286a30962070c41f44b1945a2b020e1c2251176089456486a315ae070c0e38dc302663dcc34f86b70c1a12c20e1c3f104ee041c0e181331ee61a7c348840f063212c624f8882838709dc0838271094e28b44f3814105620ad47d382c1059e37dc105815f03863cbc2a1855d113a213c45c88270b3e329c56781cd151212c43088c7c95af089445346f7880213b47ab46a39592089441f8225117608944f3858115ae0ae437b86a3114e3dcc09982b10582364412e882695b310047a34ad7844a218a4f3c5590aa2279a567c4a71ee638dc6ef4acd894e229a560cf3b05960a8c0af8ac10b463242564c22511212a2e64085ca94c3272c523c1c70b8928062338277020e27de7b885ae939315642a889c8939716a46c48f86934b117444a4981855609ca35cc4670b521b843478f35081a0fc44e58ef88b8b0aac138438786320c5c52942258b8a0e1c04b86b9130208944fb8ac8844b1ae41c3809713b6291c15c8b070aaa160c37886c7044a14ac58249818d720e1c04b8a011302127456449818d720e1c04b89db148e2c1c4c089a493ef0a9455b49a5857215542c18f0e8fc30b0c16f46b98d720e1c45646b9893e0e1c24e85c5106e16044d286b9054a09c40e38cbe8d73269444f86b9159a21ea35cc89f0b02154432886b90da219745158a8b13ee0e34161853716ce0b7c530821f0fc12b067d68298952b16441fb84af1e9e170a516c02d1fcd26de2578a94934b216c15c88368d1b3cc42e14387870e171615489a502ae09ca2a1c5431bf217121c3c097093e0e1c34689bb1142127443e89b713cb) (q (ReplayFast.packedGroup 6 0x2c4c066906081eb03d45db4011978e10ac5e7850d02ca09ec090860b0cee41941a28071001a004470b8255049e410c5e14e91976606245e1818b1d210db61de83bf07722f1c5e68bc906da3fba832c42b0685418e13d82c5819a0b140f950618e56417a07acb1301ea417e5dc905d84062efa07acb1301ba2f0c06681b91f722f1c5e78255077a03d45da81871d2117ce0df8089177903d607a808702ca03342f9505b84f607ca821d043177941662de8bce83db2f3c06880cd0b7a048e25e8bcc801f05d4031827d024638b47178627001e07b2091c0090016048a05ac089036e06cc7e18bb9040202d45894db9979e0ef41dc8bc717922f5c6dc420d8772083282bc237043e080c49950558bee195c13d8ec6a0a705a40b5826597660a4c5e142438486087c132505182562eca098c423085604c2827c00f03d141361ae84cd1795091e0b582470d613d2617e8f48a09701b47d68073177200d40dc803d00660bf45e2504982ea411e5e0828d176519160c5812c8c6f09245e7413182622eca162c1b904ed03a60748eb084cf0a345e041b58a7e090c04481b5043e18dc32285f1058a099a822c72b1771410e0df9041850e2f025d1c089174540fe1568bb4a07b05940b68169179a2ecc1e284cd086e12ea81dc1fd04022ee47118b12a073143c1de8e2b0c4e0cfc00980249f8f0e9c7e35037874e2f1281ac53b0ac906c612280650df617dc6f981b1036e1a9410e8bbd0aca0ab429d8fa68c5718ac5d950338c4a2f02818c203177140be0c4812f025610dc00d8bcb06ba366c5894625a05e2edc73a80ff176a05c45e182e714021892817c1670f2a2ed2748c5bd17992a4628782f3077a0d12538ca7115223a44816c46b111140ae3ff880508ce2032814c27104e6409e02b8118a04b20e4811c55b10f940862ab882ea03f10e4217857ca03b136c289501b9e9e20fa80cc5a3089d405e1df86b09bf3386c6fc80110679405615a8185055d404e26a8daca023156c368500f81ce0ec456d4cb1903e204c0cb87f29947156c1184c3f8aae2682468c2b9057623423dec4a70f7930e61fd8f56986f0fbc22e840c86730ce461c4541811a024411e448b871a154c2a0848a97cf16046584147987e2f9c0a38ca297cb0fdc2464bdf828e2f925a4cbdf186d2d0e5a48b42a01b024c048854e96f72dac29f8b7a833b05140ce500b883a0cb2804c5530da11d7e3af823a9d2702440498e92a00f09c413980571fe1401615e86d0a0070c6471046978cda1a5a734ce691da940061098f3a8aeb15d427c4ffd875e3b427fbc4db1ef52a1e2a88a869b8f16346e34ff588ce22aa7f9c5a105413fc6109821903b5293e2ca8a4e964b03ec5924fef8866368a78ecf1d1df539fe00e8e7e9fdb01440564feb949a00ca7f4c3131fcf155c67e4bf1830e2fc267fc1771c352d1e0308b468497093c125824319fd2d1e0318067168d2cfe0b78167167d39567d682031ca93f9624c813e9dfb119c77e4f8187ee3e025ebc4eb0a95050e0a4814317ad1d9e1de8766956b0f0c1a945bf894e35fc6ec8ab50b7d32962c186d097d3062c25e4bdd97ba051c0a18be897bb2f740a48ca4986f30dc5e34c3398662eea61ccbcb187205146224c3d986a05146204c379886051461b4c339866051461e4fad80763eb27f1c2010c513f66015832a9faf00dc04d4fd381ea04727e7c16b0b990bfe17f832a9cab39541314fcb8a2e15f27d6c20300e53eae1b381de9f3f00dc03a49f18b1a162c4f84f87813220fa7c2c01b005e0caa7c1c18b1b2d06fe0df825703e5129607f84a49ef3396c7b9c2a300ae09ca7b8ced7067e3dae00680130df53d9e2548857032e20027b1c189025d0afe23082be93ef0fbc22e89f69ea316242ae85be8c370aec30d4f4f906e119c4184a6f94de20fa7a0c3c10a91077616081dd05313cd636287069e63100c2284f27854609ca3eec1d50fb93c4615182709e1f15fc15d8f8494eb160453a4f0580d60ac407f8032842f085c10780969df3055409f4e5f80c2397a3b8c091011a08dc3b84ef38a3a12da76ec3bb1f813b6e048825701a53b561da82f706793ab61af839d1d592d4e260816d16a53b2607f8b249d8713942a546798d1e19e2753c0df00ed3a8e2758eee9d2f0e142a447bb80461eea741c73b1cdf12a43994e6b9b4e0292730c46719311a8e25386a29caf01b403585770539394e5b7850f171d3936799851282970aec0a54e218aa23e7a593c0d9164d2c5607c8b149c2f018c70b4e0b82d63b0a6fcc0631fc918a631485e11ba701cc00281e89b9f160476a4dc980b2372408c404b809601f2194c0590651371e77985aa9b13065c2624d85894e377a6aec1270539355e145857c942328442ae8a12945b161c5164d1987820faa148cd1914660a4269bc17f02c5347636584b88bfb168c2fe4ceb894e1a7a673c2b102fe3bb2635c59f18d5324e04780910569225644a8d529903024c69b4c038972042c5f8c18d0561088e5f88d1d181e088c6754bf197e2087c1138c0297e32fc41108ce6974b0f1425d48959ac216f46b1440583c62902148c29102a6101424c82b102fe03b40d646cb81761b2a148c4050932127c24e809709ca355c29282911e0a09c4139807f02ae043c24382b1056a02447b4889504f60b541f580b90ade29740968c80912b) (ReplayFast.packedGroup 6 0x4d4016817d04ae096c5de8bc3177e03a408f417d81620db209ac0af025f03d45e340b1805a02c412d904103e502c61628bbf0a1a2f0c5e78517016202bc5e383bd015e2f1c03d8bb3010e05bc07781211c5e10a45e5842b179a018c2fb86570be2183c70582c9026a2edc16c81411ce1047e0578bc700f62ecc043816f01de04847178429179610ac5e680630bee195c2f8860f1d4a39ec0a08e0b05b239c45db40b1815e2f1c5e783bd00f62ecc0b7808700c60484077802f005a004413d8bbf04d207cc0df85f10bf2034430786770a960e645e482f716520d147338bcc815f060c589812f0a1a047c03d8bb3024200bc12a8bbb04fa2f0c05880af02ee05bc5e68bb50796040c1568bbd177e06dc10081e91c12176c0be8078816309545dd8bbf024209a4058812f0a1a060c589820117462ef403d8bb3023e09f45e18bcf0362021c81f42558a3a04ba0c1c375003601fa058c18301622f0a0c1c12f023e09ec03d8bb304fa2eec0df8db8816302c458983b3025e008400880eb023b3d346dc40b1816204bc28e8427177502c612a80b101660ecc097850d00f62ecc09080ef005e01e41ab834d084604746d786290305095601783b301de02cc03d8bb30bb6180408e842306de0d320b8cbc31e9a2ef2097c02f02470f0c12a411f8786006c1b7811f00fe2c4a08fcbbf04d200bc1b7834f0a1a0d34090811f1b5e3f8c0c1411f80f62ecc0778423023d040671780e984f607da03dcbcf177e01ec5dd8bc1020200b41468f9703ed01ee81d826902e201ec06880ff176a021c090802f02462f341df812f162605cc5e380e90a1a0dd41a740e981d22edc03282690bee19245d18bbd04b21bcc5e1417384d2143c0d98e23177104be0b8806501fe2ed404381211c5a38ac2fb8dfb002205cc5e3850f004a1be4009827b068a108c097417382e203fc5da8087024201ec0688101005e05cc0bec3570de905ce2f78e5f0a1a00f40be4123805e048c1de8bc7088e3a42091c06504d205c403d80ff176a021c0808121005e17dc3248dfb02462f0c0b98b1301d21bcc5db417382e2019407f8bb5010e0484716807b01a200bc0088173178e143c81c86f906ba09ec72c8bca82e7111c1aa834d0a1a0d5c2f7412381a209645de81b7004a048c5e3417180f6034407f8bb50202048401780af02e6059c0b88bcd176e2f0c074825b179e2c4c5df8bbb0402048c5e3876706ba2f2c21b8be88247111c6d5835480f7009c01080110c4a034c817807b178e2f3c013802100221894069802f02460efc5e6844707ce3a2a091c0ff176a059c312807b178e00bc091850d04ab0dbc1a7412384aa2eec03280ff176a021c09080270042004431280d301aa17dc352812317922f3c0179035073101ee5e78667004e0084008862501a603547848bc304aa2eec03280ff176a021c09080ef0a1e0ef40768bb702ce01ec7b88ed70df6184c5e68013068a12bc09b4123979e0ee401380210022189406980d504aa2eec03280ff176a021c09080ef20c22f1c0918dbf202e2f32091cbcf0772009c01080110c4a034c06a8255177603fc5da812101de410c0915061979e09545dd850f0cce009c01080110c4a034c06a8f09178609545dd80ff176a048407783b520862f347b88167205f03b45db4f71810e1be47b8827b205d410e0328087202f05cc03d86131651199e12a86668c4b1894162d017058a2c4a80bc0e9176e03845df46259e122f0c80b8bc10512189280bc3c101fe2ed40438121076609545dd806500f6184c0778bc916520f145e64fcb8bda1be2784c0ff1e11095613382548a43147c290857c9f2f00440978eb18b3e3f2a1b6c02d03e9095601681f282430db4120802d03e60db45e7825502413a9e008812c9d230dbc7454dbd9f2e3eba4b2c2011d4d199e5dd85eda0762efa25bc03d05e60ef41ac850d067e19dc2f28bbf01be01d2128c0dd00e9093e7b48bba810303ac04041838a3a2eea0bec4b717890046008824f162500460088bbb00ca05940be8bc302fe06240c2818d176e2ecc5da8b4f179a0374043818304a22f1c30585ed1b5e1b5c21181df177e2f1412282010c8700f470745ed82fa2f0c0c68bcd030a05fc5db80dd0c162ed40438011177601940b285ed00f5182e1df8bce8bdb00441b6cbbb048a2efa128c17d178606145da8087031a2f340c48bb300222eec0b283bb08561a0c5df418386ae0de41b78bc5178e00f433385ec82fb2efc1b68bb302fa2edc06e8183176a021c0c58bcd00222eec10080111776094403281650de62f3c80b864286db00445dd836d084f08045df436d80222eec0b28c4d058b037c5df426981c2037c5db80e91625060612482688023004413382c48023093c8318010824341045e14011976600440b280cd1626060406e836d1796109c0908daf0bc201e4039835d00762f1c7dc8bb883032edc0bf8bc3030241645e6436d979e2c4c06e816506da418c30580010006385c1248bbe8c17004483180dd02ca182c039800912c9182e030801102ca03748318dbd1c1e2ed412a81851785109e5898011019a2f2c2138429179a2f1c0c38181176a2edc06e8fb920c636f401d8bb880230044127c0bb1d6103d61de8bce8023033458980111ec2417a008cbcf1d222f3c28e8bc7077a2c4c1278011179a06340c080f4849f))) (q (q (ReplayFast.packedGroup 6 0x2f0c0038bc71b46018c5df8269006a2eec1228423001e2ecc221830107861bd205ac007178e0c041e1806300de38c45898bbf006a2eec100826900223d345de836f1d223ca4286821f167202d45e28e09007a176c4b2835f179610ec7f78bb302ee2f32031c007178e018c5e783b9179201ee1b78f2880c700440038bc700de0ecc5df8035177609141348e31162608040318101023a2f0a031c007178e0094008812d088e182c5e64007804a004400380b300f5001e0128011000e09ec8288123000e018c5e18e3116262efc01a8bbb0402091409a82690b9200440bb8169179a2edc5e0904d1fa9001e01a8bbb026a38c45898bbf040209140f58e090bb618b433b812304d217241ae8bcb004a00440398007207a0d145db8423025a2ecc0bb8bcd078a133a091c025002201ee03d8e9d02fa0ed41dd8bc902462f320becbbf006a2eec122826902fa2f3a091c3c51c622c4c091835706b6413481b83ea82472efc01a8bbb048a38c4589820104d21d9c5e7407b979e38c45898bbf006a2eec5d98245040209a40088767077a05f41ae842308562f2c5e684cd1749018e0ba81ec806b048c12b8bbd179e2efc1348e31162600d41ab806317722f041b7837d06f22f1c5e58bc5096e01ea098c36f178d018e01d820300ee178c3248242806b048c12b8bbd179e2efc01a8bc70a3a39947598f29060a2f242a7853f00c617f43534063977a38c45898bb9046e080c0d84035806a018c6ca8bc880c7048c12b8bbd179e00d403183bd04b62f0c5df82691c622c4c0308131036a2ee2098c5090d4e3fec29c40359c622c4c5e2835b00c6048c12b8bbd177e00d43539057177100d67188b13178a0d6c01e806302462f3c1de8257177a022412d8bc3048203445df8035176e04c41018bb9178201ec2da84d71fc104c61348e311626412472f406382462f3c1de8257177a022412d8bc30482030c0368bbf04d238c4589850d0a36145c0f781311792087c5e2803d05e60d6c0318ecc843f2f5c7e34131979e2ef40448e3116260e1429f82f70a9e018c4b0835b178a04c45dc82370363087c49f4131804a3d22031c50d077a09a47188b1300c20094008820317723d245e2835b096e0cfc5e58e2b00c638b40ba8bb2824701b45df82691c622c4c03080111c3e2f240458123178e04c41da82f704062ee45e08bcf1ec23834395828d051e0924286851717862ecc2be81751c5a38ac19f83450dde0d5c1ae835b08462f345e58bc5209a16d420a412380da00441e180d300561474091413180da00441c28131179a0f1476d80d3177a2f3c29f854d0f0504c65df802500222f3c0d8824905ee0ed404582691c622c4c0308025002238b4715824f0dde04c41a2424f849209a47188b1300c23b4c2ed850d1ec23eb45dc41b1836205dc828424d84fa41420f6c27b20662eca0e0c1c103e904c68238130836f009475341b382da2eda0d8c17702f2099201acbbf049a082c044905301ba09ec0368061004a060c1018bb920aa06e41d981b3006a01d40d88bc500b606da01ac3b300da009401a803d178a06de6408ef317920ed45e341b38bb6194c76341b186ae0d6c1af860b178e2f2c5e6851d1e85060e5df90411786060c04782b68307414c13d8269004a3b1c32a86570bbe389482582951765048601d80d520ba01da08fc20104d2177c03c4101976605d4315407b877a2f2c124826906ba01ec5de808902022eec81d876682032f2c1ae8e0d0d4e2f0c1468bb3085205d46fc407b849209a403d8f6920762eea074c36f1e523acc182854881630d741af8bc71b322f12057c4e50a1501ee1ae8767049d018e5c0812c804b02bc5e380f5179e2efc0578bc702022eec28780e9179a018c0c1802500f62ecc0908021004e40ec08f81691d962eda031c02502022eec0578bc700f62ecc09082c5179e143c0078bc304b22efc5de903b167218b433b8f5f15222f246ca8bc4804b03a45e680af178e01ec5d98011084610a45e580250306034419b4025815e2f1c03d8bb308522f2c21180e9179a0084013802502d22edc76580d1099d00960808bbb015e2f1c0d88bc3004a09645df8bbd179e02240db850f20763f0a012c42300c601ec5d98101177606c45e180af178e10a45e58135004a2efc0d98201016100960808bbb004a2ed40908ba304a906c603d8bb3084604045dd827d03622f3a058c0b1177106c60d88101177602bc5e381210a1e3f2c031c0e9179a0084013801101162f241e48062836303a45e6801101a212f2080c1010362096c5e18025176a040c75881ec820303a45e681b104ae2ef40448121177e09a403d8bb304b62f0c0ba80d101de00b40088e67020106c60128bb5020600b40f981f50a2e3d120c1c021004e004406a860481d300b40c18bbb0362096c82d8183177606c412d807b176605dc0578bc7085600945da812101de03a4717808904ab0ab45de40e9805a03a428681f4836341645e14183977e2f3c134807b176605dc0578bc7085604840bec50f2076047a0b9c11f026b143c5e7411f9dae3dac1a240b187062c4a012c025179d018e1e780d2804b0b140578bc7077a02c45dd807b176605bc0438063024217dc6fd8bbf207605cc0128b13000a383a074c0af178e01ec5d980ef0042009c00880d501a60f141e08bcd169a2f22058c2c50162) (ReplayFast.packedGroup 6 0x130c35586ad0d6a1b8c6428f9c879f12a41aa43cb8b2e0cec26d81e30a250d560cb8354838b07c40e243998696167c1fd844a871f15fc5d5437589b6293a1b6c58109b6155c6d38f9c86ab1e7c7e8861a868311a47f4433f89c23e3a19ec16d1f9d08ce15e80991b0e08ca19bc5810b06298a198c55b20090bde299829085e70bcc231888485e7219c22e886885e31f8c3d588888593016480542c589c63d5a15bc45101f22942147c2190389070614d829d04b60702146c1bf055e0ad412d818505ad09a6152827084cf0aa4138426589b6047a12bc2a908f5095622c8c4e849f1c2c2e1424d88c230c2121c55114f9087e2c1833083d7317462d8c2f166e31146248c5083cf079c0f5896a83eb3ad41a641ef803a00b408c41ed817a3aa20f5c95903ce0c4c4af41e980b23a520f3c5c712b1077e1dd84c1084a0cf434b846c836f0dbc74441b586be2d4c71482508367018410082451c1d06c618c8a1e833f03f464541839e8e1e2a0c0cef715e105f60288d1e82f303ec0bd813e81cb0394053c051014d05d62ad855713a505ce551855b13b105c60b8817316b607fc65c4173840607f45ac4171996e2d5c1008cb482d700b400d81da809b013403f4135939613ea098c213047904be18483968247155c2a88aa08243154453a40f5822603d208fc319014904767b98f108237044c13b410184e23c540e98127006503d60e98276816b3fd444640b395be12a457a40b1816222bc4488459113902c605889a5111102c62338b7e80f721dc43d8467110501e66a784e10d8501de06681f480e72ebc5d885bd1739018e20f827680770af42ad80991a9500d61fb8704804b04ec15a823502c5004e1618d0e80230fbc18c840a801b0ae46e7400b83a6045c13b40098b062732003c0fb1df100160c28d3680070e447624001800218dc5df4001800e000c076800080072efc7188b13040200145dd4001800238c4003800b17922edc07a8bc7001a2ecc58980091776000c2ed86011c120f9c6d18f290846143482786d680170ee45e74003976e00245dd800d176638c45898007177e000407a8bc701aa01cc005836f00062f146cc81df0a1a108c7f18daf0dad00260048007017a41147188b13177e001c06a8fad0bc619245df8009000e03545e781810de60b645008bc2800b2efc0008e31162600148184009800209ec0048bbb001a2ecc0038e31162603b45db86d5177d002613d80b3001a2ecc00380d51c622c4c0028bb901da2edc5df8203002238940c18b4f0c92001c5df80ed176e1bcc1568bc2800b001c05e8fb9025d00060008005177600248208e31162637bc82f4009806a00040028bbb001200345d9800701aa38c458980611c1e000c01d8e17177209ec0094005800200345d98007001200940024035800e00345d9802582d240ba002cbbf0bda00345d9800701aa02fc7188b1300c21ac47168e0f0d06176c3138005084601e40f48357067614341a98bc680130224043903f177900065df80091c622c4c0008203040200d45dc81b91775000600380d51c622c4c0068bb3178605d40008c4d177500060048e311626000401d8bb9002706e400380bd03e500060068bb3178605d47188b1300c2001c06a80011c1d002e7188b13007a0092000c009178600345d98007017a0224000800b177a004c5dc81bb006a00942ed8e0900c61cac5dd406384fa079a01ac007017a38c4589820103e62eea012c00701aa38c40398b12802700240068bb3178638c4589820300262eec13e8772802717cc004c0091785004608d8dfd1f5900265df8011001209ec0068bb302ea001c0768bb70236182432b8ec6802309ec00380d51c622c4c03080ed176e382c5df400d836e00345e3843b17962efc01a8bbb048a38c45898201000e035400980110162188c2868628802738c45898bbf006a2eec08f8621002306dc0068bc7088e2f3421d8bcb177e001c06a80ed176e05b4260819f17820b6416e8bc305122802006cbbf006a2eec1228e31162608040db84230022176c3368e09001a04d40f480130681003600885db177e00d45dd8245036e108c7188b1306ba2f2c09a8437001a2f32008c025002204ac7188b13177e00d45dd8201036e108c00380d5017202dc01285a300c62f34220843717960d740908077177200f46d28f491789018e1228e311626080400383bb00c605b48174063800e03540b94035804a0044133812a801b0eec336800701aa38c45898061068a003407681b30d61003e17c834c800f001c5e38e3116262efc01a8bbb040209a408e850d1b322f1401e800f0dfa1a02007c07b000e2f1c1e1811d0a1a0d3c1788ab5001e2f245e7801100de040405a8f4d177a14fc031838f07363a240918bcd02da13545db4123888e13447e2411d801e2f245e78007178e0f0c008806f020202d47a68bbd0a7e00d45dd8063177e09147188b1304023a6c59c4101801e2f240458007178e0f0c031806f177e00d45dd82451c622c4c1008269002204745d1810102e104765df803517760914134800f1792022c7188b1300c2018c0038bc7040214346cc8643178904060318bbf006a2eec1228e3116260804134802500221be413d824c816b2f0c1e1801102ea05e40b58bb3179a2edc22384d1097501ee0038130801f001c5e3807b000e2f1c286836f016a)) (q (ReplayFast.packedGroup 6 0x29662aa855b14b129f60738d3c94eb0af44cd4a73858629b62358bf694d709743f04931857a0aec4984a5f819a0b3c52f4a6988d2222a531c42114c312542424a4f961604624f3c4e713cd0636239818d089d270e7b4854a831b06344e148ab9012065c4554a35832e132250fcd3d0475281630384e70add279e274878c939b12a46c4460b89ce182a4e5c3e107a2034a3c1c783112d269615c82bb11b5264e403887d013220e24c2ce45161925962ab8551156525864c288a892b3155c368493f8062007c0ed491987f61152468cae515e5221658a82968fc70a8c7888f7905311f3605d8fdc8f7f2ba473143e78a5e3d121eac3d507ce034a3dec2d305aa034a3ddc4a505611ede231881a8f1b045c3c6429f8f6e0a7c540447d88fa0ac23dbc29f0aa6295239ac5870e691e761658c73155d1bce09386f28467156c119478d822200ca3c1c45d11151df615884a505411dd607c829c8ee70aec652476388021c6a3a6c0fb02311d1e15c838e8e8703d4786813b08551cfe15e8dce8e77155c1c74735894e374225ec4bd094e12bc536473398e20a82397c5811ef51c9e75a86f48e470fec38d471f83de09da37ec13f1e5a05ac13b4017802e1bf2379c0170de51b5e00b86d68c4b005c31244bb802e12ea0c0c0170301040600b8100833f005c0cf41e1802e078238dc0170f19060e00b81828e2f005c70f4715802e3d22388c0171ded1c3600b8c7c8adf005c2b74683802e2b5a0e1c017038519c600b89e6879b005c1e64607802e363a2d6c0171b25034e00b80d287a7005c1e94033802e00ca297c0171af112ae18c886488fb129414d442b818e3bba213c8d111ce0af44c943ef863223da171c559187d0a7e2ab855114b102961448f6280d70c64035856b0ada1f3405242858be63bea13ec3851d89096e2c68678849b08641574225815a3a8402980ae83fb01440298276835b071c0838276835729a41128a8281b7031c2be40cb832e21b2063c0171ced01b618c8a088047005c0898c08804303e409640178042031c15480c7002e01b40118f8b0f75008e01180c7053e1cec3de806d818e323c00b80c7019601b423e8783018e11ec741406d818e11ec297806d0c0e342200bc0170e76031c254829e8197032c22b80c7053e128c1428e828197008406382a9002f09cc24a8016818f1c9c3a680c707c61cec2c584610846036a063c74d07c61cec06580c70e661cd425c828508e60794397419999e62ebc0ff8d1a81b739bc6e840c9823209da037c15d05dd0086393853700421c9c037806d0e9a0aac71c86df1afe03246f384a301b61ccc2d182850efa11dc291873b0e6a18dc3a140c980421d34064873f0e2e38e436f8d7f0dc21b2435a82c10ee61d0c15786a90e36084c3a381938aa23f6a06dc74d1c721b7c6bf8de7095e1cd2064c5330e4d02e60fe8b7680d7155c21340698aae136c73540218e4e0f8c035872f0e4e008423980da804301ac397849d00421d3439d8733049a1ba435784610b161c8c38a819700d23622035c0210e9a1c9c391806d00d602e406482c1052e0b0c38f40c98e76064c0648732832711dc3ba40c99c6a27da05cc0b900d601b414b82c11cae096c7d182bf0e6501a603781ab199601ac63a842b0e4601bc036806b00d206ac3b18c75199632ec5ae82bb0e22322205cc0c907de119c25f8723018e02e4037806d00d601a438681ad0e3e31d46658cbb16ba16342d6827d1cc21bac1dd81770cca1a0c17140c987de119c391819903261c7c2d686e10dbe1a3c6bf864b1c6a1c7c39383570e460324063806f00d210342b982d70f3e170425582c305022e2c12986711a710fbe2338c3107de1b843478e3508191dd63db82848043323c39180c9018e14dc16b80210a560b0c011806d0f7e3ce43ba40218a6e1e7200bc021002e126408c4255832e09523d5cff1055d1e2e71a8f7e8f0711f414f477380da01ac7f982aa8e5712a464c4705923e12bc48c46fd811e2f4230fc1490c3d1bee042808b17c10f261e48c9086870ef41a146f398ce1b5a377c089010a022c60046d78bfa3faa36ac3071e8d1b0e16182bb1be91ab66be857c8d570cec5a44697967e2d440b48b3c8d03084c11d46798afe38f2333ca57151e0c5c556460b8c16367232dcc5910e9195e06e80d717d5052e783814a826b0ae42ac825d039a04d232ac3191a2a047a22dc45b1b9619e41b0465389b63e72321c4a71bb918de2c784a70b8518b62c08a868c571ff42ab88068c530be464b4625806613cc7d244158aae105200cc0191fb117562ea8eba8c430b8471f8e388c27049c082460b992e319a302c6050c411826161865a8c0b387425b421f994a1aac2c1831308ca087c26481491f3118066bf8f588bef22a42a888ac888f111c456419d82ce06722f9c5571d090cfe2c7833e836b00f40da45ef8b12407211ac2351bc117b6265900e8b93035c7cf437f884a3b72072c15b01c905e61bf8fa082a305440bc45c781ce3ff22cbc551157d150e1e48c028a7f379c50245138aa2150a26bc551143d133e2ab8a34841b019410642f385e6298225eca6b095229ca25dc0571bc5067606c819c896f05bc7e9446d84423f5a0c3c18701f6055c09f425b8af20a720fcc25b03f1111e64d8860884f0c642338f1c882b15fc2e78f6d0d6e15ac7ce43f788d6) (ReplayFast.packedGroup 6 0x2e245a58b8317622eb40b4820c979b0bb416681d303aa0bb416782d91796272c3af832717712f2e1d88d1e979321cc3fd882d10ea2d3615e8b4c978f0ea468c4bb3976a3a42380cd29048a1c0401b8bb2978b03647014b7787520e5a323c64716ed287e11d83b1143d1c0606f82010e012f0e6918d2106b62e125e0ccf906b633ea5dfc88f116622942678880977b00bc00f8118977709dc7d380590e992ee619c8cb30ff61ffc18987fc976f34a410086479a260d6c68b41a7817a03340d3462781be091413186470bbe189c6e941f58a323ad406281f4976b146475a4b7b96f62dd213cc05900b609e25d9c03d18392eae22b835f06ba34a41018cec974722bc22f889c97273e84026827897171e341394b7f92de0e344bf4b5196a234fa121c58104852d6e138827300ae06ba5a8cb9306b6350a4efc31713be306a5a7c6330411116e19d845a88c7118c44b4a2b943a0c645154ac188d613246e68d7a88ff11fc684440f8d6a1a3c27c8571081d117622e8284917b11842548fcc80db0c540364847867a3c92422c17d047d210610886b9856a4054796461b839e09da12dc25b109a096c45e861b111e2aac23383e31159186e12d849d092a2184405858d0b561bac33284470c350d2e15d8b4e84b722f412d8ac10696212c42384690d710d2e12d88410696096c56088470b0e3b6418c849f10892b0612d8841093621142a9849d0fee29ae15d838e8d7314cc421434b8fee0aec2cb425b917a16341a5825b16a21ae447a8ac10b1a16ac37088f50afe3d3c8048a6a96a30d2c1ef46b984b622f4578834b1056155471c86e10dbe1b246bf8fdb10be204c29486b910b91fe62d3853305e5096e1a5849d0ff223d424d825b167f15542a9882e8ff312741a5858d10561fe4560c5550cf10d2e2d38ab706962b0445e8b5b16fe2e2c5a883dd167d2e2e2c685ab0dc21ad440387ff09ba047c24b87fc96ff22f4560834b16b6163442a885d1db20c6424b885296b7169c81589610aa2216c5a8c2bb04b5216e42a846710b50d2e24a834a8bef154433c434b8b4e2adc560858d117a115c5a88b7f06962d6c15d825b0aa2327c2fb4b5b900a11ac3fd434b8b1a126c59f8b5b09362cfc2c685ab0dbe35fc37086c9100e3b64186834b1fb620225bfc9c90aa22d5c5adc2bb0cf12d5e402846110012d4622b885b10ba11ac230885110ae15442c685ab1db21b8436f830d0d9235fc1a58fdb10bd2d3e1618dc6967f15445a74ac1893216342d388bd093a2adc4b0855109ba291c6c54ab783aa171245ec8bd109a22f42d382ab0b1a16a4370868f167e12542d382ab117a2b042c685a90dc21a3c55b8b3f911e09cc0838f7f11492b06155844703522cfa45ec8bd10822b0441482b9169b15547ad4ac1917a21042d382ab15821fdc15d8b4d1f92212a5a6c5511eb52b0645e85a705562b0417b884a958316bc370855109ba0fb40e38ac1093e211c2f9884496730f641484a0389c630e24d2cfa104ed22f62d382ab134a2ce47e48a03117929ae1ee882e9407125450148bd969a169c15589a516723f2445e858d0b520aec37586650dd21abc5a88a6b146a20da5a8c58d0b521bac3328cb10c3522f659c8b4d0b4e0aac4d28fc90b1a16a43758665117a004c3fa48bd8b1a16a4375866519623d5445e4b4d8b4e0aac4d28b391f922d4219fc1e3067d280e501827104e62d347d34b518b1a1fe441585551ed92d360ec874c967326942d382910a6626962c685a7167216a4370868f0556269424a8b4c969f154c43e4b4d84e6041c5a6888a934b2ce44d285a7055606a45798b3f999e09cc20d8b3e967b37bc0df82ae934b0f7c59c8b3d093a26925a6cf7f11412cfe1be8486934b03d42d382ab192617140e78ad704e6043c083858d0b521b843478b3f08021c6c5a68f7f134a2bea5a6c9a515a12cfe1398107111630dc44b4b3d90ba2ce62d3858d0b521b8435a8a471a612ca650b838d1451235615d82b911a92c4e2aa900483033e540058180960f035c5834125804e0492305c4e30c151d0e649874280d7119c035446d81ae11b237dc0870df52c360308e0e8363155c0d841b381be06ca03cc55d00f12c1e0218eac848f0384123476781be3952386c2530ecd0ace1598f0483033ddc0c044df8e1a09c2188c31109be13e257ac4470aa22bce4038ca910b92bc642a846910a1267e47a87f98ff20af441548f585720aec3fa48eb932e0af447548d391a623a415e899491a70ae415d88d291bf237c4cf82bd11e9237e15c82bb11bd2ba6231889a95cf0c5c18a887695cb169c62c849505e52b766be8eec86970d2c2cf83fb056e3c4a55cc2b9157129d640382bd107127264e488a89407074438f49a58aba2b8a1ccc4730731267642582c310b924c62398f1285af0abc80a82d691a32b7446848f38b4e0aaa107c2b1055e04e410b80d2827b2a945834125855e0ac4107813d01a504162018125027a04120a1cc3302862f7c65040b38166129c57348f1934a29d447848bf926222fc15c88bc91bb267446e82b911e5267615d82bd133927e6501846713f10326018802f003e076c0644adf804609da56bc02304e52afe7d48844950f09c45438272951f033410d8a82950f05ac8134a83859e0aba540c1971c81296638186c71fb5287e50f8238935729644d085531355))))) (q (q (q (ReplayFast.packedGroup 6 0x1f6c1048bc104a626f445c88bb1106229c1c6807884a738e42e6864f0dbe0efc124864b19fe09fa104c84d040224e410481e30afe08cc43f424b85fe32fc32741778dde094c0bb8b7916ea2dac5a08b5916da0edc125833482ef2d1c0bb82099172078c426417796fa1bbc71c85cd0c9e1b9c1df86330cf608241b283630fbe143c54886751c561a94716856502ee2d0a129c2ff04a62c6c5bd8b2d16b2052446642ff931226f44c38b7f1dfd094e71c864f0dce19ec1b1850f12fa1cd44c14143894201bc15485390b3e07fc6498143028f3e1473f8714828701bc15181ff05520bb46f785390b3e04341378c390a2a1b2c0a1801b1bee365c48c414387f614e461c851509b2167c6d28ebd05fe115c17682c10a1a071c21181db179608ec15686fb0ec60a7c3b3814316922c643dd8201028e037443a80650b9a193c19e83bb0686094c2e847bb92ba258c39a895a8ecf23ec1f688fe8ec71f6c313cb4916320d6c5ee80010c4e051461a42ff884215f402d82fe821b0434250469798d61d8c019460b9e523c2a086c06f07f607fc30584e50afa07540ec80ad0546171c13782a9084614247a08f1308ae407c21e869681e303c408646978d4e36b417687bb055a1a5c436886b0e6a21d2380c93317c2156c4ab46978e021f6c0a18b490d2e08041ad8bdd18ad1a5e34b8b170ecd1f6e402880d0e6a200a3b3cb2f00022cb459d8b3116660ef4548867716891c0640788170fe6209c2ad82bd1eb5189e620835b1885182e03785c7055214e22e3c4eb1871146e28d82ec834306845a641ff83fe171c26a82ec8b8f07fc28dc2cd059e19c20ffc1ff04ed0cb6017832c83ff2dc417681ff09d3324c16682cf139507fe13b81ff083336d46d64267904e11ac40f41ff85521f6c1768e5105520a8c03782d903fe29c438f8dc903e602e420c8051015a0874274826703cd13a65d08d131a5633bc122876688330aa45388dc91ca201bc16c824d04cf182c285424d817214e40f3850d1742344c69589e10c4d07fe08b8f9500de0fec64982a90e3614e420f84e880df020403741f5849a025a064cf2f113901be03780c903fe07d2106c49d093e0c9a0ffc2a90a62127c1398115064d07d603780c9093a127c148832680df032424e8499090201bc0648531052101be0fa827303ea01bc06441f5855214e415180c903fe2ecc0fa41ff893a127c5e641f5819212640fa849d05e20a8c59e8647093212cc16c8701046a056415a41f584ee099c78880c902c208fc0838539093a1264178849f012e2f5c0df80b903ce278410640c9810203220f9cb69034e07ca064cb5119260aa406481f504de106453081fe8a33126c195441983a214240ec8a6283ff2d440fa826f055203240ff8495093610647c285c70d962e0c09f8339100a146440641ff96a20aa429c8b5103ea09bc15482a3019212542428fbd084215e42bd81ff1bda06e45e74519917a20020ffce910a4507d60fa8063019107d65a882a9019229840648c9309d203240fa8b51055209dc08b8f951926106c5d681fe89d313a45e341ff8936125429c84b3097a09dc6798baf022e105c05681e1185215f46b980d70a36146468d8d6b03fe1c320fac0c900c607d25e7cb4d16d107d65a882a9019229840648277083607d25b8c1511a9907d60fa84e9003a2dc45d6cbcb047d13a6274850a96e307d40648b5104ee0aa420b853909de007424d80ad05b212542be84b30a3614645d641f596a20aa406481f514c3125432d41f596a20aa40648c93179e07d411f8a611d0e10820facb51055203246498bc70a722f3c7ca82d916e21214210849b022e02b40fa81e10afa12cc28d8bac978f142c2738bc697c324cc4b188c117bf0af41c74bcf87fa2f1e3c6827694c714bc5314bb9955e0b2c5d1c4a5052d2dde0c1853896e706fc7614b71892a0322595c6cb169a0bba32dcb2b0cb51ede3db882696a3032417782eb092a05fc6ff4b2b98b22e8a547cb2b16a11ab65b9835916e1032604080c9151e1ab45bb4a8f81922a3c38f82ef05da0aa424182f31e222da405c8c930f7609dc12c82f30906041c743823f059e08344e58dc9015e079c4f04a8f81922a3c5dc86ad855203b426a86ad178e3c2c29c4bb996ee2a3e06482ef0552120c13782f305da383416c87bb151e07642848f0b055a2f2c1d48bb8951f1eec17984830a7208d476283a9064e0ab45dc47bb97ae3b0c29c46ad978e3b12052c0a50f75024e2a5854d0126031a064c6ad134a1ab438f8bcf01922a3c5a64b699e960bb24f8c059149d24e641d81e31051032617782a909060bcc5e786ad0e3e3c441768f4b019209dc5dd82cd020e3a1c6298223041a02e66168b8901722da2106c941127227dc49b40c98d5a3c4438f82ed1e960bbc05282a909060bcc6498bcf05b214e4286827717763e9c54782cd01923a1c15689cb0446083443a89a1135227c44d14bd180b20cb25e7c6ad047e3a1c13b46ad809a1ab25e6c2f310ea21bc433886513e327c41424bad8c8e1c064498701175d1ab63568b8389aa03b45a68db507d605ec6a686e496ef0bac0bf8b4d89aa37fa5a5c86f10ce2194267886a909b213c42687f7169a20a2356c2ef1a920aa4649848305e60bb47068bcd1b86297c7938b4b0a72169428286ac9697149437e420d9d162ddc323870116c6) (q (ReplayFast.packedGroup 6 0x9dc0838253133e038c35c820b10c206c459484b11c7106c618c81b10ada3b622c5c6ff04ee169c057858b07f63e5408b8c9316ed162e41785b904a601b45788cfd06ca038c2c38ed9146111762c5845c9197078450f8238905f0e3c39d85511102156439d80e3105d231607188d28dff094c2d385c4832b15fc36182c31b22063c0ca89bd0dfe09241df8f88882b11ac20a48ad862a2992255cae709551eae0ea87aa8b2b136c2ca428f89e60a3a0e2c4ef038906060ea8180831b0fec0c645758b0215d20a5c2bb0295175623385d49137129c4d9470f87f61c3a3bcc4f9062a1de44804763915a118444d4733821e09da129c7631de21ccc129476391921284129856b847e058413b45438ad619e2129cf1104a501ee2d3807a84a701bc2968252881b0c642804253881a02bc1298ef113e2203c15e87f284a72324206806f19263e542d38ef104ee045c1298e390dc21ad42c380af0ec6107c20d895b0a862314354873f039a24a44918d8b094e15c434f48c5907638e436f8d7f0dc21b243718fdb106e20d441e8f17018e3a5a3b1c0af0b4e12744ad827704a6107c20d85430abf29d41c74543822e26ec10c8417018e1e342d283470abe150c226440d9192161c206881f127202bc465896b1c721b84649857f126a40143b188c4926b24d41428936919702bc4b58e390dc2324c2bf893d200a232c3b1c76304ed10364648587081a09dc649876380de0b3c0d1440d9c721b8405785a704ee041c206902b12c21cfc80d440d9c721b8435a80af13f2103420c8763034e1aa4418440d9c721b84347840d0be615c452f8d8b039a20ba52fc0af06c527e61b18a750ec50b3e16782cd859a0f524b5c9f912d50d8e812836320411e1e09381c086770cec61042979e762abc7b4829682bf0b2c79d815f0f0d0a5e6388296943f08441f349bd8afe161c36d40af8b4e0bdc05748058a663722057c0af100a0ec61d8823e900b02bc399c84504ed1c4639982b0815f02bc2d382f6815f287c3888277137a02bc40249bd84e209dc0f789bd177529567b48f2a937b01644de874d1add1c460318277022e04442858c930e21287e2d388fb0b89172e23485ca93f3155c2ac893493e3161c71c86790dc225ac6e78557126925ae49e855b12d52796296806e93c3114c7624417882e036a3b8c2fd12ad088e04680b904461dc22a7ccb10a9d270608c8b5b01fa07024dec4e513e202ba466c8cd107d26a6453838d110525f60a4897c92df3ca42a649419afa31c422748cf919e25bc04c894093130aec696497d8a1e20224aecfa70a9235f24adc2b5202a1bf24abcda51d6d24e6233881892672b2c1428aa691930f8c03747638ec63d6a2cac59503c6393435447638ec619e2462c8cb1192231403588c2923302f412c8a1e9213073417348fb8a6601ba47cc6a704e101a618c806891d709c40e78b8a919b20dc2308832912f26cc14289c0910b045c39146ab900e22c43558896909b084c35c41ab878e06aa402c1ef0b0900065ee8c3d00011f7e2a5854d09e20e4a3edc2770f773c340aa81308f332fbc6078b2317f22f546248c1886430c843c6478797460ac23bcc313062e24222b5c56b05cd1d9e1f88aba8ec716242c689f88e1b155c2dd46ef8aae15644da46838ab6173a33ac5570ab220ba2f6c1751539174622b844d05e5167e2c08ff68b0b3e9c2a48f2c8a9f2d8c6638ce11982336c66a87df06b61c322a4c0cd0436405208fc3191906047a0c4c7951dda0624158418797e2061c776451b9e521522176c2ed10190fbe47c83ef11f512ae43384ab10dd14565de8bd08497146c28a824a8a3735445cc835d1aa514561af8359173513a654f8e1115390ba65ae82e9199103460688c9c887b1004713430b8af215dc1854419887a155c2ac89ae85c70b8c52a855b13510f1e1e3841915a510f64e2855b151910d63cc87790f0d1066189831715610f1e18a831715250d9646a88ea86c7156481143438b02279217fc831106e3cbc41942ed915e065c43142e986b6332a065c0cb10a10b9e2c08cbc84a71e5470082b0849b22ac42f424b973a0d6c6aa420d878e153a104c88505d107fe80686d6834f244415e89c680df020403741a19d6a114203cc271039e2b5a037c06f00f20bbc0ae827280f301e403781a105dd04366a3810c80f3069c649806f07c201e417541b78b3e078429141a780de2caa038c86b094e21b2037c071093e01ba0d1c157056101be038806f05520a42037c071041a0aa4038806f093a311a037c071093201c464982a9054601bc0d381a305da3a2456d8c77089a39d4016801b0d2e14e20d3c2e7034e01c415485391d8a07fc28e81b701ce082413781630ebe025a104c071093a0aa453882d9049907fe76282e700e20a8c03781ff04de37bc6538c6718ee1e542f6816283ff01c413b8e8703e708fc04b41a785520a8c03783c1192214e42cf839308a600bc5284177857a026463c407182ee01c424b8db5034e0f8400b8d4c82ef0bb4274807080f30f44341407180e2135403c41439b86297c37e410d89d61a5a056c35f163101e628d8071883212840ff814303aa076405685090a0a0744086826f038e324c15482a300de108c1fd8f1308ae407c17681f3187215f41608dc10b0a10d421e8ebd0616181c0778bc90dde05dc1258071109a) (ReplayFast.packedGroup 6 0x1a443242e380de126c1718495097a1e9c4af88c11286252465885810d8508de0df8236865b006c19647b58c720e4a3d5c5810b0625c2024c049047d1e9e41688430a8a21423d2c06f0a620aaa3cecc15163e0d6c6094795877e0ef46a2478780363a5236ec6dd05dd1dd668283bb1a151cae139805703a21cac2b7433b92c6261c4bb88cf0f6e0cea119c25d046503362ce802104e604440668270838b08440e2445b92aa253422d894e8ebb3da466982ae8e5715ec273872a8be7129c2f9472b8b461e1c01946ff9b4a106236acf211bb63dfa346c5a31ab9175e2ae85550bad087e2ad821e8ceb163c346466780b600ca319c11111090c362d0830c8c4b16044ac4297859601de14b85a10f39008603b82730042073c13846138b1e16444ba40778c2601dc13a812d82d603366468deb1ec20a6c066812c8c2709c41398113021e396c64643f590aa0fd442c83171515130e2648f67098501de0f780218042334c3ba8c8c80430a6c14c80770041180640b83191031057e6d885a302bd131e6d482e709b6131a2f7c639072d170e51685c28bb315742eb45618b0201a2288c1270c4913a624d832b0841131e27b8667063222b220ccf6504710fd641588130d52217a186cdd701f2323216bc4030c250a162008032834f1b5476241018b4609c40e78273177a2d6c0808deb053902d624f819080f701bc1f18191093a069c037814304a6071c03d85571c2214b405a41a783221274037814304a6071c16b852d0b0e16a437086b50d3a0a141868f75034d0c362ac84f70832225c0f286ee850b13dc27d8f3709b215c4499819509d20a1456142d78286094c0e3858707ea0b5c2ab81230e6a2aa216bc14300de094c0e3858707ea38e437086b51e6e0c32167c79505610afe2ac890884c3038c1f785d8832306441ec80f68323064412d826117ae064412d85a709ee0aac803426189ee169c29c420784260b5a0cace971f25064607b814387b201ba07bc6010322096c0c681c70b0e131c0c8825b0c023a8c2dc8e390dce18cc0c684f70286064412d86010e56193c59a83bf043a071c0ca84ad01ee09844a587a50f4e27a451081e30ac6081470a820684c3065c31040f7966a12b415f8e390dbe192c37386330c9e0efc0c681c711c21d74461890b11d235d40f185631612098413f80f71c35065671c86df0c961b9c3628633031a13dc0a1819104b61804395864f166a0efc0e381950f9225a448389f3154e28746ba81e30ac6371c58482610bde09fc0c780f71d7d0646167818d038e06442dc8e1109ee18040e981cf028606542c38e391b161ba426c84dd0d5e1f4c5548ab30d2e2a6425484610985131e1f78d8a832306340e3854305b2180410e84f7031a071c0a181950aa20b3c4b685870fa21f3c55489f5121a27942d589650dce1ba40f184db0c661b143578511040a081c2b0856301be384c2568191098d0b3e3008f7500de06340e982cf0f55180627b818d038e050c30088d30cea150a300c4f713ca050c3008363071d18060c681c70b72384437f4143828618040a1818d038e155c7088e390dc21ad428083150a86237429684268be712a448b4143828617cc0c6806f0aae071c2c38e11008a1374186c52d116d069e1678eea8287069c0a1818c834f06340e3806f0aae06542bf85871c720e3c70880450dc215c435a8501061a0c640d3852d12b6401c137893101661a7c491833113a9069e037852d034d06560ca88c90f69172e18b85ca8f6b0f8c12d85a70ef33a8c29c472b83a60b043d54195919206541b188d3071d1bfe4dc82bd1215065646481950c03096c2f9c18d038e161c2c5c04507df13647774195892a23242ab818d038e38440ca852d11ba1cea0cac557031a071c708825b0a7638e437086b50a020c6418a806d07de1ed446a87b9032a27ba2b6c273200e1ae21a0c6010d6506360d880af031a21f20d8c34103620634057838f0576201a1a0c341031a02bc2a988b286830d0412980af031a038c258c8f1071d0d062ad818d015e038c41c41b184a602bc42e818d84a620bc0c681b110a60aec4818e39006a24120d8c82f04a606346498277118a16e40d882bb121a38e437086df0d9235fc7ed890b0682063441782530b7223140d882bb121a38e437086c90dbe35fc7ed890b0d6a137405787790a5a23da0d8c2771926288c71c86e10dbe1b246bf8fdb144206c450b83419f2a22120d8c5871db20c5c2968a06831b094c37f882f031a12c40d88f9504ee045c1a0899f19260aec2dc8e390dc21b7c3648d7f092a15b47ed858b006a22f448f458b9196246a2b6cb570b0e247449584470e5506c641781b10963094c37f882f031a0d042b688610962267c6498277022e3e542dc8e390dc21b7c3648d7f1fb6162c01a88bd1479162e4658a38868320bc12980e3133d063637f827704e20d041fd8f95022e324c0c18a550b1612542d1818c8b171bfc2d3834119263e5413b811707f6060c0578538868320bc2c581b1857609dc08385b904a6267c0718341101606c471c86e10dbe1b246bf8fdb0a5a24421a0c34103621ffa1a0c913068223f22c5c6ff0b4609c413b858b0ada17cc7ca8c93110a29540c6c7111ca206322f9c56d0b1620bc2dc825310b6267c2d780e30dc21b7c43086c90be635fc7ed852d145d15b624a84b1905e))) (q (q (ReplayFast.packedGroup 6 0x2d542ef837d02e23e441b480b700ae063c63f81b7084610bc21c83351b4a03bc75a8032836f3a445da8ab4831f02fc05d843b1d3105c62e48b6e82d3027c6818cf7049203ac5b7806101ce2fd401b808501da32ec06a835f04a2176c0b48d0b077e05b4358416981aa03ac0738bf501da32ec04f8d0316de00dc1af82510bba17a42ef806119ee02fc07f8cab028a059c583809d16aa341c1cd83bd07923414180814786de1bd207fc5dd0bd2176c67b824901d62dbc03080e717ea02140768cbb01aa03fc12386b11a0205a463f8ec9028211b41568cf481ff02ec05e80b7077a0ee46828d0708a6070c6db409f99ee09240758b6f00c2039c5fa8037010a03b465d80d5028e34141de809f1a120d7412885db0bba178c35885e90c9205b40b381691a1632ac63f80ff19c639b4113818f16ca098a07fc0ff016e3aac25285a302e21c5204fc1471a0a0ef467b824901d62dbc03080e717ea02140768cbb01aa0ddc0db83670be217a41b4805b006e1424164893f043a027c593839b1896107421f4369810a2dbc01b8b6516190d9e0768cbb02da342c26687cc836f03b465d81b702da05a4685843718fd06de0a38d05077a33dc12480eb16de01840738bf5006e021406a85f10bd22c341bb80eb16de039c5fa803701da32ec06a80b716ca142402d82c9005e24fc0db821d0a72026c5938c4b07c211d40a08dc885930cac164839b0bf6312a0a3ccf7049203ac5b780e717ea00dc04280ed1976035405f80b706ce0be47d58db30846051c1b4843b085e342c63f83bf02da2c3419a8b6501de369433341479f560d9c05f82f91b6633dc12480eb16de039c5fa8037010a03b465d84c11d1e31fc0a383b9098f3654683414782d2108c17c80d5016e2c3419a8b6501de051c33344c181d62dbc0768cbb1a1233dc124806101ce2fd404280d50176342c26083bf02da38140a08145128232aa1e8c2cb05d5083e64983d107c21ef410744bd8a622ce2247c539052228cc0538f1884130b2c79d848f0b463c9c1518f690411123e79d82cb05463da414c445b87f6144480c425784ae01ba224c0dd1c09111625183b71ae111062bf85331c7226ac71d443f8a120c9a19dc417012d02e605c833a882f3cec10c8c93087e1d741518417200d10fe27585a12002324c16582a30fc615f42d6847c80ef0b2c1518076882f13941518f110ade2ee21fac1d5015d0f2e1528068868729543be43378aa6353a171c4cb1a390b3e1098cd6853f01bc155425593b6065c4cd423985723c0a11bc055047d07be03d825a80a7136c173403f893207bc01f830f00a6015c0488217046e0ac400283d4846f00fc24c8217012204e41ea41ef8a6600fe01f8499012e127c1488539127e058e2758ec51e820e4a01fc531061e058c24c805700363fec24f82730a563a2456d86cb007e04ac0f74163861e015c7fd8053003e02f41f480ed1dd2058c803852b055a3acc01f82cf1b6e07be2da844c83d70e1424741e7847608e42a683ab14f906662c18650832b160480841859032119c40f4171888211246d24147888a10fc6d240198032051a0a5c6e10d3a0652052c53700d301bc155852b007f324c01f849d007e01a424c848080d3052c01f849f0f4a0c9c026806909322ad4178819911262ebc6b0835b1ad501a60a5803f0f4a127c0e3849905e22d2a01fc06f055616d40a5806f05561e9401f849b02e2052c137803f00de126c21084950d962b7201fc14b0f4a01bc155803f00b616cc74a403f8296013435387a500de00fc0d482f100d22ad432381f719622bcc5db8ba117522ec418b850f111901a643687fb10ce210c42888690586095201fc0a5029609bc02686a7038e01bc3d284bf092e2ad403483e907ae29f426a81e7007e034c7f286fd1232049201fc1e702ca0614125803f133e0d8c0f5879913262afc16183f483d72b2416184c7109500fe125821d0d0200fc56481ef05860aec3fb403f83d61e6401f861f03ef335466d835b16c507be5648a7b0586292c42541e78c4e1aac3ff88010c56277a034c06f0f4a125c3fd8851057601a20dfc4970f6905c67c28e7f0b661c520a5c14b093a09dc0a5806f093605c436587a5108a1bf47764171892a052e037814b093e05c4365827702ae3bb20ccc7cd15b505c624c814b84ee1e940378fa10a2a2ef40f7835103ee052c0d482f109023a1c05c854e829701bc15585b500de0aac0a587a50a2a066424b8fed03de07dc5de83511f4216cc1eb90131b3e15f426c81bf02e222fc0f3896b08b60b0c397894682e302e40b88ac917560b741618abf163906fe0df88bf03ce25ac3d586131b1a1cbc4bd84af12e506fe05c8ac90686267c1b18d910de2097435f883b106620a41e5883883330ec4422414b84ee052c0df8fa1053e12640b082f1090212cc25e82370332205214fc14b037e01bc15587a50b661c7c5de8d9f0afa038c27a414b84ee06fc03782ab093a126c08b82390416041c3d28495097a3e542d98417053e0b8c16082b1026621bc3fd886d10a216040a542e3866e21bc3fd82e310d90cde5078a131422144a171c581131106fe03782ab0b6a0b8c77889a5102a0cdc17880b9037e07e4157433789320b8e037882d0f4a0b8c19b81a905e212cc25e8cdf19e632c40e68af2866f125c037842700d30cdc437886710e2) (ReplayFast.packedGroup 6 0xc1428540178a6601bc299829107ae0fa40f681a5002e05fc158403b892e00ec0ec807f007614c4299852501d213947a08353015e142c4e1804f00aa0c9417b82f3090602e203fc03b03ae139411b850a807714cc03f85330a620464096849900de149438084e51e82109c76180e906a608947b48137015e071c71c86e10c7620b4037857f041621942ad803b045e097447341379172296c4d688ff142a026412e8c0b1822143c5f9412d8a62149429983e9091d0466298853301d219f4299852501d213947a08353092a3c2c1f484cb02321394298852501d23d0474987bd0b4a06fa08ccd350a6214cc179807281ff220c7c3880c81e7097464440e98932139424a88fb01d209dc402850a81d3074474984e503b21a5c2b78533023203cc15882b504b203a2079c53302321394749856f03b2125424c8c7101fe11342298f0a81d303cc26980e90899046674984e50ade01bc2988187130103fe3a68e8d04e503e610a8f5281df1f7c0688eea81d73ad42254073849601cc44a835b1ad616f46b640e58a323ae206fce53172d037647c80288093013402440d785460f4206ac2a70b3a01bc788852b04ae14d409640a78a6e01ba04fc4db057d027624b84990319023e013802d0de500a6014827280fb0e74238404380c237c4128402980863414014802f01fa01461e1814680530144014849500eb046402b8270808700a424a804307ba00a2021c09f00a2029c5fa833300e2342401484bf008631fc214807d0eea134465d8075164a32aa03ac6050339010e0388d0900ea340c1ac8051005210245b785c90bb619b41bf8d0b09a2062c7648cbb01aa010a03ec09f00a2029c5fa80711a1201d46818359005212fc2148e9f0ce619dc34c85e508de17240c68e2316dd01d603e8d0500ea131a03ec029092e107c17c836b065101d604f814500a2027c7fe8bf500e234240148169084a132c685407189a600a2028c4990051010e6558457008600a425f835f00a22c1c2e4839b1a0e17841e08623033a32ec2688e79162a168c6488453089501462e480d71c9100a6028814100520d5c7438bf507022dbc67b86ed043a089c1108ce3007e33d2028c051013e01c41d580a680e3027c0a28bf5010a01f4681802906ae01842e480d70bb6177c336837d06de3424682837f1a1633dc6868249077a38b47e0816500e9014601480ff013e023c3698b6f1a0e00a41ab836f1a0a01445fa80df0846109468583c5031612d2028cd0700520dbc68283b500fa340c04f808f0da62dbc01e806101160d5c04680510282056c0aa8cbb1956037412881b502ce176c68586b1078a062c12080d280a3014403881af011f341c03e8d0300520d5c63f837d06de0e046848d0516de10a401e80df1daa2fd433986771b5e179425b8251195632ec0bd800680fb0de40144075878a3972025c0c5097100a6047807100fa120421180291a06027c0258b6f007a027468280750bb619b474f8ed50766341c1d483ea813b12041e180ea811f023c65d809f009600a47c886e51d11023e04f804b011e00a4038809d01ca3e442958bbd1d65039604e806f0197032c3fd409d80fa05e45b780dd02c200a4681807d02f22dbc01e8141013e2fd4072809d0bd6177c2e48f91093e3a22072c09f07360e743658d250e2e341a047c07d00e2121a03ecd0900e229c47b78d0900e20bc2014c07d00e200a41788d0880fb01c403e402980e200a403ec07d064e14c4243407d811e01c402c87848053108c0148d051a1201f45b780e5075e0e9c5fa81691a0d03960148d0506ba01c404f832905f6341c0b48ed517ea19cc0728ed10c4632ec0a08b5315b6342a03ec059013e01f2047c02900e203f407c808f01de3424228859b14e103be0478071065a121c2cd85031615023e03880f918fe00a46828059011e1204684408f813e10a4434835d02e100a602c80711c32023c6558029031e03bc07c8c7f026e138c6358b0b0b32297423f413782de0be47948351192e341c2118d0b096e1224301860f026d063e7be8059031e3862014c07100b20be470c819b0052009c2928fba833701c402c8e1905f2137a047c071011d063e17c860704e1023e02c8e19011e03ec17c84df00b204620a2cdbb16dd01c604f849b083e340c0c78d0705ea05147448adb1a16066c0bc8f9100e1066e6858d05080e34241ac842503be21a43878cba828b107c0c78d07028a0d5c68182f5080e108c7438bf500860e7418e86690cd619b42f28ed50b9234141b88b6e831f126c04f83c107d6063c07f4145896605120c7c49b013e0f041f5841f0726114c0178d05031e108c214842518fe1914685418f9d0e2fd468283571a060e045b78d0d0b920ef42ed866d1f8105c603e8b6e82d30d7406fce690b9101d603a80df19ed05164498d0a81ff0df468440d5828205240a280d5189503ae1b98439085e1c9a06acf2d1955027e68680eb16de039c5fa803701aa027c0b48f9100ea05a468283bd02e2342c67b824901d62dbc03080e717ea02140768cbb01aa176c07f86b102ce32aa0b4c1691a1205c468584cd08661f320b8ccf7049203ac5b7806101ce2fd401b808501da32ec06a83bf02da17c435885e90c3a2c340b88c4b02922c9c12e819a82e303b465d816d01ce2fd404280eb16de0efc06a8cf7049205a4684809f00c2)) (q (ReplayFast.packedGroup 6 0xbd409b84a703ca00d434f8de707f20b041588c711e5a05945f8814705760b6c389801518f5051e42f88550c66215a09bc80305762162090cf1f0d6a14ec0798d31038e07bc2bf81210da23c444cf4121897e025a079cf1f0196169c079883905ee3c7c06580f3107215fc36888fb133d03ce07983f510fa0fd471c86e30c222282079c3f51c722284351849b1115032e065857f0aaa087425f853b012e1b440af899e819715fc589821d097e14ec06580970fed032e29d8e390dce1b140f7825b0afe2c4c10e84bf00de061419f8097101214a4403405390062c4c41a402180a621bc00b812110ea01bc428802110860a443fd80cb069500860c2806f10a2048443a802110e6014c43784e5002e1ca414883f5015e15bc06588f5105a196c2c380f2824305c4029c1a5026e21d40908053028e008443984db035e16e415d84fb0ff61acc77584991afe0b04435863710d906be26d813710ea008443982d9028e13dc173855710ca127c24b886d019621ac253860910860a942b64053828e04dc43a882d0a560ae42ac805310e1051e0e3813710ea0b6427b802110e606140a3826902dd04de27b85a71c7204dc41680210ef221ca09bc2b9026d02e60ea82688043008405c855d024314ac43840b980de21440d7886f09ba02e4436812105761fec24e849f10ce219443583f1094e122a090c0b910da06bc43785510b020484378820b056a04cc2df886a817306bc037885110de14ec24c84970ff602e415d8be6835f14c401041a580de2142010c02110ea38e437082910d6a21bc710849f093a12aa010c7fb10ea15fc037802110a20aec71c85870dc21bac804866510ca069417284970195069603788510576097441683f50bee21ba0d0c57907f606761e585b6830b008424f8185104e070c0db88210e76205a0c2c185093e00820c2c1850a56208a0c2c1b71042205c0e181a0804300842958021038606dc4108827071e15642a8880f1d462092010c19d1032070c0db8821104600844138561102e125c40f81850e6a2072010c823033a20640db88210a6e20540378317034a16741528de5004204b423c81a9196233220d2c1b71042067440c83170386167c3168559104a05bc407419d836220540ce806f092a169c71c86e90d5e207c13381b4833b06dc41381af034a37a40ce41a5904e20440d781b100de204c40a81b7104237a4295881b10460b0c0d2881f196212a422f8674835f06c40d783ca836314dc4138587038606dc41086790aae06c20e1c1b7104207b440c81c3104e12743f98191057601dc40941ed880e16e40db88210386209c0f686011c72077c370415f8546057a0f6c1c3104e38e424b881d0d46207a0e1c537038507ae254845914ed070e0db8821102a01bc40982bb0fe6070c24e8819062e16e40ef870303d6071c28089df0d76206c34a81ed1ff62044161881d1b0a126440f41ed836e208418b810704de10447c58465103d07ae0db8821102a01bc40982bb0fe6127440c83170572203c13b87bb020e209426b83f11039077e35a81d7881e06b428041c380de204c15d87f3102a06dc41088271c722074370868f0b96127440c41bf88d233f20dbc0170a6206dc1338533102906de41385af0dd21abc40f8533052201bc0daccb11e4220720d7c1af0363126c40b41af8a6220842c0852b104614dc40a8de90aae194c35b85cf0552204c15d849d0fe506963f982bb07ba205c0d0c36d0a6e20520cec52b03370a94066418f88ca28d41898d3283171cac271856e811f006c047415f882e057a048c091044505ee20081a082f30b0c59a414585320a6c0dc8145056505c6298886e82df1d0c7758919040d05a60fc802882b7071c022415583d63c2a0a3c86f039a20b20a2c75d05260a5456c847c826f373c370412d854a167413c8e9482333e5452840f782663c32074c4a90b221bc46c68dd9058219bc723407f873606c201ec0b5093a03da01dc3751e66315200bc3dd0076132c2998e310a62125400b8333007a02bc2848505009e01fc07488fb04b607540e884410232299c2c2895d04e6355c241807282330f74027803b007a02bc29984950a0a01fc07488fb03aa096c5558f5b086a15ba074c06f03aa237a03fc07f009e0f7401e853300de02bc0ea857f0b5e1b8459f899f0da101fe01e80af0a0a14cc01d806f03b20744649825b0dae2b92027c53105ed00f624a85250a6214cc1ee803b11720bdc027892f121e23fc48a892700fe0c4c19b86cf0d1600f2027c04f0a62149424a8533007601bc45d8863057622e444885530aba13842c785830db63cfc77a404f8a620f7444140438aba0cfc79a85c0807b154c3494017807a14cc2928531002e00ec55a804f1d6614142fe829f0d4e0bbc014825b109e22e40f18826807b12542988e310a66132c1ee8017007612fc2698e4f093203a4057850914fa00f45d38ba9173e2c8405c839d08d221da01ec657023233646b38d691aca34bc6ac8c1f02da0efc124835f007a0214021411981722a3c69481190bfe17441af8c7104de2f7462f41198116195c0308d5b184235ac66d8d6d007a0e740b6844504922c342e9825d178903a64488875110601544138313174e34bc1018d590a1233c205cc86b10e60e34432407f925e249c1c6890e80ab26a445d40178a62005a027ceb31b32) (ReplayFast.packedGroup 6 0x10605a81ef032204a40f48041007a07bc09489a303aa3a8c53240418aae017c0c88141025211ac1fb8315082a16bc67281c90dc21b9c37484230d6a1a1c33d86af062214041cf83a506c213241db80d90082026c767834480bf00f405a81ef00f6169c512812b03d6285c4f5855700da163402f85a9145e1b84343827d073d07ae05a807b00d6281c2ea83f1143504ae01e807b0b4e289405a8a1d14563f9c444403d80f607ac01e812b016a04a40fc81ed132a11744cb41ed816a07bc03d820703da286a103c1ef00f611740f68a2883f300f409581eb016a01ec50e845d111107b607b83f2825701ec09581eb016a064450c849d146e01ac51341eb8322127409585870b56072436f8d7f02521cec05a81d7136a262c7da89b083d31d0c4d741c9816a07bc0c881290b0e16ac37086df0dd235fc35781c9008e22243a1898d1f6a26fa0e4c1c90e8626d20e4c743135e07ac4d8412b83920754296812a83ab155c2d3807b148e3842095c1d7007a0724094812b138e264418c8efd13a9072603d80b50252072450e8995011a285c23385af0d46286a0e4c191093a072409480b503aa075e0c8874303dd07564c589af0586119c44d85cc839314b40bec0b513e60b0c09489b50f8e1f2403d85a7154e360c59a864f0dd60efc2b1866502fa16e416f862101c205b46f981e3055603720bec1ef032238440e387da825702d40c88129136a2774377805f06321274444412982fa04ac09484f70392087403f849b0ff902ce05985c305820d0a0e4c49d0255065610b89ca825704ac0bec07b043a13dc788811d061e3cea095c12b0572216c09582b902fa25344a981e512a105f60be812b0b5e1b8435a82b90d5214b45248a2f0d4629020bec5590b4e05f43a38a2482fb15642d786e102560ae40be81cd0d220fb426c8571032a282c50686a31411065637085591f362224518814b145105f640a8f9b129904ae2c385590cf104a62ac8bde80ff01fc0e381290aae04ac0be82bd0a8505f6095812902fa23bc15c8e39032a1b820bec07f038e155c2a182b90b0e38e4022857119d623b2095c07f038e04a40c885a70aae04ac46c85871c7201ac02286790dd20d9426c86af1f4a059454d88cd098904ae2ab807f038e150c15d882a82530e6c478812911b6276c4cd8255158221bc09582e1058238e415886e10266185c4c98ee08257197c3718d830a5a278a094c55b096103ae013849d092a04a4095823b042603aa095c12b005e349a095c08d093a125475e86cb059d04a624e817d004e2602062c06f011b0de4239849b004e0fec498808d1eea04a406282ab11d60d1c15b830b1d0e1a0475e4129926202341378d4901da1b72075c2ab0352096c02a82ed19990316137847a811b24c4743823e8097324c0958032804f072401381d5011a012c2d183fb1b4a11cc3b885f5024e016c18f80c5073204a424a84b8809711cc2d183fb092a24c402b8da5009603ac4ab404b88e60fec2fa83991e8e049c094804a811b075404681e90a7102360e481d309360fec7a381c90b4602340888f75097502362d1849d07f63d1c24a81d70392369404681ed0e4603147c641ed840608ea046c08d1a7a060c6db8dab18c9075e28b8fa4839312740fc81c908e6075401385a307f612542a08fa5108218cc27a80eb82f63e0c07541c983aa009c2d183fb03ae24c47d283230392150439181ec8407168c09382d7055a0a820fcc2771f4a07e42a081d503d21e34277853883f33e940ea81e909da14e20eacf191f4a07542a089e683db13d44ab841883d311d46f241d7863e24c2060c01b093a04fa013c5a307f6002c7d184f309ca13c40eb849504ee009c06082d702163fc42a641d787f63e8c27884f31eea1e32013c3fb1f4613c427285c7001609dc0eb802718ca116c2398ff112dd075e1fd800b0b463dd406d40c18182036a0e4c37b024e168c1b58f308387100c290868c83770d24798828508a104ae0dd8cc31b8902b60e1812b1f0a39fc05641c387f6070c52840ad815a2d9a0e1c403005e006c0e18f1282570fec78984510c52113a056c01b003e2f4c0954001800202b419c41c38afa140c27441c18c8e1ab41af835d1a2104f609e8aa50aae2aa20dac5a7036a07040e481c3139212741fa8b57119a15545ef41c3802e070423181c2838307040e4c76315d2070e1f18020838306d424e84dd0aa206d45ca81c7036f126c0c641b5957a1fe43c184dd0aa2169c0588b95038e02720d8c57f0b5e1b840d88705036a0af47ad85550f7d06d638489d0836317cc25484a715362c4c57041af87063e8413a41a587f60ada0b8c2a50a6e11d403441658fea20ac0cb883682bf066c21684370381051e5e1802904022e32090c27104f20bf407240cb8b360bf40f4849b1eb9014e09d80c70a95011e2ab86b50632075a00ac0150aa2011c1fa88a1094e38e457586e30a7a3c5a023c04701e63c7c065857f00a6079424d8830808f011c00a40f3802a154c2a885a7093e0bdc43e40478aa6154459f83f510f9005678f80f30d6a005424f84dd09f2011c090831910f1048600a849d110d011e00a849f1c721b8c3518f17071a127443b4015824214ec0798e390dbe35fc78f86b51a62071c26e84f9008e07bc3648ee70afe12fc0c28f110392150413b81a90da23f6c35c820b190e)))) (q (q (ReplayFast.packedGroup 6 0x5443af40099c723b947734005808e1c9400280090e39001638c80050576021c0428053029a18643318e4080a700140cb873d00a6073400b874080a7001412e82bb010a0224116863f0cc2014c009872080a7014c0e382690e9d014e3a7859d000a0aec0428089054a14c4295874500a6156426d8a8509f5014e04280890f020974116863d0c7e18c4330820503ba0b7a002c0050eaa011c3ad80090eae1d3c04285310a561db43a284db02690026004873d002e014c03887e7008e1eb415d8497092a1f1405187d480e3014c05480710e820aec05184950e6101c60238087011602143d880710aae02ca054c4970e5901c602384950f51014e00480050ed602a435086cd00a61dbc77380170ed9014e00280090ed602a435086cd00a601c2054c0050ed2021c0458491092a1d82038c00500121dac0238213092e03ba02fc087011612442498761004e1d92004c005008e021c04580090eb61da4780805f0d421d6436680538e9e001405c82a50eda15b4773876e80131d3c0028047010e022c00482bb0f5a3c0435086cd00e21ecc775884d05823fec029879a80e31d3c023808b01123b9c2a380710f61002602387250e9e0014043808b01123b8c0cb86150c3237643318f01001202e415287e70ada2e1c3f4400980120b82051c08b010a155c18c8f23033102862c0870c80e3149c3a240058e9e011c24c800480bf0b0c029c08701163c0471b8d8480130b0c3d04005810a0224002859d1ff60a941348113028a0b5400482b5000e2ff2004c59d054a09a47fd8113028a021c04582ad00be32b2002c00904e616cc002872500a6056404580850112300415687210586305a029c49f07821ed2004c005027604e43928009012e020c04580850112041c08a8113000e028406d8053180208640cf807080a7044c31c80230432014a050c59b00e31c841618070800b1c94004809701060ac415a8eed0582280410c849d000a041c08781130046031c21e807185fe1c8444985450e31001600281fd0151017e2ce8083010e02147fd810f054a09a45ed86390c0e08d2004c49f00120284038805f01461a041ca40a39ff6034202fc0710012028c22980851dd604bc1cb83071dbe31bc06985ef0b321d140fd889300bd034e0428089180e30142de8bfe8147021c04280890212042c1098bd8801301c404280870116022460086fb055a084c60b80a31f6e2fb424e80d30e4a1cdc39687310e920b6c2a9800881a7022c04285bd184d028e038808501161bec0448c01055a305c09c84b9184a054c6068bed05ba1eb425387ae814301c405081570df5028603880a10e8604bc1cb83071dbe03440d140a1810a02241ca8131042609bc5fe407182b2028c043808b093a058402780710f961f243e28f010d421b347738f0d0fa101c603885530aae3c343f8407180e2021c045808501421f9444480b389220c643f540a18116021405087d506320e8c34286c71dce3c343f440a1810e022c0428f010d421a2436683a31dce0c6478687d880e31fb43d88ffb010e1e8c3eb8acf0fcd017e5fd8c2b0a1e308a023c0a70e9d01063a28c93008222e415282691ff6167408380570a6214dc0cd81451bca04840d78de91bd6115c038815f053a1a342188b8108762d6c25d8e7d09b20c2424f821d02c205740ab804705d21e745e180e11a821e5402f809b82ce05b4657405f97860914032827b0be21be42f48201028e3b045c840478a6e29fc532865514ad010602380b3015e01041ef803f1d85010671c8047016602bc0e8875d03b21bac332820911ba0104649805f0b461b5c0c58a0509ce09bc093810505ae0a841608b3505c2128c455894118ca11dc759405f80be026c48d405f808e02cc37486af0082017c00b80d304ba273c05089dc81a725d44c180a188c2273202fc6eb0cca082402388dd00820b9400b88aa808f161c02380a1031a071c06985ab0dc21ad469883f500be036454b858b15dd03660698047014206340e981cf038e324c36b84d9008a21fa069c3f5116102861fa88b1192603641098cc51ea615341c880d301421a0206cc8b7008e01042a88a6b1011011e0238497041d011e1fa805f008e2bb457d802715a2079424c8b04808f38e437086e307ea017c44c802710fe011c56180b515aa0e3478b8499111102d62c383ef02b61f6a059c83b016622c424b81288167010471c86e30afe02cc4f18aad05721a0a059c0411c721b8410480b3092a1274094807f137102ce00689b9008e271a036c2c11e7a08ba02fc05f093e38e405a842300be38e436f8d7f0082169c0368eeb0ada0a2c24b80b280db01b42a88a6b013700d4491406d806a2bfa02fce39016a010471c809b038e108c37086b500be06d403640b5806a2bea04dc277031a041c08a803513ee2b0a036c9651a62140455983191e1e2b5424e892c80bf108c71c86df1afe161c2d383ef1dd60b042e184af0e8606340e38045153d0106104885e807b064424e803d016a017c0208889070e01b44f987c914a6368423481bf0dc21b7c37585b90d6a1a3c3258665081615c42b9817d02f22b8c64a87e109fa0a0428683bf108d01b605a8041111200f41c381ef0252155c67281bf134e3a8c53c4041808201ac01e80b5025201b40eb89a080db010418b85d50ae2119c2d786e10d6a13f434781ad0821) (q (ReplayFast.packedGroup 6 0x4401288b5093e23ec4318039107e009445a8011092e22bc45384a7030a20341768e410cc61abc6c4849b0a6629c201cc025116a004424b88af114e3c6425e81070a66126c037889114e20bb436a40258022125c45788a7094e16040128039107e127c751880d117615444f2886313120aec1aa82c10de203a442782b11bb2227409980271ffe224201cc025030a00e44f28862807315642c08047057216ea012c185117200944318039107e00ee15c809e8073009443188b90b1e16040088497115e229c253849f101a0aec01c88bb0aa2176201cceeb04260b0404a824e804b050c008c88300a6224402f88b5002220fc012803913ca203445c82bd0ac10096008883f00be22d4441818510c6011c15c80a08023004401280531122220c02f88b50632155c07188bb00da31540ef8a590d650046012888300be22d402988910ea2071c0e781d3002200ec45d8eeb04263c34160813318e2229c7778a95099e15dc44e845703761f7a01dc1c7004a220c02f88b50aae014c448860d0d6635fc3638fdb00d90046012888300be22d40298891093222bc3a188bb002200ec306886305821acc1658d7f0a5a2b3429f402580a62244441805f116a0c642ab806f10c601540e38da905760094406405580de218c02f88b51106014c448827704e20a7c03588af0932038c4068e4b00aa22ec15d8fbe80d7008432188a680bf220c0298891002e22bc02f8f19009e041c4068533004201bc0c7886280bf005c457888300a6224441f804f101a0af410f853310e9014e44181850ea2127440688a700a60b0415782b10266017c00b88af159a01ac41f80ab01fe156c15e8071140622e47b480830ace2c3c34d81e305da082442740838b1e1bc42eb8dd902aa22ea038c8af159a229c44e84b3162203a2035cf1903020844190405f80a60b041588133055e082c4538883116a01ac24a805f1dd622bc44e88bb12ce391a035c8b5093a01ac4064053914e01c424a88af01061c0c7198637113a22e402f85c700a5020e03888b5092a22bc56688a7093a203434e873f107e017c44e8d771c8e03dc02a4071914e127400b88af00e21c2c33288fb101a218c17682bb05c101c67198637113a280c45c406b80d620fa016c33f0d821b1436487071fb500963a18011893222bc16c804f116a1274448849f11060c643a888bb00760b04008802d005e1ccc087832f0276009456b83971c1a2b3402a82b519ce05fc6af8203174900ee45d849d11220abc10588a700aa31b4643401189ba127444883190aae004445c8c550aba0d02008c0f5115e127444883190aae1d440f0803b038e073c27f86970d7622740588695002100ee07a849d11221d4413b85c5038a041c34b80c88073126441f833b093a213c457806f030a220c3a58891114e2b34296800507e20c642c981cd0ab622e435484db03c6165435986bd0aea047c01d83bd1afe376431a826b04da158c317853f1d5e081401c82c70712097c703406d8a5a22e2035c185039a220c2c082bd0466218c037852d013e22e2029c8b5030a20fc0e688830b02014c24e880d046623244314053907e014c15e80971019014e44188b5117615442c086510d12014c448806b093a015407f83a080d722d445d888300a622442a88581115e1bc46ec805f113a12a47c088a680bf031407540538aa216041c54047839a156415c825d0cca190403682de808b0aac0144005800a1b840384009893200f2002c071000a014c0048ef1036d0026022800900a61a7431d8617008e021c04580850112071c24e805f057208b412e877b1e021dfa02fc0470f223b8c3ab4045892a014a004c0090426014c02382d9000a169c0418eeb1e1a002c80a80450b8a1f6c1388f95051635f406d404580a601ac13980091dd60b0400286df1afe1a7402382d90b4e017c24d80eb0146001402382d90b4e03ac00480830016073c297857d09d61d142c484d9038e01146f387c5095e1f0a051c00507ea021c04587dd09261f9a02fc28b00bd01ae00481151099017e02382d911e60012029c05f00a61f0434e808701161f5478084971111017e34e80870116124439b4053800a011c2bf805300d6028c02f80af0f260ae4808405f8116021c34e84910c76071c02f878e8147022c043869d00d6124400283f50fcd01ae31d80050fae02bc0e3805f07ea1e2202fc047010a022415c8ca280a70e6c343863b008e0214044855700a6017c0358789057208c40e6877680d7002402382d9042603ba02fc68700a61a7400285570dc60024023857f0faa173c15c82bb0f1202d402f4009814602cc00487d100e21b84343806b00a61f62035c495014602cc00487d1000a011c09487ef0f2e01ac05487d90b5e1b8430b8ee3093a1dba004c0a300120012059c0a3000a002400280a3092e04a43cb87ef008e02a42d786e10c2e3b8c24f876e8153001402382d904b606d423380270fb1028e0028047014638e437086170fe2005c3f78ee3009e1dba051c0050ea6001405187450a4a3c7c043808b0d3a1f9c2488f010fae12543f640a3811602242a34047808e01c671c8004808f1c9447d804680a7022c04285571e35011e370869d0dc60014043808b008e3c4403d87e71e02094c24b87ec808f01bc002808b008e01ec3f38f1707c61fb2023cf3b155e0474793830f046a) (ReplayFast.packedGroup 6 0x14b41a1804105823cdc4688b3480cb17b40ba85591365018e2d3818d01d60fec2d18e7d0636015c4988002801f09ec12d85a7055615b2002c6590d4a003c002806504fd018606583ca80bf25840948f4e80bb16042ac823880b701bc001825a80b30ac41578139032901160f18044809b11a4816404988aa120201bc533000614c447d8ab6806311ac2328ac6805f14dc0014023800612640c8401f8a66000a00ec52d0005006e28682c303c605a469d4005800a3ec2007c0050bf1000e0108001801e134c040801d00360a940078003003e008c0008ba1092a00bc0e3806f09aa132c5af85d105120614008824b15e238e416e8b4f0dcd00be01782768003008c007801d054a0004017c26f0932017a000c277001e006c24a8023003e000c00e82a507ae0b8c8098d29093229f401785ff0ba231c4000402f800a018400784bf0036000c01b8d5b18c6358460e8d6302da0eec0a482490891008e1ee800e803f003c1ee801d054a003c001801f0046125413b84bf002e0f5c29c82e3202612642d08a7d0f6a00bc5d48b6116422ccc0a485fe805f0d7c66d8c69184235ac6b2816d00f9007e007801d054a007c011c26f07ba005c24a809d0355007e1ac835b001e09dc1ee800f09322cdc53e8b23000a019c00784bf07ae0b8c8098bb117122ebc01b8249077a03840b681491c09003e00e82a500de006c00f800f04de008c0d48031006e00bc176849b0b5e1b7c3748d7f0d5e01242618889009a3c6429283a900823c2c22381b11ea1013603782ed0b5e1ba435784c30dc21a3c579831714750126011806f003a0a9400f81a90036003c1378031006e0bb4001808f009214e400386f7039e074c7ba80328093007c001808f001e324c50240318cb63c4c538402f803e000c00d801d001e01340378d25004629f40d4826f006e32c401785251ec207045db8b2317522ec44be8b36805f007c00e800f054a01bc01181a9006e0bb42d786e10d6a29f40e38af3000e34c40e9823b1fe2111a011c01d001e071c152849d14e2127c1488539002216bc37086b500462efc0d38162804734c407988a8801f007415280110006007400782a504ee046c01880af0a7236f4743810d03e5003e00e82a5004629c400f801b000601bc0d48037001e012401740378036000c04081f68063000c00d801d054a007c0118a71010200bc14884b30006006c00e82a5003e008c5388081005e09dc087811b0a721684018857b0a460a1c03940318b4215f40c18517012100be03781a903ee0bb400783b10319008e00f801d054a006c001806f1de209dc0d48fa10046196c0fb81b705d9008e2d183fb08a23e0c225401f803a0a942428487004e3e9400f841b04ed003e17680af001d007e24284871fbe1b2c24e85050a721bf42e38dc2803b006c001806f17262a3c139801d05d20574739401d9726006c0018273003a3a1c3ce401d80362e4c0018a8f09a60014139801f022a0074138801b00062e4c5478481090e168c298852b02ae3d840af80411786350401487950136037c01b81b2803f006c0018b93151e115c037801f1962008c7e48165178608a412e822b0a623d6c4314023803e09cc00d800317262a3c20d8f7d0902121c543852b0201007e00d80031726134c547401d84e209cc00d800317262a3c00e84d30186015c0378d25003e121417684870316009c003401f8b3a126c29589c0803b006c0018b93151e134c24f8d248037006c292801b003a168417e801f00360074031401f97a209da00ec5a105fa008a00dc01f003a14c4148801a80570c6c13b402380b6039200fcc3b003b14e4152812d1bd2033200dc41f075a3722007c2ed000f05940948af28007007c003800309e6007410c820c8007001c64982f90bce00ac00d80230a3629341f3800f00063a02011c01b09d613944b7832d1fe23e52003c2f90bce001c011802b0a923e9c08180fb027615f413b85070df9008e1e1801d803a0be41a7834d1f5e0fec36c400785f2179c00380bf069e0d3401181cf0389008e013802b005e0b143c3400785f2179c00380cf05aa331409282110055001e17c80311926179c01182b5000e09dc78c861b00b61c54196832b0206009c27484970909001e15a82f91926016407d8033039e001c11e403199260a947fd80b900f223ac28a402385f2179c6498211005600bc2be80310f1a008c28185148063006c17c8f190a320cb2017cc9300a603f478c87868057324c019871500b209da00fc05d005e0c1400f802b00621b5c1818183156901767458eb300ba36ac221851d1fe5017602e83c319261ef202fc18d00210176745805d0806014202ec06b016e3acc745805f00ba00cc0c18723085e01b40e2871f00e30a3c1ef406d84de073c038405d80d6017c02e81d31d1609bc00e80bb017a3acc15285e700da3fcc038901f085e13ac54480c10ce2121a038ce8b1e2602ec05e80b71d66272c1f489e1012e1282036c28908860abc7d184eb0435017607680e7017602f405b80811d663a2c02f82a500de046c02e86330a4a272c1f4818d090e0bb453883c719a901ae28e8eb280bf017c7598e8b1926070c0f8851f006630e41f2902880bf179c7598e8b1926070c6eb844304e612ec138405590b2065c44f4053801614ba023c60b01bd00e6154852b01b900962c185ba8023))) (q (q (ReplayFast.packedGroup 6 0x38e437086b51a62071c788401b88ce28d200cc0170251001e27b8019007a006c0118001000e38e437486af1e42017c235802107b2014a011c019025220da00dc019025220dc00d80010032324c27b836318c20b0402c40199c721b8400c84f70afe125c1b186d0803b0f64006401b9c721b8400c857f0da100664cf801904ee006c2dc81c7001a38440224019821e324c08980190036007413780230066041c71c86e10d1e00342d38001004a00b47bf8855057200d44df402d957229ba012c6d709e20f8c04b40239926003407c8023056207d409c83d280470a1c038401d8226006c2dc84f704e2071c0ed81bd0372384402085a11f5e0c346eb84430a45006e27b85a703de0aac1388273200e015c0ed81bd0a95006627b800d07b2125424e806c802f0f8c006400f8aae1032004c009032100360018005015e076402d806f0b4e00840068b730a12127429280170c16366c15581a900522f0c1748cb1049a0804023400d8032003400285a70042161c2d586e10dbe1ba43478d7f0d5e0a4400b800f009a222400084a71b121e7c4714019801a01bc010858710aa11a42d486e10d1e003e01084690f160002006c5a7053d00160028023007900160378005001e212a002c49d000a01bc12d884b10ba003c15c874310710016037802114d2169c2d786eb0cca1b7c3258d7f0556096c29d884b133a21740078ddf1b022f8c16f8185077e092419e80e109320014243801b0ac90006006800110b10036006806e8003006429880011141003629b801880030064012800d06ae0004424400d830a00b402188a5003a1d0c006402d914614ac00c40258a6e008200ec2c30b02007441a8239030900760068557093e21e200cc02500220064004800c8033007400c80111c721b8435a800d07ea228424f849d10f2400c443401d803214ec1ef800c8033003400c80111c721b8400e857f09320bdc41a812907b61b440168064804b003417b88a08033003424e8025003100b61ec8002804b127c00640198032003401680030a5a004400c80251c721b8435a803900822a841328ac4804b0034012802d8e862bf2012c00d0e86048a00ec01d0022035c03d401d9142013c006401987ea0042009c00300d100360068537002500360068010802700340088013114200b400c8887030a00840378859048622940018849058601740b788348033006400180130a5600740b880690b6606840128f130cfe0692012c5b300c200aa00ecde9092a01bc0d484b3100601544498cd080331ce400c841b003a0064137849b0042004c01685b70b32228443c836d11450066009801d0936074c0e7852f004a108413985b3003100960b88272803b09c47ca800302e201a42d981a114a209dc08b871b0dfe3ad47dd4013806e00340168531002e2764493897f15f214cc010800300de27fc7d98a450b26151400983cf032e12b432e865f0cc6199432686af003a126c01884c8803b18ec30b89d904ba2a8c0b98099066200940bb814f0ad2072c0788282801b161c649802f09ee0644001800d003a3bac42683ef05aa0b4c13b81c71b1601ac1e6806280d7324c1e940458a5a010200ec02f1c721b840168dcf1069003601781911c721b8403b802d003a165c4eb800d1485007601781911c721b7c6bf86e10d921bac03b802d003a01040c98925148601ac57b8095032e22f47b48621008a2b82035c495092e2b140918772803b00bc00e8190808b0b042d18710805f00bc001806f051a011400789fc808b01bc0018021005a005c292804512a2231c4bc8a73128901161fa8e390dd6199402288e513da263c54089fa808b02bc0e383f5005a01ac022825d0586235c53689d0808b169c0228a4080d738e437586651c861f84202402f8a662282016c07310060af401789d3005a00ee10981e6805b00bc039897b0b722bf440182bb147e01dc4fe802d13ca2bea017c03b005e004201dc803057601cc0c8803b04e215b414b806b148500ee0c882a3026d00e62c38260805f14ac01780a712460aec520402f814e01e403985b9007223b4490803b11ae00bc472802d02de249201cc0a700f216e415d8039005e27b4016816f148501e64a882bb118d01ce039807911ae0ae447d88ec80e701e415e82bb11f6266201cc5a70a5600e4039407980f20fd47e48b01124a2c0c15d82a9148501e603c807d057614c447d8a4480fb01e4298892680730af415d89d91276266406a803903c6263a03cc53b0b72016c2c383f50b561b8436f86c91afe3f6c294807393aa0af4491406b9c721b8435a81c71a6201ac49082bb00ee28fa035c5b91c721b7c6bf86e10d9214ec1fa81d11fb625747fc804080cf0a8c00182eb12320b441ea4063831a0d8c0e98c9300c63bac10982c1166a128c2a6842b00d6114c63240639c721b8435a818d038e34c42ab888080a706340e380530aee1684031838f00ce3bbc036c07f11a5019e71c86df1afe1b8436486b500823cdc7ed88b280c7018c0338eef06c5014e031800300a6019c2b6852d06860b04035c8931669019e71c86e90d5e06d409e8af5098a3c8409188d080a7000c6498063031a071c71c86e10d6a0e3c03385ef00d634c427d88df09b2073c029857c80d706a42598e390dbe35fc4688af3116633747a8852d1309019e001818d038e38e437086b50ada) (ReplayFast.packedGroup 5 0x24003857d1cfa05bc6ea841b00e9001e2bd8006801300042da827104e6015c2d885050afa001e2098a4e800b01bc0018189000200142d9801302f6001c22684cb17e2365a003c0010a563aca002c27104e6004400380050a2a127c21f400780de000c146802901020614674800904022e340038b8f078600042958f6f06a500265c280091a4100160008537000a107c0058272800b00040d08004801700042d9800c800b125424d8421093a0054000800b0009005600080a70b6e167408885370d9604fc77640118a620002007c53700010036000819d0017000423a800b0b3600340d283fb1d6a0142006c00f0a560032007c4751e2614c42cd800b07f602341b5831b0231003623a849b1e2614c42cd80ad0017007c1fd80270b46002c08b80011cfa09a2005c5a3004e0fec001802b126100261af8020800f0d640104005854a0292000c0110b4e001c17b80050002003400380090b4e002c2e2803f055e03441ec87de8017001c24f8c9304a600fc54182cd055d001600387430011000600384990012001c3a18001001e001400480071c721b8434e8743002a000410c8ff103fe234459a82c1056204cc778800a802b002400387430002086464984f1002a05ac56f4015800e324c00484f10e86000410c8033001f00fc08d40019c721bac33286e10d3a00140048417000e061415a82af02660b04000854d070a127424889c51a1e2152003c007001e00ec004400f803a0d8c002855e80170004468848d17ca1d9a004c007000a22cc00b8015000a22a2003c5330019001600e800f031a002400283ff07fa001c005804a801f1274004400589ee003c00283e30079003e00785570012007471c86e10d6a12740c681c709f63cdc26c8f450081003e004849d03220074007807710a5003e0048495001e0b6412d801d001213dc24e8052801f0b6400e80090b4e001c0758eeb05822cd424a800118c226da004c0091c721b8435a8025038e003c2ab8f37008a0032007c00f001a00641f18888803300640078855003a008c48082bb0b0e13dc25f80630cf1003e01180251c721b8435a81c7003a003c016802f00361ff2017c01d0032009471c86e10d6a071c0078852805b009471c86e10d6a071c0078017003a21ea00dc6e90d5e006a011c025038e008c71c86e10d6a003c00e849910f607940004023801a38e437086b5004a071c69880230b720f8c444888f1c721b8435a8025038e13ec2b884d902960002011ce39003a008a012c007003a15ac0c640238dc2189443b4019803a094c0038f751e4e35240ae8066800f0064003807b09ee3c4408e816b061e024c41e800700f6)) (q (ReplayFast.packedGroup 1 0x37140cf84808007000400285b504e6001c087849d000601bc0c482710b62324c25d8eb50932061c0244007800200142da827104e6015c2d8806f0006) (ReplayFast.packedGroup 0 0x780010a56000400285b504e609c46498007093a000c02b81570932))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25332 : (runProg 6 (evenMask 217) (s25332,get4 s25332 0) p25332).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H4 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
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
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 36, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h63 h64 h76 h84 h90 h93 h94 h104 h109 h116 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u104 Z2910 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2916 104) 116) 120)
  have u128 := (R u120 (R u116 (R u104 Z2921 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2923 104) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u110 := (R (R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126) u128 128)
  have u46 := (R u110 Z2348 110)
  have good : Claims4 f s25332 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4742 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z976,Z5488,Z976,Z976⟩,⟨(R u121 Z2123 121),Z6976,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3422⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4855 u12 12) u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1363 u28 28),Z5694,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2290 u76 76),Z7219,(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3665⟩,⟨⟨(R u65 Z428 65),Z5002,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1698 65),(R Z5830 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2586 u52 52),(R Z7588 u28 28),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3881⟩,⟨⟨(R u71 Z740 71),(R Z5172 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u116 (R u104 Z1863 104) 116),Z6822,(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4167 u84 84)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1079,Z5603,Z1079,Z1079⟩,⟨(R Z2186 u122 122),Z7018,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3471⟩,⟨⟨Z289,(R (R (R Z4877 u12 12) u76 76) u109 109),Z289,Z289⟩,⟨(R Z1393 u89 89),(R Z5728 u109 109),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R u110 (R Z2396 u109 109) 110),Z7294,(R u110 (R Z2396 u109 109) 110),(R u110 (R Z2396 u109 109) 110)⟩,Z3738⟩,⟨⟨(R Z518 u12 12),(R Z5030 u109 109),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1746,Z6724,Z1746,Z1746⟩,⟨Z2659,(R (R Z7689 u28 28) u88 88),Z2659,Z2659⟩,(R (R Z3991 u12 12) u76 76)⟩,⟨⟨Z794,Z5247,Z794,Z794⟩,⟨(R (R Z1948 u40 40) u46 46),Z6859,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,(R u121 Z3059 121),(R Z4339 u109 109)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4800 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1129,(R Z5627 u109 109),Z1129,Z1129⟩,⟨Z2228,Z7074,Z2228,Z2228⟩,Z3534⟩,⟨⟨(R u71 Z324 71),(R Z4909 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1553,(R Z5761 u109 109),Z1553,Z1553⟩,⟨Z2461,Z7419,Z2461,Z2461⟩,Z3786⟩,⟨⟨Z652,(R Z5071 u84 84),Z652,Z652⟩,⟨Z1789,Z6751,Z1789,Z1789⟩,⟨(R Z2740 u61 61),(R (R Z7747 u28 28) u119 119),(R Z2740 u61 61),(R Z2740 u61 61)⟩,(R (R Z4027 u12 12) u76 76)⟩,⟨⟨(R u65 Z853 65),(R Z5269 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z6891 u28 28),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),Z4515⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4834 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1199,Z5665,Z1199,Z1199⟩,⟨Z2248,Z7146,Z2248,Z2248⟩,Z3617⟩,⟨⟨(R u7 Z342 7),Z4955,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5792 u109 109),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u57 Z2518 57),(R Z7485 u119 119),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3859⟩,⟨⟨(R u110 Z696 110),(R Z5134 u84 84),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨(R (R Z1839 u40 40) u52 52),Z6786,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u63 Z2842 63),Z7812,(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z4083⟩,⟨⟨Z922,Z5296,Z922,Z922⟩,⟨(R u120 (R u104 Z2072 104) 120),Z6926,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,Z3355,Z4614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4746 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z996 u28 28) u52 52),Z5588,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2151,(R Z6984 u88 88),Z2151,Z2151⟩,Z3428⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4861 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1373,Z5708,Z1373,Z1373⟩,⟨Z2310,(R (R Z7238 u28 28) u88 88),Z2310,Z2310⟩,Z3675⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z5006,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u65 Z1704 65),Z5845,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2602 116),(R Z7593 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3885⟩,⟨⟨(R u71 Z748 71),(R Z5188 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1876,(R Z6835 u88 88),Z1876,Z1876⟩,(R u57 Z3020 57),Z4215⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4769 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1090,(R Z5609 u109 109),Z1090,Z1090⟩,⟨Z2198,Z7031,Z2198,Z2198⟩,Z3503⟩,⟨⟨Z296,(R (R Z4883 u12 12) u76 76),Z296,Z296⟩,⟨(R u90 Z1433 90),Z5734,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u63 Z2407 63),Z7303,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3758⟩,⟨⟨Z538,Z5037,Z538,Z538⟩,⟨Z1760,Z6733,Z1760,Z1760⟩,⟨(R u116 Z2695 116),(R Z7705 u88 88),(R u116 Z2695 116),(R u116 Z2695 116)⟩,(R (R Z4004 u12 12) u76 76)⟩,⟨⟨(R Z807 u76 76),Z5252,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u110 (R u104 Z1952 104) 110),Z6865,(R u110 (R u104 Z1952 104) 110),(R u110 (R u104 Z1952 104) 110)⟩,(R (R Z3092 u52 52) u64 64),Z4431⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4805 u12 12) u76 76) u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1139 7),Z5633,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2234,Z7092,Z2234,Z2234⟩,Z3550⟩,⟨⟨(R u71 Z328 71),(R Z4914 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1574 u29 29),Z5768,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z7445 u28 28),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3803⟩,⟨⟨Z663,(R Z5115 u84 84),Z663,Z663⟩,⟨Z1796,Z6758,Z1796,Z1796⟩,⟨(R (R (R Z2766 u118 118) u119 119) u125 125),(R Z7755 u28 28),(R (R (R Z2766 u118 118) u119 119) u125 125),(R (R (R Z2766 u118 118) u119 119) u125 125)⟩,(R (R Z4035 u12 12) u76 76)⟩,⟨⟨Z868,Z5273,Z868,Z868⟩,⟨(R u71 Z2018 71),Z6895,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3318,Z4527⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4840 u12 12) u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1207 u56 56),Z5670,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2256,Z7154,Z2256,Z2256⟩,Z3632⟩,⟨⟨(R u71 Z365 71),Z4980,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1653 u88 88) u94 94),Z5798,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u121 Z2542 121),(R (R Z7512 u28 28) u88 88),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3863⟩,⟨⟨(R u7 Z710 7),(R Z5141 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1846,Z6802,Z1846,Z1846⟩,⟨(R u57 Z2937 57),(R Z7822 u119 119),(R u57 Z2937 57),(R u57 Z2937 57)⟩,(R Z4091 u109 109)⟩,⟨⟨Z940,Z5432,Z940,Z940⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6938,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,Z3373,(R Z4635 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u93 Z1054 93),Z5593,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z2162 u46 46),(R (R Z6991 u88 88) u119 119),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3445⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4866 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1377,Z5713,Z1377,Z1377⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7251 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3710⟩,⟨⟨(R u90 Z476 90),Z5016,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1715,Z6089,Z1715,Z1715⟩,⟨(R Z2635 u52 52),Z7605,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3939⟩,⟨⟨Z762,Z5217,Z762,Z762⟩,⟨Z1900,(R Z6842 u28 28),Z1900,Z1900⟩,(R u63 (R u57 Z3030 57) 63),Z4227⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4774 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1101,Z5613,Z1101,Z1101⟩,⟨Z2219,Z7050,Z2219,Z2219⟩,Z3510⟩,⟨⟨(R u7 Z306 7),(R (R Z4889 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z5741,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨Z2423,Z7370,Z2423,Z2423⟩,Z3763⟩,⟨⟨Z545,(R Z5060 u84 84),Z545,Z545⟩,⟨Z1764,Z6740,Z1764,Z1764⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z7714 u88 88),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,(R (R Z4011 u12 12) u76 76)⟩,⟨⟨Z811,Z5259,Z811,Z811⟩,⟨(R u110 (R u104 Z1965 104) 110),(R Z6880 u119 119),(R u110 (R u104 Z1965 104) 110),(R u110 (R u104 Z1965 104) 110)⟩,(R u116 Z3105 116),Z4447⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4826 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1146 7),Z5653,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2239,Z7103,Z2239,Z2239⟩,Z3601⟩,⟨⟨(R u71 Z332 71),Z4925,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1585,Z5774,Z1585,Z1585⟩,⟨(R u104 Z2489 104),(R Z7450 u28 28),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3818⟩,⟨⟨Z679,(R (R Z5119 u84 84) u109 109),Z679,Z679⟩,⟨Z1815,Z6764,Z1815,Z1815⟩,⟨(R u62 Z2777 62),Z7769,(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R (R Z4044 u12 12) u76 76)⟩,⟨⟨(R u90 Z899 90),(R Z5285 u109 109),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u120 (R u104 Z2059 104) 120),(R Z6907 u28 28),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,Z3326,Z4539⟩⟩,⟨⟨⟨Z160,(R (R Z4844 u12 12) u76 76),Z160,Z160⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z5678,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨Z2269,Z7180,Z2269,Z2269⟩,Z3645⟩,⟨⟨(R u1 Z389 1),Z4985,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1659,Z5809,Z1659,Z1659⟩,⟨(R u121 Z2550 121),Z7546,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3873⟩,⟨⟨(R u7 Z719 7),(R Z5151 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u104 Z1851 104),Z6810,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u57 Z2945 57),(R Z7839 u119 119),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4124 u84 84)⟩,⟨⟨Z958,Z5445,Z958,Z958⟩,⟨(R u57 Z2089 57),Z6955,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3384,Z4679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1067 93),Z5599,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u110 Z2173 110),Z7005,(R u110 Z2173 110),(R u110 Z2173 110)⟩,Z3456⟩,⟨⟨Z267,(R (R Z4871 u12 12) u76 76),Z267,Z267⟩,⟨(R Z1389 u89 89),Z5721,(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨(R u126 (R u110 Z2390 110) 126),Z7265,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,Z3729⟩,⟨⟨(R Z488 u76 76),Z5022,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1729,Z6716,Z1729,Z1729⟩,⟨(R u116 Z2647 116),Z7615,(R u116 Z2647 116),(R u116 Z2647 116)⟩,(R (R (R Z3979 u12 12) u76 76) u84 84)⟩,⟨⟨Z778,(R Z5239 u109 109),Z778,Z778⟩,⟨(R Z1923 u109 109),Z6848,(R Z1923 u109 109),(R Z1923 u109 109)⟩,(R u121 Z3046 121),Z4240⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4778 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),Z5620,(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨Z2223,Z7064,Z2223,Z2223⟩,Z3525⟩,⟨⟨(R u71 Z319 71),(R (R Z4896 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u62 Z1515 62),Z5754,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z7412 u88 88),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3780⟩,⟨⟨(R u93 Z628 93),(R Z5064 u84 84),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1771,Z6745,Z1771,Z1771⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7734 u28 28),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,(R (R (R Z4020 u12 12) u76 76) u109 109)⟩,⟨⟨(R u65 Z840 65),Z5263,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1993 7),Z6887,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u62 Z3192 62),Z4475⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4830 u12 12) u76 76) u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1169 71),Z5659,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2243,(R Z7121 u88 88),Z2243,Z2243⟩,Z3613⟩,⟨⟨(R u7 Z336 7),Z4930,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1606,Z5784,Z1606,Z1606⟩,⟨Z2507,Z7468,Z2507,Z2507⟩,Z3830⟩,⟨⟨(R u110 Z687 110),(R Z5128 u84 84),(R u110 Z687 110),(R u110 Z687 110)⟩,⟨Z1820,Z6780,Z1820,Z1820⟩,⟨(R u62 Z2790 62),Z7797,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z4063⟩,⟨⟨(R u90 Z910 90),(R Z5290 u109 109),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u120 (R u104 Z2068 104) 120),Z6920,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,Z3341,Z4575⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (R Z4851 u12 12) u76 76) u109 109),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5688,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2274,Z7198,Z2274,Z2274⟩,Z3653⟩,⟨⟨(R u65 Z415 65),Z4992,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1689 65),(R Z5821 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2581 u52 52),(R Z7580 u88 88),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3877⟩,⟨⟨(R u7 Z725 7),(R (R Z5165 u84 84) u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u116 (R u104 Z1856 104) 116),Z6815,(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,(R u121 Z2956 121),(R Z4154 u84 84)⟩,⟨⟨(R Z968 u84 84),Z5468,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u57 Z2102 57),Z6967,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3390,(R (R Z4738 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4743 u12 12) u76 76) u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z982,Z5489,Z982,Z982⟩,⟨(R u121 Z2125 121),Z6978,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3424⟩,⟨⟨Z194,(R (R Z4857 u12 12) u76 76),Z194,Z194⟩,⟨(R Z1364 u28 28),Z5696,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2292 u76 76),Z7220,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3668⟩,⟨⟨(R u65 Z431 65),Z5003,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1700 65),(R Z5833 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2589 116),(R Z7589 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3882⟩,⟨⟨(R u71 Z742 71),(R Z5173 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u116 Z1864 116),Z6825,(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R u62 (R u57 Z2971 57) 62),(R Z4176 u84 84)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1082,Z5604,Z1082,Z1082⟩,⟨Z2189,Z7019,Z2189,Z2189⟩,Z3472⟩,⟨⟨Z293,(R (R (R Z4878 u12 12) u76 76) u109 109),Z293,Z293⟩,⟨(R u90 Z1421 90),(R Z5730 u109 109),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2401,(R Z7296 u88 88),Z2401,Z2401⟩,Z3739⟩,⟨⟨Z519,(R Z5031 u109 109),Z519,Z519⟩,⟨Z1753,Z6727,Z1753,Z1753⟩,⟨(R Z2665 u119 119),(R (R Z7690 u28 28) u88 88),(R Z2665 u119 119),(R Z2665 u119 119)⟩,(R (R Z3998 u12 12) u76 76)⟩,⟨⟨Z798,Z5248,Z798,Z798⟩,⟨(R Z1949 u46 46),Z6860,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u121 Z3060 121),Z4347⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4801 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1132 7),(R Z5628 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2230,Z7075,Z2230,Z2230⟩,Z3545⟩,⟨⟨(R u71 Z325 71),(R Z4910 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u63 Z1560 63),(R Z5763 u109 109),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z7436 u88 88),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3787⟩,⟨⟨Z653,(R Z5090 u84 84),Z653,Z653⟩,⟨Z1790,Z6752,Z1790,Z1790⟩,⟨(R Z2741 u61 61),(R Z7750 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩,(R (R Z4030 u12 12) u76 76)⟩,⟨⟨(R u65 Z856 65),Z5270,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6892,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z4519⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4836 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1203,Z5666,Z1203,Z1203⟩,⟨Z2250,Z7148,Z2250,Z2250⟩,Z3618⟩,⟨⟨(R u71 Z361 71),Z4956,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5794 u109 109),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2535 121),(R Z7491 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3860⟩,⟨⟨(R Z699 u94 94),(R Z5136 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1843 u40 40) u52 52),Z6789,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u63 Z2843 63),(R Z7814 u119 119),(R u63 Z2843 63),(R u63 Z2843 63)⟩,Z4086⟩,⟨⟨Z926,Z5298,Z926,Z926⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6928,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,Z3357,(R Z4622 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4747 u12 12) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1023,(R Z5590 u109 109),Z1023,Z1023⟩,⟨(R Z2157 u46 46),(R Z6985 u88 88),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3430⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4862 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1374,Z5710,Z1374,Z1374⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7240 u88 88),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3677⟩,⟨⟨(R Z462 u12 12),Z5007,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1706,Z5848,Z1706,Z1706⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7594 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3886⟩,⟨⟨(R u71 Z749 71),Z5211,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1877,(R Z6839 u28 28),Z1877,Z1877⟩,(R u57 Z3021 57),(R Z4221 u109 109)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4771 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1092,Z5610,Z1092,Z1092⟩,⟨Z2207,(R Z7035 u119 119),Z2207,Z2207⟩,Z3505⟩,⟨⟨Z297,(R (R Z4884 u12 12) u76 76),Z297,Z297⟩,⟨(R (R Z1445 u76 76) u84 84),Z5736,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u63 Z2409 63),(R Z7322 u28 28),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3759⟩,⟨⟨(R Z540 u76 76),Z5038,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1761,Z6734,Z1761,Z1761⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z7708 u88 88),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,(R (R Z4006 u12 12) u76 76)⟩,⟨⟨Z808,Z5254,Z808,Z808⟩,⟨(R u104 Z1954 104),Z6866,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z4438 u109 109)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4807 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1141 7),Z5634,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2236,(R Z7097 u28 28),Z2236,Z2236⟩,Z3572⟩,⟨⟨(R u71 Z329 71),(R Z4915 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u93 Z1580 93),Z5769,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u110 (R u104 Z2482 104) 110),(R Z7446 u28 28),(R u110 (R u104 Z2482 104) 110),(R u110 (R u104 Z2482 104) 110)⟩,Z3805⟩,⟨⟨(R Z675 u46 46),(R Z5116 u84 84),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1799,Z6760,Z1799,Z1799⟩,⟨(R (R (R Z2767 u118 118) u119 119) u125 125),(R Z7763 u28 28),(R (R (R Z2767 u118 118) u119 119) u125 125),(R (R (R Z2767 u118 118) u119 119) u125 125)⟩,(R (R Z4041 u12 12) u76 76)⟩,⟨⟨Z876,(R Z5277 u109 109),Z876,Z876⟩,⟨(R u71 Z2021 71),Z6897,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3319,Z4531⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4841 u12 12) u76 76) u109 109),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u57 Z1250 57),(R Z5672 u109 109),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2259,Z7155,Z2259,Z2259⟩,Z3641⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4981,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R (R Z1654 u88 88) u94 94) u128 128),Z5800,(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,⟨(R u121 Z2544 121),(R Z7518 u88 88),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3864⟩,⟨⟨(R u7 Z713 7),(R Z5142 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u116 Z1847 116),Z6806,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 Z2939 57),Z7827,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4095⟩,⟨⟨Z942,Z5433,Z942,Z942⟩,⟨(R u104 Z2078 104),Z6939,(R u104 Z2078 104),(R u104 Z2078 104)⟩,Z3375,(R Z4642 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u93 Z1058 93),Z5594,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u110 Z2163 110),(R Z6993 u28 28),(R u110 Z2163 110),(R u110 Z2163 110)⟩,Z3446⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4868 u12 12) u76 76) u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1384,Z5715,Z1384,Z1384⟩,⟨(R Z2321 u61 61),(R Z7253 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3712⟩,⟨⟨(R u90 Z483 90),Z5017,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1723,Z6713,Z1723,Z1723⟩,⟨(R Z2637 u52 52),Z7608,(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R (R Z3973 u12 12) u76 76)⟩,⟨⟨Z768,Z5235,Z768,Z768⟩,⟨(R Z1919 u109 109),(R Z6844 u28 28),(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u63 (R u57 Z3031 57) 63),Z4231⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4775 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1102,Z5615,Z1102,Z1102⟩,⟨Z2220,Z7055,Z2220,Z2220⟩,Z3512⟩,⟨⟨(R u7 Z315 7),(R (R Z4890 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5743,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R (R Z2448 u109 109) u127 127),Z7373,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3775⟩,⟨⟨Z599,(R Z5061 u84 84),Z599,Z599⟩,⟨Z1765,Z6741,Z1765,Z1765⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z7715 u88 88),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,(R (R Z4014 u12 12) u76 76)⟩,⟨⟨(R u1 Z814 1),(R Z5260 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1977,Z6884,Z1977,Z1977⟩,(R u116 Z3106 116),Z4455⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4827 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1148 7),Z5656,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2240,Z7104,Z2240,Z2240⟩,Z3606⟩,⟨⟨(R u71 Z333 71),Z4926,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u93 Z1590 93),Z5777,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u110 (R u104 Z2491 104) 110),Z7457,(R u110 (R u104 Z2491 104) 110),(R u110 (R u104 Z2491 104) 110)⟩,Z3823⟩,⟨⟨(R u110 Z682 110),(R Z5120 u84 84),(R u110 Z682 110),(R u110 Z682 110)⟩,⟨Z1816,(R Z6769 u28 28),Z1816,Z1816⟩,⟨(R u62 Z2780 62),Z7772,(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z4050 u84 84)⟩,⟨⟨(R u90 Z907 90),(R Z5286 u109 109),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u104 Z2061 104),Z6909,(R u104 Z2061 104),(R u104 Z2061 104)⟩,Z3328,Z4540⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4845 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R Z5680 u109 109),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨Z2270,Z7181,Z2270,Z2270⟩,Z3647⟩,⟨⟨(R u1 Z392 1),Z4986,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u1 Z1663 1),(R Z5817 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2551 121),Z7561,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3874⟩,⟨⟨(R u7 Z720 7),(R Z5159 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u116 Z1852 116),Z6811,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u57 Z2947 57),(R Z7850 u119 119),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4131 u84 84)⟩,⟨⟨(R Z964 u84 84),Z5457,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u57 Z2091 57),(R Z6960 u88 88),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3385,(R (R (R Z4733 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4759 u12 12) u76 76) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1072,(R Z5600 u109 109),Z1072,Z1072⟩,⟨(R u110 Z2175 110),Z7009,(R u110 Z2175 110),(R u110 Z2175 110)⟩,Z3458⟩,⟨⟨Z268,(R (R Z4872 u12 12) u76 76),Z268,Z268⟩,⟨(R Z1390 u89 89),(R Z5725 u109 109),(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨(R u126 (R u110 Z2391 110) 126),Z7266,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,Z3733⟩,⟨⟨(R Z514 u12 12),Z5024,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1732,Z6718,Z1732,Z1732⟩,⟨(R u116 Z2648 116),Z7627,(R u116 Z2648 116),(R u116 Z2648 116)⟩,(R (R Z3982 u12 12) u76 76)⟩,⟨⟨(R Z779 u12 12),Z5241,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1924,Z6849,Z1924,Z1924⟩,(R u121 Z3047 121),Z4319⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4779 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),Z5623,(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨Z2224,Z7065,Z2224,Z2224⟩,Z3528⟩,⟨⟨(R u71 Z320 71),(R (R Z4899 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u62 Z1516 62),Z5755,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2452 u127 127),(R Z7413 u28 28),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3782⟩,⟨⟨(R u93 Z631 93),(R (R Z5065 u84 84) u109 109),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1773,(R Z6747 u119 119),Z1773,Z1773⟩,⟨Z2719,(R Z7737 u28 28),Z2719,Z2719⟩,(R (R Z4022 u12 12) u76 76)⟩,⟨⟨(R u65 Z843 65),Z5264,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1995 7),Z6888,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),Z4478⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4831 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1172 71),Z5661,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2244,(R Z7124 u88 88),Z2244,Z2244⟩,Z3614⟩,⟨⟨(R u7 Z337 7),Z4931,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1609,(R Z5789 u109 109),Z1609,Z1609⟩,⟨(R u57 Z2509 57),Z7470,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3833⟩,⟨⟨Z689,(R (R Z5130 u84 84) u109 109),Z689,Z689⟩,⟨Z1822,(R Z6782 u88 88),Z1822,Z1822⟩,⟨(R u62 Z2792 62),Z7799,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z4071⟩,⟨⟨(R Z913 u84 84),Z5292,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 Z2069 104),(R Z6922 u28 28),(R u104 Z2069 104),(R u104 Z2069 104)⟩,Z3351,Z4582⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4852 u12 12) u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1341,Z5689,Z1341,Z1341⟩,⟨Z2276,Z7199,Z2276,Z2276⟩,Z3656⟩,⟨⟨(R u65 Z418 65),Z4996,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1692 65),(R Z5823 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2582 u52 52),(R Z7581 u88 88),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3878⟩,⟨⟨(R u71 Z733 71),(R (R Z5166 u84 84) u109 109),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u116 Z1858 116),(R Z6817 u119 119),(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u121 Z2961 121),(R (R Z4159 u84 84) u109 109)⟩,⟨⟨Z969,(R Z5481 u109 109),Z969,Z969⟩,⟨(R u121 Z2112 121),Z6968,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3412,(R (R Z4739 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4744 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z992 u28 28) u52 52),Z5501,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z2131 u109 109),Z6979,(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3425⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4859 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1366 u28 28),Z5700,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2293 u76 76),Z7224,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3671⟩,⟨⟨(R Z436 u89 89),(R Z5004 u109 109),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u65 Z1701 65),Z5838,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2590 116),(R Z7590 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3883⟩,⟨⟨(R u71 Z745 71),(R Z5176 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1871,(R (R Z6829 u28 28) u88 88),Z1871,Z1871⟩,Z3018,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4764 u12 12) u76 76) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1084,Z5606,Z1084,Z1084⟩,⟨Z2194,Z7024,Z2194,Z2194⟩,Z3498⟩,⟨⟨Z294,(R (R (R Z4879 u12 12) u76 76) u109 109),Z294,Z294⟩,⟨(R u90 Z1424 90),Z5732,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2402,Z7299,Z2402,Z2402⟩,Z3756⟩,⟨⟨Z532,(R Z5032 u109 109),Z532,Z532⟩,⟨Z1758,Z6731,Z1758,Z1758⟩,⟨(R u120 (R u116 Z2693 116) 120),(R (R Z7693 u28 28) u88 88),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,(R (R Z3999 u12 12) u76 76)⟩,⟨⟨(R Z805 u76 76),(R Z5250 u109 109),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z6862 u119 119),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,(R Z3069 u127 127),Z4425⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4802 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1135 7),(R Z5630 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2232,Z7078,Z2232,Z2232⟩,Z3546⟩,⟨⟨(R u71 Z326 71),(R Z4911 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u63 Z1563 63),(R Z5764 u109 109),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7437 u88 88),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3789⟩,⟨⟨Z654,(R (R Z5094 u84 84) u109 109),Z654,Z654⟩,⟨Z1791,(R Z6754 u28 28),Z1791,Z1791⟩,⟨(R Z2744 u61 61),(R Z7751 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩,(R (R Z4031 u12 12) u76 76)⟩,⟨⟨(R Z859 u89 89),Z5271,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6893,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z4523 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4838 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1205 u56 56),Z5667,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2253,Z7149,Z2253,Z2253⟩,Z3619⟩,⟨⟨(R u71 Z362 71),(R Z4958 u109 109),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5796,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u121 Z2538 121),Z7497,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3861⟩,⟨⟨Z705,(R Z5138 u84 84),Z705,Z705⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z6796 u28 28),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R Z2848 u56 56),Z7819,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4087⟩,⟨⟨Z928,Z5299,Z928,Z928⟩,⟨(R u104 Z2074 104),Z6933,(R u104 Z2074 104),(R u104 Z2074 104)⟩,Z3359,(R Z4623 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4749 u12 12) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1046,Z5591,Z1046,Z1046⟩,⟨(R Z2159 u46 46),(R Z6986 u88 88),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3441⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4863 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1375,Z5711,Z1375,Z1375⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7241 u88 88),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3707⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z5008,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1712,Z5853,Z1712,Z1712⟩,⟨Z2613,(R (R Z7596 u28 28) u119 119),Z2613,Z2613⟩,(R (R Z3895 u12 12) u76 76)⟩,⟨⟨(R u71 Z751 71),Z5212,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1879,(R Z6840 u28 28),Z1879,Z1879⟩,(R u57 Z3022 57),(R Z4222 u109 109)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4772 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1097,Z5611,Z1097,Z1097⟩,⟨Z2216,Z7045,Z2216,Z2216⟩,Z3506⟩,⟨⟨Z298,(R (R Z4885 u12 12) u76 76),Z298,Z298⟩,⟨(R u93 Z1487 93),Z5738,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u63 Z2411 63),(R Z7356 u28 28),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3760⟩,⟨⟨(R Z541 u76 76),Z5047,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1762,Z6735,Z1762,Z1762⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z7709 u88 88),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,(R (R Z4007 u12 12) u76 76)⟩,⟨⟨(R Z809 u76 76),Z5256,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u110 (R u104 Z1961 104) 110),Z6870,(R u110 (R u104 Z1961 104) 110),(R u110 (R u104 Z1961 104) 110)⟩,(R (R Z3094 u28 28) u64 64),(R Z4439 u109 109)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4809 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1143 7),Z5636,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2237,Z7099,Z2237,Z2237⟩,Z3575⟩,⟨⟨(R u71 Z330 71),(R Z4917 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u93 Z1581 93),Z5770,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u104 Z2485 104),(R Z7447 u28 28),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3806⟩,⟨⟨(R Z676 u46 46),(R Z5117 u84 84),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1813,Z6761,Z1813,Z1813⟩,⟨(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R Z7765 u28 28) u119 119),(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R (R Z2769 u118 118) u119 119) u125 125)⟩,(R (R Z4042 u12 12) u76 76)⟩,⟨⟨Z877,Z5278,Z877,Z877⟩,⟨(R u104 Z2057 104),Z6898,(R u104 Z2057 104),(R u104 Z2057 104)⟩,Z3321,Z4532⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4842 u12 12) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u57 Z1251 57),Z5673,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2264 u12 12),Z7160,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3642⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4983 u109 109),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),Z5802,(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,⟨(R u121 Z2547 121),Z7539,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3866⟩,⟨⟨(R u7 Z714 7),(R Z5144 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u104 Z1849 104),(R Z6807 u88 88),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u57 Z2940 57),(R Z7829 u119 119),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4099⟩,⟨⟨Z943,(R Z5435 u109 109),Z943,Z943⟩,⟨Z2083,Z6940,Z2083,Z2083⟩,Z3376,Z4651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1060 93),Z5596,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2164,(R Z6994 u28 28),Z2164,Z2164⟩,Z3451⟩,⟨⟨Z247,(R (R Z4869 u12 12) u76 76),Z247,Z247⟩,⟨Z1387,Z5718,Z1387,Z1387⟩,⟨(R u126 (R u110 Z2386 110) 126),(R (R Z7256 u28 28) u119 119),(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,Z3713⟩,⟨⟨(R u90 Z485 90),Z5019,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1724,Z6714,Z1724,Z1724⟩,⟨(R u116 Z2642 116),Z7609,(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R (R Z3974 u12 12) u76 76)⟩,⟨⟨Z772,Z5236,Z772,Z772⟩,⟨(R Z1921 u109 109),(R Z6845 u28 28),(R Z1921 u109 109),(R Z1921 u109 109)⟩,(R u57 Z3033 57),Z4232⟩⟩,⟨⟨⟨Z35,(R (R (R Z4776 u12 12) u76 76) u109 109),Z35,Z35⟩,⟨Z1108,(R Z5617 u109 109),Z1108,Z1108⟩,⟨Z2221,Z7060,Z2221,Z2221⟩,Z3515⟩,⟨⟨(R u7 Z317 7),(R (R Z4892 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z5745,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨(R Z2449 u109 109),Z7398,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3776⟩,⟨⟨(R Z620 u29 29),(R Z5062 u84 84),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1767,Z6742,Z1767,Z1767⟩,⟨(R u116 Z2706 116),(R Z7727 u88 88),(R u116 Z2706 116),(R u116 Z2706 116)⟩,(R (R (R Z4018 u12 12) u76 76) u109 109)⟩,⟨⟨(R u1 Z817 1),Z5261,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1990 7),Z6885,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u116 Z3117 116),Z4473⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4828 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1149 7),Z5657,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2241,Z7110,Z2241,Z2241⟩,Z3609⟩,⟨⟨Z334,Z4927,Z334,Z334⟩,⟨(R u93 Z1591 93),Z5779,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u110 (R u104 Z2495 104) 110),Z7464,(R u110 (R u104 Z2495 104) 110),(R u110 (R u104 Z2495 104) 110)⟩,Z3824⟩,⟨⟨Z683,(R Z5122 u84 84),Z683,Z683⟩,⟨Z1817,Z6772,Z1817,Z1817⟩,⟨(R u62 Z2781 62),Z7778,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4051 u84 84)⟩,⟨⟨(R u90 Z908 90),(R Z5287 u109 109),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u120 (R u104 Z2062 104) 120),Z6913,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,Z3337,(R Z4559 u109 109)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4847 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),(R Z5682 u109 109),(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨Z2271,(R Z7192 u28 28),Z2271,Z2271⟩,Z3649⟩,⟨⟨(R u1 Z398 1),Z4987,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u1 Z1666 1),(R Z5818 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2556,(R Z7568 u28 28),Z2556,Z2556⟩,Z3875⟩,⟨⟨(R u7 Z722 7),(R Z5160 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u116 Z1854 116),Z6812,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R (R u57 Z2948 57) u61 61),(R Z4142 u84 84)⟩,⟨⟨(R Z966 u84 84),Z5460,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u57 Z2093 57),(R Z6961 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3386,(R (R Z4734 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z4760 u12 12) u76 76) u84 84) u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1076,Z5601,Z1076,Z1076⟩,⟨Z2177,Z7012,Z2177,Z2177⟩,Z3469⟩,⟨⟨Z269,(R (R Z4874 u12 12) u76 76),Z269,Z269⟩,⟨(R Z1391 u89 89),(R Z5726 u109 109),(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨(R u126 (R u110 Z2393 110) 126),Z7268,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,Z3735⟩,⟨⟨(R Z515 u12 12),Z5025,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1734,(R Z6720 u88 88),Z1734,Z1734⟩,⟨(R u116 Z2649 116),(R Z7639 u88 88),(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R (R Z3983 u12 12) u76 76)⟩,⟨⟨(R Z780 u12 12),Z5242,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1931,Z6852,Z1931,Z1931⟩,(R u121 Z3048 121),Z4322⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4780 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5625 u109 109),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2225,Z7069,Z2225,Z2225⟩,Z3530⟩,⟨⟨(R u71 Z321 71),(R Z4904 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u62 Z1520 62),Z5757,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2453 u109 109) u127 127),Z7415,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3783⟩,⟨⟨(R u93 Z637 93),(R Z5067 u84 84),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1787,Z6748,Z1787,Z1787⟩,⟨Z2722,(R Z7741 u28 28),Z2722,Z2722⟩,(R (R Z4023 u12 12) u76 76)⟩,⟨⟨(R u65 Z847 65),Z5266,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1996 7),Z6889,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u63 Z3231 63),(R Z4482 u109 109)⟩⟩,⟨⟨⟨Z87,(R (R Z4832 u12 12) u76 76),Z87,Z87⟩,⟨Z1193,Z5663,Z1193,Z1193⟩,⟨Z2245,Z7141,Z2245,Z2245⟩,Z3615⟩,⟨⟨(R u7 Z339 7),Z4932,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1614,(R Z5790 u109 109),Z1614,Z1614⟩,⟨(R u57 Z2512 57),Z7476,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3854⟩,⟨⟨(R u110 Z691 110),(R Z5131 u84 84),(R u110 Z691 110),(R u110 Z691 110)⟩,⟨Z1827,(R Z6783 u28 28),Z1827,Z1827⟩,⟨(R u63 Z2836 63),Z7800,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4079⟩,⟨⟨Z917,Z5293,Z917,Z917⟩,⟨(R u120 (R u104 Z2070 104) 120),Z6924,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,Z3352,Z4599⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4853 u12 12) u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1358,Z5691,Z1358,Z1358⟩,⟨Z2285,Z7212,Z2285,Z2285⟩,Z3658⟩,⟨⟨(R u65 Z422 65),Z4998,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1694 65),(R Z5824 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2584 u52 52),(R Z7584 u88 88),(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3879⟩,⟨⟨(R u71 Z736 71),(R (R Z5167 u84 84) u109 109),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u116 (R u104 Z1861 104) 116),(R Z6818 u88 88),(R u116 (R u104 Z1861 104) 116),(R u116 (R u104 Z1861 104) 116)⟩,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R Z4162 u84 84)⟩,⟨⟨Z971,(R Z5482 u109 109),Z971,Z971⟩,⟨(R u121 Z2117 121),(R Z6972 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3413,(R (R Z4740 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4745 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z994 u28 28) u52 52),Z5587,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2136,(R Z6981 u119 119),Z2136,Z2136⟩,Z3427⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4860 u12 12) u76 76) u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1372,Z5703,Z1372,Z1372⟩,⟨(R Z2294 u76 76),(R Z7228 u28 28),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3672⟩,⟨⟨Z440,Z5005,Z440,Z440⟩,⟨(R u65 Z1703 65),Z5839,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2596,(R Z7591 u28 28),Z2596,Z2596⟩,Z3884⟩,⟨⟨(R u71 Z746 71),(R Z5185 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1874,(R Z6832 u88 88),Z1874,Z1874⟩,(R u63 (R u57 Z3019 57) 63),Z4212⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1088,Z5608,Z1088,Z1088⟩,⟨Z2196,(R Z7026 u119 119),Z2196,Z2196⟩,Z3501⟩,⟨⟨Z295,(R (R (R Z4881 u12 12) u76 76) u109 109),Z295,Z295⟩,⟨Z1427,Z5733,Z1427,Z1427⟩,⟨(R u63 Z2404 63),Z7300,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3757⟩,⟨⟨Z535,(R Z5034 u109 109),Z535,Z535⟩,⟨Z1759,Z6732,Z1759,Z1759⟩,⟨(R u116 Z2694 116),(R Z7701 u88 88),(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R (R Z4002 u12 12) u76 76)⟩,⟨⟨(R Z806 u76 76),Z5251,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u104 Z1951 104),Z6863,(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z3071,Z4427⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4803 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1137 7),Z5632,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2233,Z7079,Z2233,Z2233⟩,Z3547⟩,⟨⟨(R u71 Z327 71),(R (R Z4913 u84 84) u109 109),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u63 Z1572 63),(R Z5766 u109 109),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z7440 u88 88),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3801⟩,⟨⟨Z657,(R Z5096 u84 84),Z657,Z657⟩,⟨Z1793,Z6757,Z1793,Z1793⟩,⟨(R Z2745 u61 61),(R (R Z7753 u28 28) u119 119),(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R (R Z4034 u12 12) u76 76)⟩,⟨⟨Z864,Z5272,Z864,Z864⟩,⟨(R u71 Z2016 71),Z6894,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3317,Z4525⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4839 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1206 u56 56),Z5668,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2254,(R Z7151 u119 119),Z2254,Z2254⟩,Z3620⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4979,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1638,Z5797,Z1638,Z1638⟩,⟨(R u121 Z2541 121),Z7508,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3862⟩,⟨⟨(R u7 Z707 7),(R (R Z5140 u84 84) u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u104 Z1845 104),Z6799,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u57 Z2936 57),Z7820,(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z4090 u109 109)⟩,⟨⟨Z938,Z5308,Z938,Z938⟩,⟨(R u120 (R u104 Z2075 104) 120),(R Z6935 u88 88),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,Z3372,(R Z4627 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u93 Z1051 93),Z5592,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R Z2161 u46 46),(R Z6988 u88 88),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3443⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4864 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1376,Z5712,Z1376,Z1376⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7245 u88 88),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3708⟩,⟨⟨(R u90 Z472 90),Z5010,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1714,Z6049,Z1714,Z1714⟩,⟨Z2632,Z7601,Z2632,Z2632⟩,Z3899⟩,⟨⟨Z761,(R Z5214 u109 109),Z761,Z761⟩,⟨Z1894,(R Z6841 u28 28),Z1894,Z1894⟩,(R u63 (R u57 Z3029 57) 63),(R Z4223 u109 109)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4773 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1098,Z5612,Z1098,Z1098⟩,⟨Z2217,Z7049,Z2217,Z2217⟩,Z3509⟩,⟨⟨(R u7 Z304 7),(R (R Z4887 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z5739,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨(R u63 Z2413 63),(R Z7359 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3762⟩,⟨⟨(R Z544 u76 76),Z5052,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1763,(R Z6737 u88 88),Z1763,Z1763⟩,⟨(R u116 Z2700 116),(R Z7712 u88 88),(R u116 Z2700 116),(R u116 Z2700 116)⟩,(R (R Z4010 u12 12) u76 76)⟩,⟨⟨(R Z810 u76 76),Z5258,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u104 Z1963 104),Z6878,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),Z4443⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4811 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1145 7),Z5639,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2238,Z7100,Z2238,Z2238⟩,Z3579⟩,⟨⟨(R u71 Z331 71),(R Z4919 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u93 Z1582 93),Z5772,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2487,(R Z7449 u28 28),Z2487,Z2487⟩,Z3808⟩,⟨⟨(R Z678 u46 46),(R Z5118 u84 84),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1814,(R Z6763 u119 119),Z1814,Z1814⟩,⟨(R (R Z2771 u119 119) u125 125),(R (R Z7767 u28 28) u119 119),(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩,(R (R Z4043 u12 12) u76 76)⟩,⟨⟨(R u90 Z895 90),Z5280,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u104 Z2058 104),(R Z6900 u119 119),(R u104 Z2058 104),(R u104 Z2058 104)⟩,Z3323,Z4537⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4843 u12 12) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u90 Z1328 90),Z5676,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2267 u12 12),Z7167,(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3644⟩,⟨⟨Z387,Z4984,Z387,Z387⟩,⟨(R (R (R Z1658 u88 88) u94 94) u128 128),Z5807,(R (R (R Z1658 u88 88) u94 94) u128 128),(R (R (R Z1658 u88 88) u94 94) u128 128)⟩,⟨(R u121 Z2548 121),Z7542,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3868⟩,⟨⟨(R u7 Z716 7),(R Z5146 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u116 (R u104 Z1850 104) 116),(R Z6808 u28 28),(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨(R u57 Z2941 57),Z7837,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4107⟩,⟨⟨Z956,Z5444,Z956,Z956⟩,⟨(R u57 Z2086 57),Z6942,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3382,Z4659⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1064 93),Z5598,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u110 Z2169 110),Z7003,(R u110 Z2169 110),(R u110 Z2169 110)⟩,Z3452⟩,⟨⟨Z263,(R (R Z4870 u12 12) u76 76),Z263,Z263⟩,⟨(R Z1388 u89 89),Z5720,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨(R u126 (R u110 Z2388 110) 126),Z7261,(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,Z3725⟩,⟨⟨(R u90 Z486 90),(R Z5021 u109 109),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1726,Z6715,Z1726,Z1726⟩,⟨(R u116 Z2643 116),Z7614,(R u116 Z2643 116),(R u116 Z2643 116)⟩,(R (R (R Z3978 u12 12) u76 76) u84 84)⟩,⟨⟨Z774,Z5237,Z774,Z774⟩,⟨(R Z1922 u109 109),(R (R Z6847 u28 28) u119 119),(R Z1922 u109 109),(R Z1922 u109 109)⟩,(R u57 Z3034 57),Z4239⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4777 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1123 u88 88) u94 94),Z5618,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2222,Z7061,Z2222,Z2222⟩,Z3519⟩,⟨⟨(R u71 Z318 71),(R (R Z4894 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),Z5748,(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z7400 u88 88),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3778⟩,⟨⟨(R Z625 u29 29),(R Z5063 u84 84),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1770,Z6744,Z1770,Z1770⟩,⟨(R u120 (R u116 Z2709 116) 120),(R (R Z7729 u88 88) u119 119),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,(R (R (R Z4019 u12 12) u76 76) u109 109)⟩,⟨⟨(R u1 Z823 1),Z5262,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1992 7),Z6886,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z3120 u122 122) u128 128),Z4474⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4829 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1167 71),Z5658,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2242,(R Z7120 u88 88),Z2242,Z2242⟩,Z3611⟩,⟨⟨(R u7 Z335 7),(R Z4929 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1604 u127 127),Z5781,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u104 Z2498 104),Z7465,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3825⟩,⟨⟨(R u110 Z685 110),(R Z5127 u84 84),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨Z1818,Z6779,Z1818,Z1818⟩,⟨(R u62 Z2789 62),Z7791,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z4055⟩,⟨⟨Z909,(R Z5288 u109 109),Z909,Z909⟩,⟨(R u120 (R u104 Z2064 104) 120),Z6919,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,Z3339,Z4567⟩⟩,⟨⟨⟨Z164,(R (R Z4849 u12 12) u76 76),Z164,Z164⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R Z5685 u109 109),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨Z2273,Z7194,Z2273,Z2273⟩,Z3651⟩,⟨⟨(R u1 Z401 1),Z4991,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u1 Z1672 1),(R Z5819 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2560,(R (R Z7578 u28 28) u88 88),Z2560,Z2560⟩,Z3876⟩,⟨⟨(R u7 Z723 7),(R Z5163 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u104 Z1855 104),Z6814,(R u104 Z1855 104),(R u104 Z1855 104)⟩,(R u121 Z2955 121),(R Z4151 u84 84)⟩,⟨⟨(R Z967 u84 84),Z5466,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u57 Z2095 57),Z6964,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3388,(R (R Z4736 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1077,Z5602,Z1077,Z1077⟩,⟨(R u110 Z2180 110),Z7016,(R u110 Z2180 110),(R u110 Z2180 110)⟩,Z3470⟩,⟨⟨Z270,(R (R (R Z4876 u12 12) u76 76) u109 109),Z270,Z270⟩,⟨Z1392,(R Z5727 u109 109),Z1392,Z1392⟩,⟨(R u126 (R u110 Z2394 110) 126),Z7275,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,Z3737⟩,⟨⟨(R Z517 u12 12),(R Z5029 u109 109),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1740,(R Z6721 u28 28),Z1740,Z1740⟩,⟨Z2655,(R Z7644 u28 28),Z2655,Z2655⟩,(R (R Z3990 u12 12) u76 76)⟩,⟨⟨(R Z783 u12 12),Z5243,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R Z1945 u40 40) u46 46),Z6856,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,(R u121 Z3058 121),Z4334⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4782 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),(R Z5626 u109 109),(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨Z2226,(R Z7071 u88 88),Z2226,Z2226⟩,Z3531⟩,⟨⟨(R u71 Z322 71),(R Z4908 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1521 u26 26) u29 29),Z5759,(R (R Z1521 u26 26) u29 29),(R (R Z1521 u26 26) u29 29)⟩,⟨Z2454,Z7416,Z2454,Z2454⟩,Z3784⟩,⟨⟨(R Z647 u109 109),(R Z5069 u84 84),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1788,Z6749,Z1788,Z1788⟩,⟨Z2735,(R Z7744 u28 28),Z2735,Z2735⟩,(R (R Z4026 u12 12) u76 76)⟩,⟨⟨(R u65 Z849 65),Z5268,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1997 7),(R Z6890 u88 88),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z4494⟩⟩,⟨⟨⟨Z88,(R (R Z4833 u12 12) u76 76),Z88,Z88⟩,⟨Z1194,(R Z5664 u109 109),Z1194,Z1194⟩,⟨Z2247,Z7145,Z2247,Z2247⟩,Z3616⟩,⟨⟨(R u7 Z340 7),Z4933,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5791 u109 109),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u57 Z2515 57),Z7483,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3858⟩,⟨⟨(R u110 Z693 110),(R Z5132 u84 84),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨Z1833,Z6785,Z1833,Z1833⟩,⟨(R u63 Z2840 63),Z7805,(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z4082⟩,⟨⟨Z919,Z5294,Z919,Z919⟩,⟨(R u104 Z2071 104),Z6925,(R u104 Z2071 104),(R u104 Z2071 104)⟩,Z3353,Z4602⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4854 u12 12) u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1362 u28 28),Z5693,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2289,(R Z7217 u28 28),Z2289,Z2289⟩,Z3663⟩,⟨⟨(R u65 Z424 65),Z5000,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1695 65),(R Z5828 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2585,(R (R Z7587 u88 88) u119 119),Z2585,Z2585⟩,Z3880⟩,⟨⟨(R u71 Z739 71),(R (R Z5170 u84 84) u109 109),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u104 Z1862 104),(R Z6819 u28 28),(R u104 Z1862 104),(R u104 Z1862 104)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4163 u84 84)⟩,⟨⟨Z973,(R Z5486 u109 109),Z973,Z973⟩,⟨(R u121 Z2119 121),Z6973,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3415,(R (R Z4741 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25332 ok25332)
