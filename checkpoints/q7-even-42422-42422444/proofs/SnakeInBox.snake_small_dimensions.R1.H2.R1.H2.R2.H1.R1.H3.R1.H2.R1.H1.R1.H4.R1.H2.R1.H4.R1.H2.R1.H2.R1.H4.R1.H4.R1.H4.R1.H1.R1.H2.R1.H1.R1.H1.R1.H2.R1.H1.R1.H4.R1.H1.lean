import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s34627 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375481) (lf 90117) (lf 90117)) (node (lf 106113677893777) (lf 9371927859933582409756) (lf 106113677893777) (lf 106113677893777)) (node (lf 50032947060803) (lf 981890278594658368) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129454243941) (lf 1130512369530224682) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 81000833945388945089052676) (lf 1080962875676033076) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 102266125508770) (lf 1008900881645305900) (lf 102266125508770) (lf 102266125508770)) (node (lf 101553901350691461298454544) (lf 1080976068808933452) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 679987) (lf 7305766411889671651336) (lf 679987) (lf 679987))) (node (node (lf 99516071190675) (lf 1035947770123173978) (lf 99516071190675) (lf 99516071190675)) (node (lf 1098977826827436180) (lf 7084387493895012302902) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526963769431) (lf 1144040757645852772) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260675) (lf 8781587010278994346006) (lf 3260675) (lf 3260675))) (node (node (lf 972865490711117960) (lf 83569595187224) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12953567392) (lf 864793389747929146) (lf 12953567392) (lf 12953567392)) (node (lf 140202833862875) (lf 1130512368053829652) (lf 140202833862875) (lf 140202833862875)) (lf 3309887))) (node (node (node (lf 1335443) (lf 116557292929035) (lf 1335443) (lf 1335443)) (node (lf 6644097059) (lf 8043591158634331406380) (lf 6644097059) (lf 6644097059)) (node (lf 119860593516738) (lf 1144019866924957760) (lf 119860593516738) (lf 119860593516738)) (node (lf 61030076604459) (lf 1130517868833275972) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 385055) (lf 1080963975187660854) (lf 385055) (lf 385055)) (node (lf 7449600047) (lf 8264961099116549947444) (lf 7449600047) (lf 7449600047)) (node (lf 6107619411) (lf 1144030862041235540) (lf 6107619411) (lf 6107619411)) (node (lf 1728691) (lf 8191327221019652587528) (lf 1728691) (lf 1728691))) (node (node (lf 7822230220957885309060) (lf 131950455947370) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3691421721) (lf 8265006136212335362102) (lf 3691421721) (lf 3691421721)) (node (lf 119311441764505) (lf 1144046255204139120) (lf 119311441764505) (lf 119311441764505)) (node (lf 3244303) (lf 7305766428382346068006) (lf 3244303) (lf 3244303))) (node (node (lf 102265051635858) (lf 9371909843336049639448) (lf 102265051635858) (lf 102265051635858)) (node (lf 55530505183301) (lf 9371900854828492554298) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332287299617) (lf 1130517865746268182) (lf 53332287299617) (lf 53332287299617)) (lf 3195211))) (node (node (node (lf 11074117765) (lf 810733703893778460) (lf 11074117765) (lf 11074117765)) (node (lf 10847144912193109417990) (lf 8043645201829859950636) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 990906280989720716) (lf 119853479051336) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 69826572574823) (lf 1130525566220091472) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5436088337) (lf 981890280943468608) (lf 5436088337) (lf 5436088337)) (node (lf 1581229) (lf 963869282075738164) (lf 1581229) (lf 1581229)) (node (lf 9003002018649834406084) (lf 1144031961552978006) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114783927) (lf 8191029990041315360788) (lf 17114783927) (lf 17114783927))) (node (node (lf 1253401) (lf 774702706844860440) (lf 1253401) (lf 1253401)) (node (lf 1414162721943142426) (lf 8265096208204882935862) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 121510733373595) (lf 1130525561388253192) (lf 121510733373595) (lf 121510733373595)) (node (lf 3375389) (lf 7674737351848366751806) (lf 3375389) (lf 3375389))) (node (node (lf 86322065875085) (lf 774704902646890524) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217821735768159698950) (lf 1080966172667314234) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1013431976714764448) (lf 1130534358689366042) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3490135))) (node (node (node (lf 79791760533807327459983364) (lf 1008900883591462956) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1400875) (lf 918828889097732140) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 8053932104) (lf 13893198023) (lf 13893198023)) (node (lf 1144046262788341934) (lf 7010438362724686807048) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10134659219) (lf 963886877550231636) (lf 10134659219) (lf 10134659219)) (node (lf 3959840787) (lf 981883681927544884) (lf 3959840787) (lf 3959840787)) (node (lf 119311441649815) (lf 1080983765390327898) (lf 119311441649815) (lf 119311441649815)) (node (lf 1720444884563640382) (lf 7305658333195195957270) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 5972959257) (lf 837753098406936600) (lf 5972959257) (lf 5972959257)) (node (lf 106115691405495) (lf 1035927976699265078) (lf 106115691405495) (lf 106115691405495)) (node (lf 14832738461) (lf 1130514566540247052) (lf 14832738461) (lf 14832738461)) (node (lf 3244331) (lf 8191327255104513048646) (lf 3244331) (lf 3244331))) (node (node (lf 6375596055) (lf 9371783744745506291740) (lf 6375596055) (lf 6375596055)) (node (lf 57729259986953) (lf 1035933474257174592) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731273252903) (lf 1130514568150859812) (lf 57731273252903) (lf 57731273252903)) (lf 3514795)))) (node (node (node (node (lf 548875) (lf 3473785) (lf 548875) (lf 548875)) (node (lf 123708011454617) (lf 85769960849436) (lf 123708011454617) (lf 123708011454617)) (node (lf 99739700883462732043010058) (lf 1008911876358930496) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129454243913) (lf 1130525563669954602) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 112710479126669) (lf 837769595309211702) (lf 112710479126669) (lf 112710479126669)) (node (lf 3020251173) (lf 1080958476085919788) (lf 3020251173) (lf 3020251173)) (node (lf 132506252353741) (lf 963886876543598676) (lf 132506252353741) (lf 132506252353741)) (node (lf 2007267) (lf 7305793433487435923464) (lf 2007267) (lf 2007267))) (node (node (lf 117108525703317) (lf 123154362826848) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228309015) (lf 8043618185729653817398) (lf 4228309015) (lf 4228309015)) (node (lf 66526426882073) (lf 131949449314404) (lf 66526426882073) (lf 66526426882073)) (node (lf 3514795) (lf 7010483408616565243930) (lf 3514795) (lf 3514795))) (node (node (lf 50029725442067) (lf 8265060162915189489688) (lf 50029725442067) (lf 50029725442067)) (node (lf 5033746499) (lf 102261292859450) (lf 5033746499) (lf 5033746499)) (node (lf 122610245099727) (lf 1103500665894404116) (lf 122610245099727) (lf 122610245099727)) (lf 3547567))) (node (node (node (lf 1089541) (lf 837753102634795032) (lf 1089541) (lf 1089541)) (node (lf 15235113123) (lf 8855247897879028072492) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921869) (lf 112156897542216) (lf 44535388921869) (lf 44535388921869)) (node (lf 876645) (lf 1130514570432561222) (lf 876645) (lf 876645))) (node (node (lf 1433745) (lf 954865384644313146) (lf 1433745) (lf 1433745)) (node (lf 1958063) (lf 837768493448773684) (lf 1958063) (lf 1958063)) (node (lf 14295916691) (lf 8486484176279750525014) (lf 14295916691) (lf 14295916691)) (node (lf 2023543) (lf 8559964867118130970636) (lf 2023543) (lf 2023543))) (node (node (lf 84023517438318590189256710) (lf 1144046255808168048) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8120623129) (lf 100062269603894) (lf 8120623129) (lf 8120623129)) (node (lf 1008925627905638552) (lf 1130485978969063432) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3178773) (lf 8560145025396877279270) (lf 3178773) (lf 3178773))) (node (node (lf 119859250946194) (lf 1008889886126374936) (lf 119859250946194) (lf 119859250946194)) (node (lf 117111747289221) (lf 963872581952913466) (lf 117111747289221) (lf 117111747289221)) (node (lf 1585320401054597152) (lf 1130534358420930582) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3244369))) (node (node (node (lf 13221798021) (lf 954848891969896476) (lf 13221798021) (lf 13221798021)) (node (lf 15503646887) (lf 9371810775139363586092) (lf 15503646887) (lf 15503646887)) (node (lf 6376005711) (lf 1144034160575987784) (lf 6376005711) (lf 6376005711)) (node (lf 69826438324271) (lf 1130531064315183192) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14026940557) (lf 1080969472745799744) (lf 14026940557) (lf 14026940557)) (node (lf 16174817453) (lf 1080962874132201524) (lf 16174817453) (lf 16174817453)) (node (lf 1761367) (lf 1008926171352268890) (lf 1761367) (lf 1761367)) (node (lf 1144050110474928310) (lf 8560145015501272629268) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 18143619768329) (lf 8264952076524132401176) (lf 18143619768329) (lf 18143619768329)) (node (lf 1126004372998078618) (lf 9371900852629469298742) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9224371956933029609626) (lf 1130484879725854732) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3522845) (lf 8560262132181328658494) (lf 3522845) (lf 3522845))) (node (node (lf 990879889489084564) (lf 6863008536317934354460) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1035941177349128326) (lf 8855473085556978401338) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 6913040483) (lf 1130507970812559392) (lf 6913040483) (lf 6913040483)) (lf 3473755))) (node (node (node (lf 684626317392527492) (lf 1144008872412823596) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 32438747488291) (lf 954857686116761644) (lf 32438747488291) (lf 32438747488291)) (node (lf 16040714439) (lf 954875279242330188) (lf 16040714439) (lf 16040714439)) (node (lf 1144045712428351662) (lf 7969669054559328321544) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10403111059) (lf 1035944471588290644) (lf 10403111059) (lf 10403111059)) (node (lf 12148170899) (lf 1008905280631341108) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571270) (lf 123152416669792) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204310257855) (lf 7231979443291280621590) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 119307280507029) (lf 837753100688637976) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015911309487) (lf 1144014369366769718) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332690034767) (lf 1130534357749841932) (lf 53332690034767) (lf 53332690034767)) (node (lf 3522869) (lf 8560262142076933308496) (lf 3522869) (lf 3522869))) (node (node (lf 35736342732825) (lf 864776898415689756) (lf 35736342732825) (lf 35736342732825)) (node (lf 57730333745221) (lf 1144019866924679232) (lf 57730333745221) (lf 57730333745221)) (node (lf 108203214755541699262988326) (lf 1130534359360454692) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3441003)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1008911880453062808) (lf 85769960898588) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 113813212455107) (lf 105560230625344) (lf 113813212455107) (lf 113813212455107)) (node (lf 66527500738633) (lf 1130512370872401982) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 918820095555379332) (lf 963870384875814966) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11611185293) (lf 1080958476085968940) (lf 11611185293) (lf 11611185293)) (node (lf 1080987069898670284) (lf 1008922872817385556) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 2023651) (lf 8560172030501967134728) (lf 2023651) (lf 2023651))) (node (node (lf 117108525670533) (lf 126452897726564) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015642742935) (lf 837769593363054646) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426865737) (lf 126451891126374) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260681) (lf 7231979448788838760480) (lf 3260681) (lf 3260681))) (node (node (lf 50031738707987) (lf 7896161310237346398232) (lf 50031738707987) (lf 50031738707987)) (node (lf 15235326147) (lf 1144016568389795898) (lf 15235326147) (lf 15235326147)) (node (lf 1008928926708973774) (lf 1130488178931875862) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3211591))) (node (node (node (lf 4630585349) (lf 963853892201398296) (lf 4630585349) (lf 4630585349)) (node (lf 10773132750418740527108) (lf 8043600165833586163756) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 114912724082829) (lf 1008922871206674504) (lf 114912724082829) (lf 114912724082829)) (node (lf 925773) (lf 1130531063107223622) (lf 925773) (lf 925773))) (node (node (lf 1695919) (lf 102261695397895) (lf 1695919) (lf 1695919)) (node (lf 12819226791) (lf 7822284277342989189172) (lf 12819226791) (lf 12819226791)) (node (lf 14698569923) (lf 1008923972329013334) (lf 14698569923) (lf 14698569923)) (node (lf 8121147447) (lf 7969849200743446724620) (lf 8121147447) (lf 8121147447))) (node (node (lf 100615582834835) (lf 702645109585575960) (lf 100615582834835) (lf 100615582834835)) (node (lf 8120705049) (lf 7896125297933001785398) (lf 8120705049) (lf 8120705049)) (node (lf 1794139) (lf 1130494775062216712) (lf 1794139) (lf 1794139)) (node (lf 3227927) (lf 8191327237512327004198) (lf 3227927) (lf 3227927))) (node (node (lf 15944730714125) (lf 9371954879332323426328) (lf 15944730714125) (lf 15944730714125)) (node (lf 116561454579844) (lf 8486484160886587736122) (lf 116561454579844) (lf 116561454579844)) (node (lf 123710025179345) (lf 1130496975293464602) (lf 123710025179345) (lf 123710025179345)) (lf 3424597))) (node (node (node (lf 319495) (lf 85770967531548) (lf 319495) (lf 319495)) (node (lf 15637733541) (lf 981879282807144492) (lf 15637733541) (lf 15637733541)) (node (lf 7449731147) (lf 123153356161096) (lf 7449731147) (lf 7449731147)) (node (lf 110621361574202983892762670) (lf 1130534363923857512) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1319057) (lf 117656804573256) (lf 1319057) (lf 1319057)) (node (lf 1974417) (lf 918833287144243252) (lf 1974417) (lf 1974417)) (node (lf 52232641372183) (lf 1080983764853358682) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056411) (lf 5903651740395191353366) (lf 2056411) (lf 2056411))) (node (node (lf 48929945346057) (lf 7084369463003828371480) (lf 48929945346057) (lf 48929945346057)) (node (lf 35738356244535) (lf 963870382929657910) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832853205) (lf 1130491476795719692) (lf 14832853205) (lf 14832853205)) (node (lf 3178789) (lf 8560181070686570725444) (lf 3178789) (lf 3178789))) (node (node (lf 2214846491) (lf 819740902141902876) (lf 2214846491) (lf 2214846491)) (node (lf 48933166964805) (lf 1144016568390074426) (lf 48933166964805) (lf 48933166964805)) (node (lf 15504007331) (lf 1130522264463933472) (lf 15504007331) (lf 15504007331)) (lf 3211615))) (node (node (node (lf 614411) (lf 98965106786356) (lf 614411) (lf 614411)) (node (lf 90068884532267570048622602) (lf 9371909854331165917228) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 53331750395977) (lf 1008918474770874444) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192074449) (lf 7231844327605877866504) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1220629) (lf 1144030862645379156) (lf 1220629) (lf 1220629)) (node (lf 12550824099) (lf 98964100382772) (lf 12550824099) (lf 12550824099)) (node (lf 9076798002144061472918) (lf 1080987063388291168) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1148555360443547838) (lf 8191210135125922136086) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 119307817394325) (lf 7822284261949826400280) (lf 119307817394325) (lf 119307817394325)) (node (lf 1144019871287689398) (lf 1080963973644107830) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 69825364418639) (lf 1130491477332590612) (lf 69825364418639) (lf 69825364418639)) (lf 3359035)) (node (node (lf 53330676293657) (lf 1080949679992668188) (lf 53330676293657) (lf 53330676293657)) (node (lf 48933703852041) (lf 7896161332227578953792) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407143297191) (lf 1130514568285077542) (lf 131407143297191) (lf 131407143297191)) (lf 3309935)))) (node (node (node (node (lf 1597573) (lf 3441023) (lf 1597573) (lf 1597573)) (node (lf 2617548835) (lf 7084360466799689891884) (lf 2617548835) (lf 2617548835)) (node (lf 981897982156300482) (lf 1035933474525855808) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 7449960547) (lf 1130525565012131902) (lf 7449960547) (lf 7449960547))) (node (node (lf 253969) (lf 1035927978913873974) (lf 253969) (lf 253969)) (node (lf 4228243499) (lf 6863008549512073887796) (lf 4228243499) (lf 4228243499)) (node (lf 1080987069898653840) (lf 116556286427220) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2056403) (lf 8560181037701221892104) (lf 2056403) (lf 2056403))) (node (node (lf 7822122132367603810436) (lf 1080990363466727526) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1107986125593821334) (lf 864791188845625398) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332287234073) (lf 1144040757646000230) (lf 53332287234073) (lf 53332287234073)) (node (lf 3244301) (lf 8191327234213792120864) (lf 3244301) (lf 3244301))) (node (node (lf 85232590957989897410068490) (lf 954846691940007960) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235375299) (lf 8855355991966666555450) (lf 15235375299) (lf 15235375299)) (node (lf 1144036915530088654) (lf 1130496975025029142) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3342663))) (node (node (node (lf 9463472261) (lf 1035911486239457304) (lf 9463472261) (lf 9463472261)) (node (lf 810742502000967812) (lf 8855256905078282829868) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 121509793800333) (lf 116556286296136) (lf 121509793800333) (lf 121509793800333)) (node (lf 630829) (lf 1130525565817438282) (lf 630829) (lf 630829))) (node (node (lf 2214731789) (lf 1144016568994218042) (lf 2214731789) (lf 2214731789)) (node (lf 16174669997) (lf 864790091213045812) (lf 16174669997) (lf 16174669997)) (node (lf 1531272257522515988) (lf 1035945569153761366) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 7986798679) (lf 8191327223218675843084) (lf 7986798679) (lf 7986798679))) (node (node (lf 963853893275631750) (lf 702645112806801432) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638576050203) (lf 918834386655871030) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297154224209946) (lf 1130512367248523272) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195163) (lf 8191327239711350259754) (lf 3195163) (lf 3195163))) (node (node (lf 1279038238836817932) (lf 1143997876692353048) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 56630687883331) (lf 9371927876426256826426) (lf 56630687883331) (lf 56630687883331)) (node (lf 123709890961569) (lf 1130514567479771162) (lf 123709890961569) (lf 123709890961569)) (lf 3359063))) (node (node (node (lf 1368199) (lf 810742499986800684) (lf 1368199) (lf 1368199)) (node (lf 1908901) (lf 94565114118188) (lf 1908901) (lf 1908901)) (node (lf 14027448523) (lf 8053882952) (lf 14027448523) (lf 14027448523)) (node (lf 140203907735759) (lf 7305577260705321746440) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1543675923) (lf 131950455947336) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 954862084163272756) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215052822) (lf 9371981937213971415130) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16779215068) (lf 7674566193072293806102) (lf 16779215068) (lf 16779215068))) (node (node (lf 1677893641) (lf 819738701776470040) (lf 1677893641) (lf 1677893641)) (node (lf 69823216705583) (lf 9371927874227233570870) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101305037) (lf 1130496974353940492) (lf 15101305037) (lf 15101305037)) (node (lf 3227943) (lf 8560262135479863541828) (lf 3227943) (lf 3227943))) (node (node (lf 2080595991) (lf 8043618171436002656284) (lf 2080595991) (lf 2080595991)) (node (lf 57729796874311) (lf 954868679756546112) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892455) (lf 1130494776941264932) (lf 1892455) (lf 1892455)) (lf 3375457))) (node (node (node (lf 24740957888517) (lf 981883683873701940) (lf 24740957888517) (lf 24740957888517)) (node (lf 102816082649251) (lf 981879283881033772) (lf 102816082649251) (lf 102816082649251)) (node (lf 53331750363153) (lf 112158239916108) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507124957392) (lf 8560009900915381501960) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 46731190509573) (lf 1035945571099918422) (lf 46731190509573) (lf 46731190509573)) (node (lf 1387137825643986964) (lf 1080962874132480052) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 48934106603593) (lf 1144037459111116896) (lf 48934106603593) (lf 48934106603593)) (node (lf 3187075) (lf 7674728322658879438870) (lf 3187075) (lf 3187075))) (node (node (lf 7969714099905612644488) (lf 9371810764144247308312) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1581121) (lf 9372026953419035902006) (lf 1581121) (lf 1581121)) (node (lf 105785658228184424395685918) (lf 1103486372243030036) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3506491)) (node (node (lf 87046201075363972919787536) (lf 954848889621086236) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 99135754527523827993837576) (lf 954868682172563520) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 9076843046387410583718) (lf 1130531060959739942) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3424627))))) (node (node (node (node (node (lf 155653) (lf 3408249) (lf 155653) (lf 155653)) (node (lf 123705863938193) (lf 1035913683048103964) (lf 123705863938193) (lf 123705863938193)) (node (lf 58829979623499) (lf 8486484164185122619456) (lf 58829979623499) (lf 58829979623499)) (node (lf 66527500755045) (lf 1130514568553513002) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 81000834017446539126980612) (lf 98965107179572) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 102266259726498) (lf 1008900882584829996) (lf 102266259726498) (lf 102266259726498)) (node (lf 123709085573325) (lf 9372026965513663807564) (lf 123709085573325) (lf 123709085573325)) (node (lf 1666396739890462770) (lf 7674701293364533772296) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 99516339626131) (lf 119855827992666) (lf 99516339626131) (lf 99516339626131)) (node (lf 134152566636692) (lf 7527109351664846848054) (lf 134152566636692) (lf 134152566636692)) (node (lf 53332287348761) (lf 131948912394340) (lf 53332287348761) (lf 53332287348761)) (node (lf 3318163) (lf 8191327228716233981974) (lf 3318163) (lf 3318163))) (node (node (lf 1269787) (lf 83570937364504) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 864793390150582330) (lf 1597507) (lf 1597507)) (node (lf 123710025162959) (lf 1130514567077117972) (lf 123710025162959) (lf 123710025162959)) (lf 3350935))) (node (node (node (lf 1597587) (lf 774702707851493400) (lf 1597587) (lf 1597587)) (node (lf 11208532131) (lf 8264952087519248678956) (lf 11208532131) (lf 11208532131)) (node (lf 1679437) (lf 1080969471739166784) (lf 1679437) (lf 1679437)) (node (lf 58830516477995) (lf 1130522266879852612) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 647199) (lf 100064618807350) (lf 647199) (lf 647199)) (node (lf 1433771) (lf 819754094939258932) (lf 1433771) (lf 1433771)) (node (lf 14430150867) (lf 1080980466855444564) (lf 14430150867) (lf 14430150867)) (node (lf 9224480056518695862450) (lf 8560262102494514708488) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1237015) (lf 9060679786) (lf 1237015) (lf 1237015)) (node (lf 8120623157) (lf 864791190724673590) (lf 8120623157) (lf 8120623157)) (node (lf 123709622509721) (lf 1130480481410842632) (lf 123709622509721) (lf 123709622509721)) (node (lf 3260687) (lf 7674701309857208188966) (lf 3260687) (lf 3260687))) (node (node (lf 119857237680274) (lf 8265123213309972791320) (lf 119857237680274) (lf 119857237680274)) (node (lf 55531042054213) (lf 8043744288718243676218) (lf 55531042054213) (lf 55531042054213)) (node (lf 1585320401457315920) (lf 1130522263792844822) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3244363))) (node (node (node (lf 13221601413) (lf 819740903148535836) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 8265006130714777223212) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1695823) (lf 1035947767908483144) (lf 1695823) (lf 1695823)) (node (lf 69826438324327) (lf 1130531063778312272) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 9731940489) (lf 105562176782400) (lf 9731940489) (lf 9731940489)) (node (lf 1417361) (lf 1008905279020531764) (lf 1417361) (lf 1417361)) (node (lf 9003002018649834406036) (lf 8486511200076538052698) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577781975) (lf 7010456383720266088468) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143619768341) (lf 810731500642664472) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015911211163) (lf 954863183272247350) (lf 105015911211163) (lf 105015911211163)) (node (lf 120410684874907) (lf 1130531058946473992) (lf 120410684874907) (lf 120410684874907)) (node (lf 3391773) (lf 7969885257028256448574) (lf 3391773) (lf 3391773))) (node (node (lf 121506572230805) (lf 810733699665920028) (lf 121506572230805) (lf 121506572230805)) (node (lf 127007486173379) (lf 102262635266106) (lf 127007486173379) (lf 127007486173379)) (node (lf 1013431976714698912) (lf 1130493677161185312) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3359067))) (node (node (node (lf 9740205138888510980100) (lf 94567060504620) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 32438747504683) (lf 8855355984270085161004) (lf 32438747504683) (lf 32438747504683)) (node (lf 14966972619) (lf 139646433312840) (lf 14966972619) (lf 14966972619)) (node (lf 1080995317645164718) (lf 7231799291609604079624) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10403094675) (lf 981901276059746388) (lf 10403094675) (lf 10403094675)) (node (lf 12282405043) (lf 9371927873127721943092) (lf 12282405043) (lf 12282405043)) (node (lf 135804653068487) (lf 9372026973210245202010) (lf 135804653068487) (lf 135804653068487)) (node (lf 1720444884563509310) (lf 8191102048734865047574) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 5972893705) (lf 7527109335172172431384) (lf 5972893705) (lf 5972893705)) (node (lf 140200686117051) (lf 100062672486454) (lf 140200686117051) (lf 140200686117051)) (node (lf 8265136760400524181660) (lf 1130517865075179532) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3260715) (lf 8560262136579375169606) (lf 3260715) (lf 3260715))) (node (node (lf 6375858207) (lf 864776895194464284) (lf 6375858207) (lf 6375858207)) (node (lf 48933703852101) (lf 105560230395968) (lf 48933703852101) (lf 48933703852101)) (node (lf 56631493189671) (lf 1130517866685792292) (lf 56631493189671) (lf 56631493189671)) (lf 3391845)))) (node (node (node (node (lf 286739) (lf 3506553) (lf 286739) (lf 286739)) (node (lf 123708011454609) (lf 1144000075715608604) (lf 123708011454609) (lf 123708011454609)) (node (lf 99740291179273090748661770) (lf 1008911876761583680) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66527500755017) (lf 1130531061228175402) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 112711552835717) (lf 864791193073483830) (lf 112711552835717) (lf 112711552835717)) (node (lf 1351104630041640972) (lf 94566053871660) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 123709085556881) (lf 981901274113589332) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007251) (lf 7674728314962298044424) (lf 2007251) (lf 2007251))) (node (node (lf 99516071190661) (lf 1080987064931844192) (lf 99516071190661) (lf 99516071190661)) (node (lf 3691307031) (lf 8264979114614571089974) (lf 3691307031) (lf 3691307031)) (node (lf 53332287332425) (lf 1144046255204073572) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178761) (lf 7969849208440028119066) (lf 3178761) (lf 3178761))) (node (node (lf 50031738724379) (lf 918817893578801176) (lf 50031738724379) (lf 50031738724379)) (node (lf 13356277955) (lf 1035930175722291258) (lf 13356277955) (lf 13356277955)) (node (lf 140202699612375) (lf 1103503964429336596) (lf 140202699612375) (lf 140202699612375)) (lf 3178821))) (node (node (node (lf 872488965) (lf 864774700399067160) (lf 872488965) (lf 872488965)) (node (lf 8338730055520019054755) (lf 9371756731943835041836) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5167996941) (lf 112157300195400) (lf 5167996941) (lf 5167996941)) (node (lf 876621) (lf 1130517868967493702) (lf 876621) (lf 876621))) (node (node (lf 1695889) (lf 963872583899070522) (lf 1695889) (lf 1695889)) (node (lf 11745452199) (lf 837768493851426868) (lf 11745452199) (lf 11745452199)) (node (lf 14698602707) (lf 981902373625217110) (lf 14698602707) (lf 14698602707)) (node (lf 8523817079) (lf 7010456379322219577356) (lf 8523817079) (lf 8523817079))) (node (node (lf 84023517546404981246148614) (lf 139647037456504) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362510361) (lf 100062672257078) (lf 4362510361) (lf 4362510361)) (node (lf 119311374647448) (lf 1130488177992351752) (lf 119311374647448) (lf 119311374647448)) (node (lf 3195157) (lf 7969885243834116915238) (lf 3195157) (lf 3195157))) (node (node (lf 1286173) (lf 1008889886529028120) (lf 1286173) (lf 1286173)) (node (lf 116561924366530) (lf 9371909862027747311674) (lf 116561924366530) (lf 116561924366530)) (node (lf 123710025212121) (lf 1130491477735243802) (lf 123710025212121) (lf 123710025212121)) (lf 3342673))) (node (node (node (lf 1105927) (lf 963856091224653852) (lf 1105927) (lf 1105927)) (node (lf 8486322024707295297670) (lf 918828887084433452) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449747535) (lf 123152013983816) (lf 7449747535) (lf 7449747535)) (node (lf 69826438291535) (lf 1130534362850115672) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10805715081) (lf 105562176946240) (lf 10805715081) (lf 10805715081)) (node (lf 16174653585) (lf 98964100153396) (lf 16174653585) (lf 16174653585)) (node (lf 52232775721031) (lf 9371954915616207143002) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121032793) (lf 7305793440084505690132) (lf 8121032793) (lf 8121032793))) (node (node (lf 2214797335) (lf 810731502521712664) (lf 2214797335) (lf 2214797335)) (node (lf 1126004372998013082) (lf 8043744286519220420662) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9224362949183415074970) (lf 1103464381473275916) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178785) (lf 8781695118660283990078) (lf 3178785) (lf 3178785))) (node (node (lf 990879889489084556) (lf 7084369465202851627036) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1035945575395639430) (lf 9371981919621785370682) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7181475939) (lf 1130512368859136032) (lf 7181475939) (lf 7181475939)) (lf 3490139))) (node (node (node (lf 106507) (lf 819754097288069172) (lf 106507) (lf 106507)) (node (lf 58827831894059) (lf 954857687056285740) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040845519) (lf 8043744298613848326220) (lf 16040845519) (lf 16040845519)) (node (lf 1974385) (lf 8191029983444245594120) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 116557293109332) (lf 12013723795) (lf 12013723795)) (node (lf 12550856883) (lf 1035926877187637300) (lf 12550856883) (lf 12550856883)) (node (lf 8191327264458147414166) (lf 1080987063388242016) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140203773386943) (lf 7305766419586253045782) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 88520954929289) (lf 8855274908481676066840) (lf 88520954929289) (lf 88520954929289)) (node (lf 140200551866551) (lf 1035927976967716918) (lf 140200551866551) (lf 140200551866551)) (node (lf 69825498701915) (lf 1103464382010146836) (lf 69825498701915) (lf 69825498701915)) (lf 3178809)) (node (node (lf 53328528777241) (lf 9371810766343270563868) (lf 53328528777241) (lf 53328528777241)) (node (lf 48933166948361) (lf 918839883811356736) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407277777095) (lf 1130496976098770982) (lf 131407277777095) (lf 131407277777095)) (lf 3457387)))) (node (node (node (node (lf 1106053) (lf 3359103) (lf 1106053) (lf 1106053)) (node (lf 1008911880453062800) (lf 1144000075715657756) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 120410416455883) (lf 1080969471202197568) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528037642313) (lf 1130514569895690302) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 918828891648401540) (lf 981884783385329718) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 95119165653132) (lf 94566053920812) (lf 95119165653132) (lf 95119165653132)) (node (lf 1008921229322190992) (lf 1035944469373681748) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023635) (lf 7674737322161552801800) (lf 2023635) (lf 2023635))) (node (node (lf 117110136348821) (lf 9060565092) (lf 117110136348821) (lf 117110136348821)) (node (lf 855784546461073558) (lf 8855274924974350483510) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 48933972287513) (lf 1144040757645885542) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293449) (lf 7969849211738563002400) (lf 3293449) (lf 3293449))) (node (node (lf 85231410240267290920763402) (lf 8265096191712208519192) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13624729795) (lf 8043699252721969889338) (lf 13624729795) (lf 13624729795)) (node (lf 1144037465621479638) (lf 1130491477466808342) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3227975))) (node (node (node (lf 2483134469) (lf 981868290710913048) (lf 2483134469) (lf 2483134469)) (node (lf 12148056227) (lf 8264961094718503436332) (lf 12148056227) (lf 12148056227)) (node (lf 112713566560397) (lf 116554944118856) (lf 112713566560397) (lf 112713566560397)) (node (lf 925741) (lf 1130534361642156102) (lf 925741) (lf 925741))) (node (node (lf 113261375783046) (lf 102263641948218) (lf 113261375783046) (lf 113261375783046)) (node (lf 16040452263) (lf 7896071253637961613364) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 1035945568885309526) (lf 14698569875) (lf 14698569875)) (node (lf 8523800679) (lf 7969876222341210996748) (lf 8523800679) (lf 8523800679))) (node (node (lf 118209782161559) (lf 702645111464624152) (lf 118209782161559) (lf 118209782161559)) (node (lf 1405158271735988248) (lf 8043699250522946633782) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 52232909840411) (lf 1130496974085505032) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277079) (lf 7231979454286396899370) (lf 3277079) (lf 3277079))) (node (node (lf 18143888187405) (lf 1035911484024848408) (lf 18143888187405) (lf 18143888187405)) (node (lf 116561924366468) (lf 981886980462428218) (lf 116561924366468) (lf 116561924366468)) (node (lf 123710025179297) (lf 1130507970409906202) (lf 123710025179297) (lf 123710025179297)) (lf 3473749))) (node (node (node (lf 581639) (lf 1080949681536499740) (lf 581639) (lf 581639)) (node (lf 1368201) (lf 1008900880974020652) (lf 1368201) (lf 1368201)) (node (lf 6375989319) (lf 126450683117640) (lf 6375989319) (lf 6375989319)) (node (lf 140203907735783) (lf 5534689829625983565832) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14027071633) (lf 123154362794056) (lf 14027071633) (lf 14027071633)) (node (lf 16174817425) (lf 918833288083767348) (lf 16174817425) (lf 16174817425)) (node (lf 103367511432038939215151174) (lf 119854821310554) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056379) (lf 7010483406417541988374) (lf 2056379) (lf 2056379))) (node (node (lf 5972893719) (lf 819738699897421848) (lf 5972893719) (lf 5972893719)) (node (lf 69823350956091) (lf 981884781036519478) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832853197) (lf 1130493675819008012) (lf 14832853197) (lf 14832853197)) (node (lf 3195173) (lf 7969903274725300846660) (lf 3195173) (lf 3195173))) (node (node (lf 2214846487) (lf 9371765730346996776988) (lf 2214846487) (lf 2214846487)) (node (lf 57729259987013) (lf 1080966173204283450) (lf 57729259987013) (lf 57729259987013)) (node (lf 126459072495778) (lf 1130525562998865952) (lf 126459072495778) (lf 126459072495778)) (lf 3277151))) (node (node (node (lf 1155085) (lf 918833289090400308) (lf 1155085) (lf 1155085)) (node (lf 90068884532267569981440010) (lf 8265123224305089069100) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62127843418185) (lf 1035940071327170636) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194345) (lf 7305631303900850290696) (lf 16175194345) (lf 16175194345))) (node (node (lf 29139004497941) (lf 981902375571374166) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482805) (lf 1144013269855141940) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 123153356243040) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1148555359906676926) (lf 8560145016600784257046) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 119307280490633) (lf 864774698050256920) (lf 119307280490633) (lf 119307280490633)) (node (lf 1144019871287689390) (lf 100063612059702) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 69825364418591) (lf 1103473178103300116) (lf 69825364418591) (lf 69825364418591)) (lf 3391803)) (node (node (lf 87045020344130017658339344) (lf 85769960620060) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 57729796874249) (lf 8265096213702441074752) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870068535266394310) (lf 1130517866820010022) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3482023)))) (node (node (node (node (lf 1204359) (lf 3473791) (lf 1204359) (lf 1204359)) (node (lf 2885984291) (lf 810742495758942252) (lf 2885984291) (lf 2885984291)) (node (lf 113263389532354) (lf 8855473088855513284672) (lf 113263389532354) (lf 113263389532354)) (node (lf 7449960523) (lf 1130531062570352702) (lf 7449960523) (lf 7449960523))) (node (node (lf 385041) (lf 100062672109575) (lf 385041) (lf 385041)) (node (lf 7449468971) (lf 7527091336166825705524) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 1144030862041186388) (lf 1728595) (lf 1728595)) (node (lf 2056371) (lf 7969930263337716285448) (lf 2056371) (lf 2056371))) (node (node (lf 7822230220957885309074) (lf 126452897874022) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1107989974220062870) (lf 7527136373262611120182) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 66526963769369) (lf 131949449314410) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326221) (lf 7231979450987862016036) (lf 3326221) (lf 3326221))) (node (node (lf 102814874558611) (lf 8043744270026546003992) (lf 102814874558611) (lf 102814874558611)) (node (lf 8338874188302428700867) (lf 9371864826031473524794) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1843297) (lf 1130507970141470742) (lf 1843297) (lf 1843297)) (lf 3408201))) (node (node (node (lf 10000343173) (lf 1080947482513244184) (lf 10000343173) (lf 10000343173)) (node (lf 10846928735012479320070) (lf 9371765739143089799212) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 990906280989769924) (lf 1008923970718318664) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1957999) (lf 1130531063375659082) (lf 1957999) (lf 1957999))) (node (node (lf 5435957261) (lf 105562176553024) (lf 5435957261) (lf 5435957261)) (node (lf 1581231) (lf 8486367063997741006900) (lf 1581231) (lf 1581231)) (node (lf 1531272257522401300) (lf 9371981935014948159574) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 7986798647) (lf 5903633724897170210836) (lf 7986798647) (lf 7986798647))) (node (node (lf 7896026202252887867526) (lf 6862963498122637312024) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1414164371814629418) (lf 8855355989767643299894) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1558295504352788506) (lf 1130514566271811592) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244315) (lf 7305793463174249873470) (lf 3244315) (lf 3244315))) (node (node (lf 1279039888305586188) (lf 83570937643032) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 98530627489893313900199942) (lf 9371954898024021098554) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123709890896033) (lf 1130517866014703642) (lf 123709890896033) (lf 123709890896033)) (lf 3408215))) (node (node (node (lf 1630343) (lf 819749699241558060) (lf 1630343) (lf 1630343)) (node (lf 15637717129) (lf 1080958476085690412) (lf 15637717129) (lf 15637717129)) (node (lf 14027448519) (lf 1080990361923141704) (lf 14027448519) (lf 14027448519)) (node (lf 140203907735727) (lf 7969660047360073564168) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1812111379) (lf 9060679752) (lf 1812111379) (lf 1812111379)) (node (lf 3959857203) (lf 963869283015376948) (lf 3959857203) (lf 3959857203)) (node (lf 122610110881991) (lf 1080983764853407834) (lf 122610110881991) (lf 122610110881991)) (node (lf 2089087) (lf 7969714098252183502870) (lf 2089087) (lf 2089087))) (node (node (lf 5972893717) (lf 819738702179123224) (lf 5972893717) (lf 5972893717)) (node (lf 96111964126363120197550110) (lf 1008906378800791606) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101304989) (lf 1103486371706159116) (lf 15101304989) (lf 15101304989)) (node (lf 3260711) (lf 8781695121958818873412) (lf 3260711) (lf 3260711))) (node (node (lf 4228112411) (lf 837755299309240348) (lf 4228112411) (lf 4228112411)) (node (lf 44535120453641) (lf 963875879145504832) (lf 44535120453641) (lf 44535120453641)) (node (lf 57731273482311) (lf 1130496975964553252) (lf 57731273482311) (lf 57731273482311)) (lf 3408225))) (node (node (node (lf 42333143932933) (lf 98965107015732) (lf 42333143932933) (lf 42333143932933)) (node (lf 837765199746654370) (lf 981879284820557868) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 101553310987325458780586000) (lf 9371981929517390020684) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974931) (lf 7010510420318724866056) (lf 974931) (lf 974931))) (node (node (lf 46732801187861) (lf 1080981567373705302) (lf 46732801187861) (lf 46732801187861)) (node (lf 99517816152213) (lf 98964100431924) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426882133) (lf 126450951569508) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195139) (lf 7674737329858134196246) (lf 3195139) (lf 3195139))) (node (node (lf 972865490711134356) (lf 954846689523990552) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 4362592289) (lf 1144014369366933558) (lf 4362592289) (lf 4362592289)) (node (lf 105785658223678075989245982) (lf 1130507970007253012) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3522875)) (node (node (lf 88521223381137) (lf 954848890023739420) (lf 88521223381137) (lf 88521223381137)) (node (lf 99135754527527676485877768) (lf 9371900858127027437632) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9076870068535266164902) (lf 1130534359494672422) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3506547))))) (node (node (node (node (node (lf 286725) (lf 3424633) (lf 286725) (lf 286725)) (node (lf 123708011454621) (lf 85769021325340) (lf 123708011454621) (lf 123708011454621)) (node (lf 58829979639883) (lf 981890278997311552) (lf 58829979639883) (lf 58829979639883)) (node (lf 57731273498697) (lf 1130517867088445482) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 81000834017453136398098442) (lf 1144013270459334708) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1417261) (lf 1035922479141126188) (lf 1417261) (lf 1417261)) (node (lf 132505178595533) (lf 8265105231896812109908) (lf 132505178595533) (lf 132505178595533)) (node (lf 2023669) (lf 7969849198544423469064) (lf 2023669) (lf 2023669))) (node (node (lf 117110136283283) (lf 119855828107354) (lf 117110136283283) (lf 117110136283283)) (node (lf 1499191) (lf 7822257256844736544822) (lf 1499191) (lf 1499191)) (node (lf 66526426882121) (lf 8053932132) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326211) (lf 8560262110191096102934) (lf 3326211) (lf 3326211))) (node (node (lf 32437673631771) (lf 1143997876692123672) (lf 32437673631771) (lf 32437673631771)) (node (lf 4765294659) (lf 864793391090106426) (lf 4765294659) (lf 4765294659)) (node (lf 140202833862871) (lf 1103496267847827476) (lf 140202833862871) (lf 140202833862871)) (lf 3440961))) (node (node (node (lf 1597603) (lf 810731504870522904) (lf 1597603) (lf 1597603)) (node (lf 11476967587) (lf 810742497637990444) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921925) (lf 9372026958916594040896) (lf 44535388921925) (lf 44535388921925)) (node (lf 13355938164155175485482) (lf 1130525565414785092) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 81605370723245044590002182) (lf 1144014369970962486) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1433767) (lf 819754095341912116) (lf 1433767) (lf 1433767)) (node (lf 14698586323) (lf 1144030862041350228) (lf 14698586323) (lf 14698586323)) (node (lf 2007253) (lf 8560289124092278980616) (lf 2007253) (lf 2007253))) (node (node (lf 47832447000599) (lf 139647037456490) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362526745) (lf 864791191127326774) (lf 4362526745) (lf 4362526745)) (node (lf 123709622493337) (lf 1103463281693196296) (lf 123709622493337) (lf 123709622493337)) (node (lf 3293455) (lf 7969849215037097885734) (lf 3293455) (lf 3293455))) (node (node (lf 119859250954395) (lf 981868288362102808) (lf 119859250954395) (lf 119859250954395)) (node (lf 97926681079912863791333380) (lf 8265105217603160948794) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457315872) (lf 1130525562327777302) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3178833))) (node (node (node (lf 11074183301) (lf 85770967253020) (lf 11074183301) (lf 11074183301)) (node (lf 12282290339) (lf 864785693166534700) (lf 12282290339) (lf 12282290339)) (node (lf 5436465227) (lf 119853881704520) (lf 5436465227) (lf 5436465227)) (node (lf 61030076833871) (lf 1130534362313244752) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10805715085) (lf 1035933476472012864) (lf 10805715085) (lf 10805715085)) (node (lf 1974445) (lf 98962757976116) (lf 1974445) (lf 1974445)) (node (lf 9002984002601856041108) (lf 1008926170412744794) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577781943) (lf 7010483405318030360596) (lf 16577781943) (lf 16577781943))) (node (node (lf 13745439023113) (lf 7896017195049270280216) (lf 13745439023113) (lf 13745439023113)) (node (lf 102816351084699) (lf 954863183674900534) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956933029675210) (lf 1130534357481406472) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3440925) (lf 7969930293024530235454) (lf 3440925) (lf 3440925))) (node (node (lf 88521223348365) (lf 810733701544968220) (lf 88521223348365) (lf 88521223348365)) (node (lf 127008023044291) (lf 1144016568390025274) (lf 127008023044291) (lf 127008023044291)) (node (lf 1013431976446263456) (lf 1130494776672829472) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3391835))) (node (node (node (lf 9740205143287027277830) (lf 1080958477629521964) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 58827026571307) (lf 9371864818334892130348) (lf 58827026571307) (lf 58827026571307)) (node (lf 16040714443) (lf 131949449314376) (lf 16040714443) (lf 16040714443)) (node (lf 1144046262788145326) (lf 7305586267904576503816) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 12013707411) (lf 1008922873824018516) (lf 12013707411) (lf 12013707411)) (node (lf 12550840499) (lf 1008905279289163828) (lf 12550840499) (lf 12550840499)) (node (lf 122609976533143) (lf 1144034160576233562) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204310388959) (lf 8560036930209727168534) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 88520954929301) (lf 8043618169236979400728) (lf 88520954929301) (lf 88520954929301)) (node (lf 140200686117047) (lf 1080963973644058678) (lf 140200686117047) (lf 140200686117047)) (node (lf 1826911) (lf 1130525561656688652) (lf 1826911) (lf 1826911)) (node (lf 3375405) (lf 8560289158177139441734) (lf 3375405) (lf 3375405))) (node (node (lf 1318945) (lf 864776897073512476) (lf 1318945) (lf 1318945)) (node (lf 57729796874309) (lf 1080969471201968192) (lf 57729796874309) (lf 57729796874309)) (node (lf 61029808136231) (lf 1130525563267301412) (lf 61029808136231) (lf 61029808136231)) (lf 3457383)))) (node (node (node (node (lf 548883) (lf 3187075) (lf 548883) (lf 548883)) (node (lf 864779649611399312) (lf 1035913683316555804) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 99740291233317385855918090) (lf 1008911877701107776) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 66528037642341) (lf 1130534359763107882) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 112711552966797) (lf 100064618414134) (lf 112711552966797) (lf 112711552966797)) (node (lf 11611234469) (lf 1144008871808630828) (lf 11611234469) (lf 11611234469)) (node (lf 132505178579089) (lf 1008922871475208276) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007219) (lf 7969876220142187741192) (lf 2007219) (lf 2007219))) (node (node (lf 117110136316053) (lf 123154362990688) (lf 117110136316053) (lf 117110136316053)) (node (lf 30239992635415) (lf 837769592960401462) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769429) (lf 139646433427556) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211529) (lf 8191246166121964421146) (lf 3211529) (lf 3211529))) (node (node (lf 50029859659795) (lf 8855355973274968883224) (lf 50029859659795) (lf 50029859659795)) (node (lf 13624713411) (lf 102261695512634) (lf 13624713411) (lf 13624713411)) (node (lf 140202699612367) (lf 1130525562193559572) (lf 140202699612367) (lf 140202699612367)) (lf 3227973))) (node (node (node (lf 1409359877) (lf 83571943997464) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 7084369473998944649260) (lf 1351717) (lf 1351717)) (node (lf 44535388872717) (lf 1080976068271767624) (lf 44535388872717) (lf 44535388872717)) (node (lf 876589) (lf 1130522267014070342) (lf 876589) (lf 876589))) (node (node (lf 1433735) (lf 981886982408585274) (lf 1433735) (lf 1433735)) (node (lf 12819226795) (lf 864790089333997620) (lf 12819226795) (lf 12819226795)) (node (lf 14430134467) (lf 981902374564741206) (lf 14430134467) (lf 14430134467)) (node (lf 8121147495) (lf 7010483400919983849484) (lf 8121147495) (lf 8121147495))) (node (node (lf 84023517546408279848181766) (lf 6715317487938654404632) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 8120705077) (lf 1080963973643829302) (lf 8120705077) (lf 8120705077)) (node (lf 123159866687640) (lf 1130491476527284232) (lf 123159866687640) (lf 123159866687640)) (node (lf 3162391) (lf 8191246172719034187814) (lf 3162391) (lf 3162391))) (node (node (lf 18143888236565) (lf 8855446045267516456984) (lf 18143888236565) (lf 18143888236565)) (node (lf 954875284410613892) (lf 8265123232001670463546) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 123710025212113) (lf 1130493676758532122) (lf 123710025212113) (lf 123710025212113)) (lf 3375445))) (node (node (node (lf 73735) (lf 85770967482396) (lf 73735) (lf 73735)) (node (lf 1368229) (lf 954857684640268332) (lf 1368229) (lf 1368229)) (node (lf 5302214727) (lf 123152416637000) (lf 5302214727) (lf 5302214727)) (node (lf 69826438291503) (lf 1130531064717836382) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1187977) (lf 1144019867529101376) (lf 1187977) (lf 1187977)) (node (lf 1581201) (lf 1144013269854912564) (lf 1581201) (lf 1581201)) (node (lf 48934106488855) (lf 1035947767908565082) (lf 48934106488855) (lf 48934106488855)) (node (lf 1693419988264484952) (lf 8191246162823429537812) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 48930482233367) (lf 810731502924365848) (lf 48930482233367) (lf 48930482233367)) (node (lf 1126002723126591642) (lf 963870382527004726) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9224371956382669815962) (lf 1130485979237498892) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244321) (lf 7674737355146901635140) (lf 3244321) (lf 3244321))) (node (node (lf 990878240020267148) (lf 819740900799725596) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1035945575865442438) (lf 1080966172667363386) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 7181492323) (lf 1130514567882424352) (lf 7181492323) (lf 7181492323)) (lf 3539291))) (node (node (node (lf 221195) (lf 837768495797583924) (lf 221195) (lf 221195)) (node (lf 90067113590792198824411146) (lf 963864884968865836) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8781650092566125297862) (lf 8265123241897275113548) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584211049) (lf 8191047997842755108872) (lf 7584211049) (lf 7584211049))) (node (node (lf 12013756563) (lf 1080980467862077524) (lf 12013756563) (lf 12013756563)) (node (lf 12282388643) (lf 98963160858676) (lf 12282388643) (lf 12282388643)) (node (lf 9076798002144061571222) (lf 123153356193888) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1148555360443678942) (lf 7674701301061115166742) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 119307817394327) (lf 9371783742546483036184) (lf 119307817394327) (lf 119307817394327)) (node (lf 140200551866543) (lf 8855473083357955145782) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825498701911) (lf 1130485979774369812) (lf 69825498701911) (lf 69825498701911)) (lf 3277113)) (node (node (lf 53330676293661) (lf 981870486714122268) (lf 53330676293661) (lf 53330676293661)) (node (lf 57729259970569) (lf 918839884214009920) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407277777063) (lf 1130507971215212582) (lf 131407277777063) (lf 131407277777063)) (lf 3506539)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 1008911880453030032) (lf 1080949680529866780) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 120410282221763) (lf 105561170149440) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175145191) (lf 1130517868430622782) (lf 16175145191) (lf 16175145191))) (node (node (lf 918828892453732493) (lf 1008906381149601846) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1433647) (lf 1144008871808679980) (lf 1433647) (lf 1433647)) (node (lf 1080978823360118928) (lf 116555346903124) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2023603) (lf 7969885227341442498568) (lf 2023603) (lf 2023603))) (node (node (lf 117110136283269) (lf 131950455947364) (lf 117110136283269) (lf 117110136283269)) (node (lf 1107989974220161190) (lf 837769594302578742) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66526426865689) (lf 1080990362460094566) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178765) (lf 7969885240535582031904) (lf 3178765) (lf 3178765))) (node (node (lf 85232590831888008332066826) (lf 954846690597830680) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161600707) (lf 8486421110491804434490) (lf 14161600707) (lf 14161600707)) (node (lf 1144037465621479630) (lf 1130493676490096662) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3260743))) (node (node (node (lf 4630618117) (lf 1008889888475185176) (lf 4630618117) (lf 4630618117)) (node (lf 12148121765) (lf 819749696892747820) (lf 12148121765) (lf 12148121765)) (node (lf 121509793849485) (lf 116555346772040) (lf 121509793849485) (lf 121509793849485)) (node (lf 827469) (lf 1130517869235929162) (lf 827469) (lf 827469))) (node (node (lf 1187857) (lf 102261695397899) (lf 1187857) (lf 1187857)) (node (lf 16040583343) (lf 8043645206227906461748) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 117654858530902) (lf 1744981) (lf 1744981)) (node (lf 8523800663) (lf 7969885229540465754124) (lf 8523800663) (lf 8523800663))) (node (node (lf 118209782145171) (lf 702645111867277336) (lf 118209782145171) (lf 118209782145171)) (node (lf 1405189058732671000) (lf 918834386253217846) (lf 1405189058732671000) (lf 1405189058732671000)) (node (lf 1558297154224275530) (lf 1130507969201946632) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293463) (lf 7969885246033140170794) (lf 3293463) (lf 3293463))) (node (node (lf 1279039888305635348) (lf 1080947480969642008) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1630279) (lf 8855419042361449857082) (lf 1630279) (lf 1630279)) (node (lf 123710025113761) (lf 1130511268944838682) (lf 123710025113761) (lf 123710025113761)) (lf 3490133))) (node (node (node (lf 1122439) (lf 85770967646236) (lf 1122439) (lf 1122439)) (node (lf 1908903) (lf 94564711465004) (lf 1908903) (lf 1908903)) (node (lf 7449731143) (lf 7114358856) (lf 7449731143) (lf 7449731143)) (node (lf 132507192058063) (lf 5903624711100845686792) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1712273) (lf 9060515912) (lf 1712273) (lf 1712273)) (node (lf 1080969475363537040) (lf 8265096207105371308084) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 103367511432038939215151126) (lf 1035947768177016922) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056413) (lf 7231844335302459260950) (lf 2056413) (lf 2056413))) (node (node (lf 18143619751945) (lf 7527091320773662916632) (lf 18143619751945) (lf 18143619751945)) (node (lf 69823350956087) (lf 8486484158687564480566) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832853149) (lf 1103473177566429196) (lf 14832853149) (lf 14832853149)) (node (lf 3162407) (lf 7969930296323065118788) (lf 3162407) (lf 3162407))) (node (node (lf 4228128799) (lf 7084387479601361141788) (lf 4228128799) (lf 4228128799)) (node (lf 40136939708425) (lf 9372026955618059157562) (lf 40136939708425) (lf 40136939708425)) (node (lf 6778806341) (lf 1130531060557086752) (lf 6778806341) (lf 6778806341)) (lf 3318163))) (node (node (node (lf 24740152582149) (lf 954862086109429812) (lf 24740152582149) (lf 24740152582149)) (node (lf 102816082665643) (lf 981879283478380588) (lf 102816082665643) (lf 102816082665643)) (node (lf 62128917192781) (lf 112157300392012) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194321) (lf 7674566185375712411656) (lf 16175194321) (lf 16175194321))) (node (node (lf 46731190542357) (lf 1008923973335646294) (lf 46731190542357) (lf 46731190542357)) (node (lf 3557187605) (lf 1035926877456089140) (lf 3557187605) (lf 3557187605)) (node (lf 1777753) (lf 1144037459111002208) (lf 1777753) (lf 1777753)) (node (lf 9408965512754617893054) (lf 8781505945485701529622) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 119307817394313) (lf 8486367048604578218008) (lf 119307817394313) (lf 119307817394313)) (node (lf 1144019871287656622) (lf 1144014369366818870) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 105784551419033653416149022) (lf 1130494775867523092) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3440955)) (node (node (lf 87046200935750735069642768) (lf 8265060165114212745244) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 57730333745161) (lf 954868680830386240) (lf 57730333745161) (lf 57730333745161)) (node (lf 9076870068535266394278) (lf 1130522264866586662) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359091)))) (node (node (node (node (lf 1335431) (lf 3506559) (lf 1335431) (lf 1335431)) (node (lf 2886000675) (lf 7822230229749414133804) (lf 2886000675) (lf 2886000675)) (node (lf 119860593524939) (lf 1080969471202246720) (lf 119860593524939) (lf 119860593524939)) (node (lf 7449960491) (lf 1130534361105285182) (lf 7449960491) (lf 7449960491))) (node (node (lf 647185) (lf 100064618692662) (lf 647185) (lf 647185)) (node (lf 4228243495) (lf 7896026217641687826484) (lf 4228243495) (lf 4228243495)) (node (lf 5839167571) (lf 1080980466318524500) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 8560226073697495678984) (lf 1859795) (lf 1859795))) (node (node (lf 7822230218758660702340) (lf 1144040758250029158) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653868811560468630) (lf 7822284278442500816950) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426767385) (lf 1144046255204073578) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162383) (lf 7969849213937586257956) (lf 3162383) (lf 3162383))) (node (node (lf 120409073885339) (lf 8265105198911463276568) (lf 120409073885339) (lf 120409073885339)) (node (lf 1613893) (lf 954865382295502906) (lf 1613893) (lf 1613893)) (node (lf 53332690018385) (lf 1130512368188047382) (lf 53332690018385) (lf 53332690018385)) (lf 3457353))) (node (node (node (lf 11074084997) (lf 83571944390680) (lf 11074084997) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 837764095804915756) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 990906280989769868) (lf 117654455763016) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 62129856929895) (lf 1130534361910591562) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 2214731785) (lf 954868683179196480) (lf 2214731785) (lf 2214731785)) (node (lf 1974447) (lf 864790091615698996) (lf 1974447) (lf 1974447)) (node (lf 121510599237781) (lf 1080981565830152278) (lf 121510599237781) (lf 121510599237781)) (node (lf 17114783975) (lf 7305586274501646270484) (lf 17114783975) (lf 17114783975))) (node (node (lf 963870386017198214) (lf 774702705502683160) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1414164371814629402) (lf 918834387595395126) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 12765570287405265141786) (lf 1130517864806744072) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3293467) (lf 7674728344649111994430) (lf 3293467) (lf 3293467))) (node (node (lf 88521223397525) (lf 1143997876692402200) (lf 88521223397525) (lf 88521223397525)) (node (lf 98531217785703672605851654) (lf 1035930175722520634) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123709622460577) (lf 1130525562596212762) (lf 123709622460577) (lf 123709622460577)) (lf 3424599))) (node (node (node (lf 1122313) (lf 954857688062918700) (lf 1122313) (lf 1122313)) (node (lf 1908873) (lf 94566053642284) (lf 1908873) (lf 1908873)) (node (lf 14966989007) (lf 126451891093576) (lf 14966989007) (lf 14966989007)) (node (lf 140203773452463) (lf 5682272789415183171592) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1812127763) (lf 139647037456456) (lf 1812127763) (lf 1812127763)) (node (lf 3959873587) (lf 963869283418030132) (lf 3959873587) (lf 3959873587)) (node (lf 135804653084887) (lf 119854821359706) (lf 135804653084887) (lf 135804653084887)) (node (lf 69826438225983) (lf 8560009908611962896406) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2214797321) (lf 9371765728147973521432) (lf 2214797321) (lf 2214797321)) (node (lf 96114251527134608856825886) (lf 1008906379203444790) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 14832804045) (lf 1130507969470382092) (lf 14832804045) (lf 14832804045)) (node (lf 3309863) (lf 7969930297422576746566) (lf 3309863) (lf 3309863))) (node (node (lf 6375596059) (lf 837755299711893532) (lf 6375596059) (lf 6375596059)) (node (lf 57730333745223) (lf 1008911876090298432) (lf 57730333745223) (lf 57730333745223)) (node (lf 61029942616135) (lf 1130507971080994852) (lf 61029942616135) (lf 61029942616135)) (lf 3440993))) (node (node (node (lf 42334217805837) (lf 1035926879402246196) (lf 42334217805837) (lf 42334217805837)) (node (lf 95669055742114) (lf 9371927868729675431980) (lf 95669055742114) (lf 95669055742114)) (node (lf 101553901283135817486237712) (lf 1080976068272013388) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974899) (lf 8191102041038283653128) (lf 974899) (lf 974899))) (node (node (lf 83417800140907063963435012) (lf 117656804851798) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134152566751396) (lf 1144013269855191092) (lf 134152566751396) (lf 134152566751396)) (node (lf 48934106603545) (lf 1080990361923141732) (lf 48934106603545) (lf 48934106603545)) (node (lf 3227907) (lf 7969885235038023893014) (lf 3227907) (lf 3227907))) (node (node (lf 972861642219094152) (lf 963853888912949272) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 175926223028256) (lf 7822284280641524072506) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025195735) (lf 1103489670777962516) (lf 123710025195735) (lf 123710025195735)) (lf 3244351)) (node (node (lf 106113677893785) (lf 954848890963263516) (lf 106113677893785) (lf 106113677893785)) (node (lf 1663051) (lf 8265105220901695832128) (lf 1663051) (lf 1663051)) (node (lf 9076870067985174806694) (lf 1130507971483648042) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539315))))) (node (node (node (node (node (lf 548869) (lf 3449251) (lf 548869) (lf 548869)) (node (lf 123705863905425) (lf 1080949679992897564) (lf 123705863905425) (lf 123705863905425)) (node (lf 58829979607107) (lf 9371927879724791709760) (lf 58829979607107) (lf 58829979607107)) (node (lf 66528037642343) (lf 1130522265135022122) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 95118293082253) (lf 837769590141796359) (lf 95118293082253) (lf 95118293082253)) (node (lf 24741897609229) (lf 94565114347564) (lf 24741897609229) (lf 24741897609229)) (node (lf 132506252353743) (lf 963886875604074580) (lf 132506252353743) (lf 132506252353743)) (node (lf 2056437) (lf 8560145008904202862600) (lf 2056437) (lf 2056437))) (node (node (lf 99516339658901) (lf 1144034161180262490) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228309031) (lf 7896044233139708969014) (lf 4228309031) (lf 4228309031)) (node (lf 48934106505241) (lf 139646433312868) (lf 48934106505241) (lf 48934106505241)) (node (lf 3350935) (lf 8781650060673777647638) (lf 3350935) (lf 3350935))) (node (node (lf 50029859676187) (lf 7822338305145354944536) (lf 50029859676187) (lf 50029859676187)) (node (lf 5033730115) (lf 981886979388538938) (lf 5033730115) (lf 5033730115)) (node (lf 140202833862863) (lf 1130517865612050452) (lf 140202833862863) (lf 140202833862863)) (lf 3522881))) (node (node (node (lf 873787397950718084) (lf 819738704125280280) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11476983971) (lf 810742498040643628) (lf 11476983971) (lf 11476983971)) (node (lf 5436448843) (lf 1144019866925072448) (lf 5436448843) (lf 5436448843)) (node (lf 925803) (lf 1130534361507938372) (lf 925803) (lf 925803))) (node (node (lf 1187975) (lf 864793392096739386) (lf 1187975) (lf 1187975)) (node (lf 1564847) (lf 8043618184630142189620) (lf 1564847) (lf 1564847)) (node (lf 14295916739) (lf 8265123247394833252438) (lf 14295916739) (lf 14295916739)) (node (lf 2007221) (lf 7010429357724455305228) (lf 2007221) (lf 2007221))) (node (node (lf 84022336846697872777953286) (lf 131950456012912) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8120705079) (lf 864791192066850870) (lf 8120705079) (lf 8120705079)) (node (lf 123159866687700) (lf 1130484879457419272) (lf 123159866687700) (lf 123159866687700)) (node (lf 3326223) (lf 8191210143922015158310) (lf 3326223) (lf 3326223))) (node (node (lf 981886983818403986) (lf 9371927857734559154200) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 117111747289283) (lf 963872581550260282) (lf 117111747289283) (lf 117111747289283)) (node (lf 12986944728738332016672) (lf 1130531059885998102) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3211601))) (node (node (node (lf 13221666949) (lf 918820094950866972) (lf 13221666949) (lf 13221666949)) (node (lf 12282355879) (lf 864785693569187884) (lf 12282355879) (lf 12282355879)) (node (lf 5436465223) (lf 1080983764853276744) (lf 5436465223) (lf 5436465223)) (node (lf 69826438324303) (lf 1130525566756962392) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1187981) (lf 105562176831552) (lf 1187981) (lf 1187981)) (node (lf 12953428113) (lf 1035926877187407924) (lf 12953428113) (lf 12953428113)) (node (lf 9003002017000365523092) (lf 8855446081551400173658) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577650871) (lf 7674701299961603538964) (lf 16577650871) (lf 16577650871))) (node (node (lf 1677910037) (lf 8043591147639215128600) (lf 1677910037) (lf 1677910037)) (node (lf 1126004372998078634) (lf 954863184614424630) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9224371956933029675162) (lf 1103463281961631756) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3490077) (lf 8191327250706466537534) (lf 3490077) (lf 3490077))) (node (node (lf 121506840682645) (lf 810733701947621404) (lf 121506840682645) (lf 121506840682645)) (node (lf 963883583311200390) (lf 1035930175990972474) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1013430876934635680) (lf 1130496975696117792) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3440987))) (node (node (node (lf 10268844169) (lf 94567060668460) (lf 10268844169) (lf 10268844169)) (node (lf 58827831877675) (lf 954857685714108460) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972615) (lf 1144046255204073544) (lf 14966972615) (lf 14966972615)) (node (lf 9372026984762097385646) (lf 7674521149379438624776) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14161191059) (lf 116557293060180) (lf 14161191059) (lf 14161191059)) (node (lf 12148170915) (lf 1008905279691817012) (lf 12148170915) (lf 12148170915)) (node (lf 135804653068439) (lf 1035951066443448416) (lf 135804653068439) (lf 135804653068439)) (node (lf 140204310388927) (lf 8781397859094644441110) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 84122774184073) (lf 8264979098121896673304) (lf 84122774184073) (lf 84122774184073)) (node (lf 140200686117039) (lf 100063612010550) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332690034775) (lf 1130531059214909452) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375413) (lf 8191327260602071187536) (lf 3375413) (lf 3375413))) (node (node (lf 18144022470681) (lf 864776897476165660) (lf 18144022470681) (lf 18144022470681)) (node (lf 44535120437257) (lf 105561169920064) (lf 44535120437257) (lf 44535120437257)) (node (lf 108203214782563847118798918) (lf 1130531060825522212) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391851)))) (node (node (node (node (lf 548899) (lf 3219847) (lf 548899) (lf 548899)) (node (lf 1008894837687255184) (lf 1080949679992946716) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 99740291233317385788735498) (lf 1035933474257403968) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129454227529) (lf 1130511271360757822) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 774704907479523460) (lf 954863185621057590) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11611234445) (lf 1035922479409578028) (lf 11611234445) (lf 11611234445)) (node (lf 132506252353681) (lf 1008922871877861460) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056439) (lf 8191237149027105013768) (lf 2056439) (lf 2056439))) (node (node (lf 99516339626117) (lf 1144037459715145824) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638307581975) (lf 8486340043499488362550) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287332377) (lf 1080990361923174502) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227913) (lf 8191327230915257237530) (lf 3227913) (lf 3227913))) (node (node (lf 50031738740763) (lf 918817894920978456) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161584323) (lf 1080966172667084858) (lf 14161584323) (lf 14161584323)) (node (lf 140202699579599) (lf 1130534358286712852) (lf 140202699579599) (lf 140202699579599)) (lf 3162439))) (node (node (node (lf 2483101701) (lf 954846692946640920) (lf 2483101701) (lf 2483101701)) (node (lf 55528894341157) (lf 7527091331768779194412) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912724082885) (lf 963886874261880904) (lf 114912724082885) (lf 114912724082885)) (node (lf 925797) (lf 1130525565549002822) (lf 925797) (lf 925797))) (node (node (lf 1695879) (lf 1035930177937129530) (lf 1695879) (lf 1695879)) (node (lf 16040452267) (lf 7527136372163099492404) (lf 16040452267) (lf 16040452267)) (node (lf 14430134419) (lf 9371927891819419615318) (lf 14430134419) (lf 14430134419)) (node (lf 8121147479) (lf 7231979437793722482700) (lf 8121147479) (lf 8121147479))) (node (node (lf 84023517546408279781031942) (lf 7084252369413516525592) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8120606745) (lf 100063611781174) (lf 8120606745) (lf 8120606745)) (node (lf 123159866671256) (lf 1130493675550572552) (lf 123159866671256) (lf 123159866671256)) (node (lf 3211543) (lf 8781587019075087368230) (lf 3211543) (lf 3211543))) (node (node (lf 18143888236557) (lf 1008889887468552216) (lf 18143888236557) (lf 18143888236557)) (node (lf 112163408068740) (lf 981886980059775034) (lf 112163408068740) (lf 112163408068740)) (node (lf 123710025212065) (lf 1130494776270176282) (lf 123710025212065) (lf 123710025212065)) (lf 3391829))) (node (node (node (lf 188423) (lf 1035913685262712860) (lf 188423) (lf 188423)) (node (lf 11208532105) (lf 963864884029227052) (lf 11208532105) (lf 11208532105)) (node (lf 6375989323) (lf 1080987063388209224) (lf 6375989323) (lf 6375989323)) (node (lf 110621361578709332299202606) (lf 1130534363252768862) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14026940553) (lf 116557292929096) (lf 14026940553) (lf 14026940553)) (node (lf 1974465) (lf 918833286741590068) (lf 1974465) (lf 1974465)) (node (lf 47834326425623) (lf 119853881786458) (lf 47834326425623) (lf 47834326425623)) (node (lf 2089211) (lf 8191327227616722354196) (lf 2089211) (lf 2089211))) (node (node (lf 1677910025) (lf 6863008534118911098904) (lf 1677910025) (lf 1677910025)) (node (lf 1564735) (lf 8486466144289054965814) (lf 1564735) (lf 1564735)) (node (lf 15101305051) (lf 1130488178260787212) (lf 15101305051) (lf 15101305051)) (node (lf 3277089) (lf 7969885260326791331908) (lf 3277089) (lf 3277089))) (node (node (lf 990879889489035404) (lf 819740901202378780) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 44535120453701) (lf 102262635315258) (lf 44535120453701) (lf 44535120453701)) (node (lf 15504007363) (lf 1130517866417356832) (lf 15504007363) (lf 15504007363)) (lf 3162463))) (node (node (node (lf 352267) (lf 864790093561856052) (lf 352267) (lf 352267)) (node (lf 90068884478223274941366282) (lf 963864885371519020) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712209) (lf 9371927886321861476428) (lf 1712209) (lf 1712209)) (node (lf 62129856913489) (lf 7010483398720960593928) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14161240211) (lf 116557293224020) (lf 14161240211) (lf 14161240211)) (node (lf 12282388627) (lf 1080962874132430900) (lf 12282388627) (lf 12282388627)) (node (lf 9076770979996205891734) (lf 1035951067651424352) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1148555360443678910) (lf 7969849206241004863510) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 119307280507017) (lf 864774696171208728) (lf 119307280507017) (lf 119307280507017)) (node (lf 864796144299327662) (lf 9371981917422762115126) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 69825364451415) (lf 1130488178797658132) (lf 69825364451415) (lf 69825364451415)) (lf 3309881)) (node (node (lf 53328528744465) (lf 85768618442780) (lf 53328528744465) (lf 53328528744465)) (node (lf 57730333810761) (lf 918839885153534016) (lf 57730333810761) (lf 57730333810761)) (node (lf 128108608413863) (lf 1130512369261789222) (lf 128108608413863) (lf 128108608413863)) (lf 3285391)))) (node (node (node (node (lf 1335429) (lf 3408255) (lf 1335429) (lf 1335429)) (node (lf 1335331) (lf 6715425585324827770924) (lf 1335331) (lf 1335331)) (node (lf 981897982156300482) (lf 1144019866924908608) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16108036326) (lf 1130522266477199422) (lf 16108036326) (lf 16108036326))) (node (node (lf 918828892453707908) (lf 100064618643510) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3154468903) (lf 1080958476622889004) (lf 3154468903) (lf 3154468903)) (node (lf 1080987069898670224) (lf 1080980466318475348) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2056419) (lf 8191246156226359771144) (lf 2056419) (lf 2056419))) (node (node (lf 6641530511650192507012) (lf 9060679780) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1107989974220161174) (lf 9371783759039157452854) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 66526963769417) (lf 9372026979807314968678) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195149) (lf 8191246169420499304480) (lf 3195149) (lf 3195149))) (node (node (lf 85232590957989897477251082) (lf 954846691000483864) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 15235342531) (lf 918836585679126586) (lf 15235342531) (lf 15235342531)) (node (lf 1144037465621446862) (lf 1130494776001740822) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3293511))) (node (node (node (lf 2483200005) (lf 83571944226840) (lf 2483200005) (lf 2483200005)) (node (lf 12148056197) (lf 819749697295401004) (lf 12148056197) (lf 12148056197)) (node (lf 114912724033677) (lf 1080980466318344264) (lf 114912724033677) (lf 114912724033677)) (node (lf 827437) (lf 1130522267282505802) (lf 827437) (lf 827437))) (node (node (lf 1140957193) (lf 102263642062906) (lf 1140957193) (lf 1140957193)) (node (lf 1433773) (lf 8265006135112823734324) (lf 1433773) (lf 1433773)) (node (lf 1531272257522516036) (lf 1080981565830103126) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8523800631) (lf 8191264172823892541452) (lf 8523800631) (lf 8523800631))) (node (node (lf 819738705199775878) (lf 8855139800492854706200) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1531963) (lf 8486421108292781178934) (lf 1531963) (lf 1531963)) (node (lf 1558297154224275482) (lf 1130511267736879112) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162395) (lf 8191246174918057443370) (lf 3162395) (lf 3162395))) (node (node (lf 1279039888305635340) (lf 83570937593880) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 56630687899719) (lf 981886981401952314) (lf 56630687899719) (lf 56630687899719)) (node (lf 123709890961617) (lf 1130512368456482842) (lf 123709890961617) (lf 123709890961617)) (lf 3539285))) (node (node (node (lf 1237127) (lf 1144000076319801372) (lf 1237127) (lf 1237127)) (node (lf 1351817) (lf 1035922479140896812) (lf 1351817) (lf 1351817)) (node (lf 7449862223) (lf 131948912345160) (lf 7449862223) (lf 7449862223)) (node (lf 132507192058031) (lf 7231790284410349322248) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1204243) (lf 126452897726536) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 954862083760619572) (lf 1466419) (lf 1466419)) (node (lf 103367511405016791359471638) (lf 8855473103149164445786) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2007261) (lf 7305631311597431685142) (lf 2007261) (lf 2007261))) (node (node (lf 2214797333) (lf 8043600154838469885976) (lf 2214797333) (lf 2214797333)) (node (lf 69823216705591) (lf 981884781439172662) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101305045) (lf 1130494775330652172) (lf 15101305045) (lf 15101305045)) (node (lf 3211559) (lf 8560226106682844512324) (lf 3211559) (lf 3211559))) (node (node (lf 6375612447) (lf 837755297430192156) (lf 6375612447) (lf 6375612447)) (node (lf 48933703852103) (lf 1144016568390189114) (lf 48933703852103) (lf 48933703852103)) (node (lf 13134550210374361710628) (lf 1130534359092019232) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3342687))) (node (node (node (lf 24740957921293) (lf 963869285364187188) (lf 24740957921293) (lf 24740957921293)) (node (lf 102815948431523) (lf 8486484153190006341676) (lf 102815948431523) (lf 102815948431523)) (node (lf 62128917192777) (lf 1080976068271964236) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175145169) (lf 7969714090555602108424) (lf 16175145169) (lf 16175145169))) (node (node (lf 46732801155093) (lf 117656804687958) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557072917) (lf 9371981916323250487348) (lf 3557072917) (lf 3557072917)) (node (lf 53332287348821) (lf 1080987063925211232) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162371) (lf 7305793441184017317910) (lf 3162371) (lf 3162371))) (node (node (lf 720660063086346376) (lf 864774698452910104) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1144019321196298414) (lf 1080963974181027894) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 105785658228184424664121374) (lf 1130496974890811412) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3473723)) (node (node (lf 87046201075363972919820304) (lf 8486421093999130017820) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 99135754527527676485877828) (lf 954868681233039424) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8781695141208057757862) (lf 1130525563401519142) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3391859)))) (node (node (node (node (lf 1597575) (lf 3539327) (lf 1597575) (lf 1597575)) (node (lf 3422871587) (lf 7896017206044386557996) (lf 3422871587) (lf 3422871587)) (node (lf 119860459299010) (lf 105561170198592) (lf 119860459299010) (lf 119860459299010)) (node (lf 7181262891) (lf 1130512371275055172) (lf 7181262891) (lf 7181262891))) (node (node (lf 385035) (lf 100062672109579) (lf 385035) (lf 385035)) (node (lf 7449468967) (lf 8043600170231632674868) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 116556286476372) (lf 6107603027) (lf 6107603027)) (node (lf 1859763) (lf 8781587002582412951560) (lf 1859763) (lf 1859763))) (node (node (lf 7822230220957683957892) (lf 1144040757645852683) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362526773) (lf 8043645207327418089526) (lf 4362526773) (lf 4362526773)) (node (lf 123709622509781) (lf 139646433427562) (lf 123709622509781) (lf 123709622509781)) (node (lf 3211535) (lf 7231979452087373643814) (lf 3211535) (lf 3211535))) (node (node (lf 120409073868947) (lf 963853891194765336) (lf 120409073868947) (lf 120409073868947)) (node (lf 46734412161093) (lf 954865382698156090) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332689952801) (lf 1130514567211335702) (lf 53332689952801) (lf 53332689952801)) (lf 3162443))) (node (node (node (lf 10000375941) (lf 1143997877296545816) (lf 10000375941) (lf 10000375941)) (node (lf 10847144912192639614982) (lf 864785691287486508) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 990904631520952460) (lf 117655797940296) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 69826572574827) (lf 1130522267685158992) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5435957257) (lf 963875882433953856) (lf 5435957257) (lf 5435957257)) (node (lf 16174817455) (lf 954862082686779444) (lf 16174817455) (lf 16174817455)) (node (lf 119311307415701) (lf 117655798104150) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114783959) (lf 7969669061156398088212) (lf 17114783959) (lf 17114783959))) (node (node (lf 963870385950048390) (lf 774702705905336344) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1414164371814563866) (lf 9371864823832450269238) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 122610379350171) (lf 1130522262853320712) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326235) (lf 7969876249829001691198) (lf 3326235) (lf 3326235))) (node (node (lf 88521223397517) (lf 1080947481506611224) (lf 88521223397517) (lf 88521223397517)) (node (lf 98531217821735768226848774) (lf 102261695742010) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1013431976714764496) (lf 1130531060154433562) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3473751))) (node (node (node (lf 9739988966106397196292) (lf 963864887317676076) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127554490237064) (lf 918828888695078956) (lf 127554490237064) (lf 127554490237064)) (node (lf 16040730831) (lf 131948912394312) (lf 16040730831) (lf 16040730831)) (node (lf 1144046262788341966) (lf 5903633718300100444168) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 5570224147) (lf 112159246712908) (lf 5570224147) (lf 5570224147)) (node (lf 3959840803) (lf 981883681524891700) (lf 3959840803) (lf 3959840803)) (node (lf 122610110881943) (lf 1144034160576118874) (lf 122610110881943) (lf 122610110881943)) (node (lf 1720444884563640414) (lf 8781370837496880168982) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 48930482233353) (lf 7084387477402337886232) (lf 48930482233353) (lf 48930482233353)) (node (lf 96114251522628260181950494) (lf 1008906380142968886) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 14832803997) (lf 1130512367516958732) (lf 14832803997) (lf 14832803997)) (node (lf 3195179) (lf 8560226107782356140102) (lf 3195179) (lf 3195179))) (node (node (lf 4228112407) (lf 8855274910680699322396) (lf 4228112407) (lf 4228112407)) (node (lf 48933166964745) (lf 105559827742784) (lf 48933166964745) (lf 48933166964745)) (node (lf 61029942616103) (lf 1130512369127571492) (lf 61029942616103) (lf 61029942616103)) (lf 3490145))) (node (node (node (lf 80999653353768227677749252) (lf 98965107064884) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 102266259734699) (lf 1008900881242652716) (lf 102266259734699) (lf 102266259734699)) (node (lf 101553901350691461298487312) (lf 112158239965260) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 811091) (lf 7231979435594699227144) (lf 811091) (lf 811091))) (node (node (lf 83418980732527781374738436) (lf 1144031962157006934) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 134152566751380) (lf 1080962874669400116) (lf 134152566751380) (lf 134152566751380)) (node (lf 53332287348809) (lf 126451891093604) (lf 53332287348809) (lf 53332287348809)) (node (lf 3252619) (lf 8191246163922941165590) (lf 3252619) (lf 3252619))) (node (node (lf 972865490711134344) (lf 1008889885857742872) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12953575585) (lf 8043645209526441345082) (lf 12953575585) (lf 12953575585)) (node (lf 123710025195727) (lf 1103490770289606676) (lf 123710025195727) (lf 123710025195727)) (lf 3277119)) (node (node (lf 123705863938201) (lf 981870487788011548) (lf 123705863938201) (lf 123705863938201)) (node (lf 50033081294923) (lf 963875880085143616) (lf 50033081294923) (lf 50033081294923)) (node (lf 1908841) (lf 1130511270018580522) (lf 1908841) (lf 1908841)) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p34627 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3eec20e8d5f086238aa60cc6cf1832306c3208c20a16b086411e50b383a607646d550b1828e256a857c6cf16ea2dc43208b6aa15b1b4c367869b0d1e0c641bb50ab9be2179471450a99be640dc6ab50a78da236bc6dc85e51f7636da852d08f1f45428e715907b1c814286320863d19bd427e020808e8eaf01bc028821d210a09bc3ab880f0ebd427601c8068a0db41b43ac509b80a2421283dc46720f542660e881af014a020484bc71d101a1c5284ac0430125424e01c808ea1231b4c3678bcb0c7e2f1a847c0570daa423c034816b02ce0722847c6d5007200ec0e646f980564194031823d0e16003c37c878f077940de22c9036a107114422a8e288e07423c842875d20ca1c0c69d87972105423e36986d11b5e37c43108389178e33541de818f0e0f1e6405287070e4d41963aa875d0df21c0c385879720c91bfe37f872101494236052871d0e421be437f870b0f2641968328062a11702941de87210ffe1e4a844c05100a637ba843c2170505421610e823ca1070e241de50378da240da840c14100d141fe1c484d1078141ee36886cf20f541f60108282a0f713942cc50799f7638ba83bc731024d41d606e906aa0e7000c0934b1388b202ca51cc6d3162628e41338b70a0e341bc052506ba0d60292612c7ff0e61306e3678c25183a190c60d506f8e6241b63ff8720a0d71c8c834cfb3024d419e8338dbd03c23642833c1d903ba3692832c0070779418e3108d9ea0c301b40378db0a0270714809505f809e0bdc0a38333024e1dac82ec80d0e59416e02f80a5202f405c3855059a08e1d2a82bc2c106e540ee81d8754a0ab07640935053837e4112828c05500d1413e4068754a093203c39c5009854e1b4c3678373058240848044f9388461b443678fbb086610c47198e271c8a014c2238385079e407c72784630b2a16642cd84c91f25411e406878ea03f111c02981dd014a1c7439086f90dfe1e943c9847b0ace0eea804cdd72012411c8275009a04e38348019009062237ec14b821d00a20c146eb901f201a01bc0a0815702c205746c78e4b1a8a038409c84df1c9e40440669049206302948188724a09f409c706900320120c446fd8297043a01441828dd7203e1b4c367904f015202d41b9837903e61d2c37c87550475413e8138e0d200640241888dfb052e01446eb901f201a01bc82482a7209b1b4c367837301660de422181f32097029480b874aa09340246eb900d0daa02e405e8d691a8a00e4814808f0392059c0345009a0060c146eb901f0da61b3c34d868f1b52013c0a5831905620dcc1bc9009024e1cb437c874b208e07cc05e82531a89411e0d590451b8240540d780c71ad1411636986d10349410e1538376a01b1a6c347805700b20c64806504181c204da81fc7330fde1d6a81ec72d2077203438550398182391281bc4310839402606b80dd201140d610080b2a0671cd410e9031847640be381875c8fcf20443f3502d8eba02943818724a0571b4c3679022a0531b4c368901aa04f1b4c812c2ad04fd408e1538372a0431b4c36782a706fe0dca80fc6d30da207440e98dc1203636a280ec21d0475406e07481a8a03307f40345017901a1c7280ac1ab035a06bc6c78d69202700fc04750118da2114c227900f9c663eec71e500d8da61b3c0568376a0171aac3708f759eea1b32802c6970d1e4012804cdc1200f1b4c36881a8a00b09242fa5003854e1b4c3678376a0031b4c3678fff856a0dca7fec6530ddd3fee28b84770c263f1a100c56104011c26384880a9ff31a9436c4ff783ca16927fac13306313fce356860b0d993fc60c581b49fdf1aac3714fd39fa61dc27f6c1071fd31a9c7f44feb8d720edc2694fe985c60bfa7f2cfe50b493f9e3d884b88d6f1adc3714fe58f5e20443ed4fe38d4a128c290855f0212130a7f0c6a505ca043417f4fdf893e12e27eec49d09711fe63fc86828e8b1d143d8c8070f611f0e3e188150e813f6e3e587e10ef13f663d68fd7902a1f0a7eac7c31fa720544004fd18a6e1a0c3e388070ff11ee640a87b885e31b4c1a4834b05e209f27e7c2d3057e02ca7e6c0210046174a100c2010112072a7e5c2ad04f53f26155827c9f8f1b342d18499900a201c3ee4491892202ac24c4fc589f23f0e24e84b69f830d241a682251f7f0ab413e4fbd86c60d227ddc461072610827dcc6a705f90d36369834c9f6f1b3c36c4fb58156083a7d7c5911f5e13ba7d9c7ef0e653ec617282fc9f5f164435f859489d71b0c275805b08c20f227d6c05b08c20f1a7d5c463084105d602a80d302e9032e065816b04193ea62ac843c9f4f1a4434e84ec9d833b3c76084cd1d9911fe222847e9f4b008c1c78391023e0bec3514fa3819605ac1074fa1819601540bac17500d13e7e0b28f9d81c204627cdc55908813e6605382129f2f1b3c3698bd09f2b034416a4f93877611ec7c8c78f1f1f20343d24f8d8d7a185a278c4f10d2613aa7c5c5bb0db13e262d686d89f0f34ec2998d4088330e3420c4f858b6a11742ca4f8380aa116c1e44419885e116420c4f8188b60f1a7bfc6990d163df62b086d89ef7089c13d47e390221f8a7bcc6990d163dde2ac86d89eeb20047b9c81510253dc625384a9004d3dbe2b384a10a693db627f847107ed3dae7b585010a0a2f727b5cbdb0a2e2ff2638c47308ee31c21fbc3b707ed) (ReplayFast.packedGroup 6 0x2dd2166c69b0d1e0c5c6cd822f059a096470d8b6316e618345b842cd8d0e1a6c17e8aa5065a2dca117c6870d360c2c18f83271bda093417e8afa81fb1a1c34d868f0da63e5c51e82c1056e2e0c07e822f20520c5c58883551b360c2c18f8ded1556093417e424f8bea17e42348664845f093c6d940fd8da61b3c1b940378d361a3c36786d3006e3e5c11782a701fa40a4801837306320b3c1248bcd178e0a2e33090e881fb08bc1538285204e1b4c01b88b511621b3c6d880fd1b5e0a5c10e827306ee1d8418282638ffe1d6480e40fd8d0e1a6c369824d1b5a0bf407e8aaa845f00dc117826285130d5458842639b661b4c14286870d36093c5c182bb04fe36c413190f71b5a0bf41438aab1ade353a131c2850da636cc1278b83057609fc6d8869b0d1e2c4487d90fc849f3e5c343869b0d1e1b4c1aa8b11062a093417e8aab065a2f3a117c69b0d1e1b4c8148317162208bc5c18327179d08be369869b0d1e40a418b8b110da21a1c1c081a9034a038c0fe82ff12d20c8455540fd845e2efa01bc69b0d1e00dc3b888150eca1d9c07e900d049e40a480183190da21b4c0d281ab2006092415386cf06e6436481486d52042093412982cf059a073c330807320120a248758263045e33ec3208d0284c70b6c6ca828b05f2370c697804f03a601bc1318147017a4132144c6cf0c663472127c28501fa409c6d88289049d1c4e35a856d0dc5093e14280fd204e36c413182a70e5600dc3b888150ece1b3c3698dad049e0ddc1b983111b5e014480e875d0faa1c4c1bf82571b5634ac0ae80bd0ede017c16d802d05f1093e153869b0d1e1b3c3698377049a0c6207ec24f1b66401c127872b1b6640a46cd804f050a42c46fe8263147237b480e875d0faa1cd407e80370ef61e2440f80d701c635ec0a381270256078435a86e2947340a434d868f062e1a1c34d824d1bba0bf4552822f16c51cae12783050e5640a48018d9b220228e48215101860a400c814830b1b3543d670984511c3942c63699100a0870c148018ded21ea401c34d8687045a0bf4182900301c635ec17b8abd064e2bea51cc30520060a14369830b070237b415d824d20a609fc6ee8d5d050e37f2395c305049e1b3c36990431b65093e14286d3049e28e439582850da640a48589101850243fe0109006a1630c246cc4a39849e0d3c14286d10d361a3c36990ff06a628e48148317164a0e0415d81a9034a09fc07181fd1b3242c46bb50ff849e0d3c07e9029147100de01b834f049e0d0416e82db147240a434386d10d361a3c3698317154a0bfc87cc0e3035128e614286d30e5736c4151827e849f0d3c12790f90e560d4c87e82850d361a3c1268259062a36fc5928b73059e28e43068b62a1fb0a14343869b0d1e36b41438d4f05fa43f418a824904aa36fc6b78aed15ea180c57d4d6f850a08bc17b8c111ade404c1c050fd964a2a941c082f7202635ba395c6cf16ea1cac1a7869b0d1e43ee1268314a1f3093c1ab872b21ef0934876c3071b5d1cae34d86cf1b5a3ee457e822f1a0d093e1a786cf049e0d5c1a88c210da21b3c343869b0da60e040d481a51a3e038c0fe82ff137a0cbc57e424fa0520d3c07e835320520a1434d868f062e2c941678633147103f634d868f0d9e0c5c5ba40378d0e1a6c367833d067e0b8416e82db04c600dc57e82ff05fa436436786d31b660a9c12b90ed1a5500de395803721d634ac12780fd1a9e0a1c12b8dac849f0a1481080cd0daa1a1c34d824f03920bfc84990d7138d093e15386870d361a3c36786d306ee094c12b831905fa059c4a640fd8072030c02a9080806f0a146d98d352052366c8778d5d0186424c87881bf1af637240a190291b36030c84981bf1b92074c8788d7b009e049c3968733101a1fbc394875b01fa407401b8ded049e3772877c28704ae3772395c6d10da643bc6d990291b3643dc6e481a920a6038c6ae8d7b016e051439550f7a052366c05e81490e5743cc026805f0e161c34406880f0eaa1cac80e8ded01fa357414390f5849a377207ec6d10da643c46bd80fd03560692878c6d10da643c2879c6d10da600ac0168d5d1af643c607181c1034d43be36786d3054e43ac876c3730edf01341bc837f1b5602f40ae83330ede1db43ea87ef0e261d6c02f901d005e36bc1268daca1d70a9c36786d306e640a486c86870d361a3c36786d3059e0aec1bb82ff0632092457c866115ea43a63209008a1cf0b741ab833ca02703148094d49829205146b890531a9143963bd87890f9a14da7c3c6cf056a117c3388664902720544098fee94fb36c43108db894e33e1c695447588ea100c71a4a658da21b3c54a8a7d14e2299426884031c51438e06e90bca1c319a433286150bf1437e22f80b2a1bb0e2400850db8186424a86cc0e3200d435e86b90d91a9206b46a750d9836606bc6b750d79ae236ac0d88d50a1ab37340e98d9ea16742cc6c881d11b2541a66e381d103a636c48148d988c9741a402887230eb602943258242a1a71b447018fbb1c014346368841d1836108c0158080a19f08742f28242a19b014480e82410bca3802865c0a520da4072864cd991aee34cc863c145024d43163a690c38ffe1c3a860c6211be142fe368845108aa37c47dd8deea17b013c052906f025d42ee40a8770a173177c2f28e30a16f0c2c5b54c1b8da2)) (q (ReplayFast.packedGroup 6 0x1b44369918d08ca10742108423004a0e0c1c6844100e646448c9917f232b0abc141519380da407e05f83db203d464614a918f818e02ca8c6c04d0da637347018e35017a368c157918b85060f6c6f88225053a3784861c0a5005e1c848618062a3131b3c33285f10cea38aa8c3ce4f09a236a28c2c6990d1e0ed427986d10d9e37f46cc8e091c1a134436e8caea307359481b8e40a30335a481b8e44a27f386470a8d5d0a6644fa8bfce091ab2381429990371c0545f633a8e04a2f336a48bc8e1ca2f71b7430d8cdea2f303748bbc339033145d67198dcb2106112c0d78c1aa2e7366c6cf9147229d124e39187ef0fa61c7c40787a11bfa434c6e38e091c1a102436e84230aee166c2cf84931c0945c636e9114900b1b443678dfd1b8e45647048e0d0dba15dc0f681eb180e20144d3516f867245263109147229145b66d285331b3d45ae7278533201d45a66d484511b3d459e8b38299053638442f88e1ca2cf368c6fe8e010be2444a8b2c7ff0df9458e86984511c194576889915ca01f1b4480751618da2384470c8fbb0a66384a8afd0d30a6638228aecdfd053638728a6c421229a0e347074a8fa0c21b4436786d322ba2ee40cc80dd151d457688383391b32382436e84d10af5456e12a8678a2b3371c0d68d76a2af108c23d511d828a04a26f3c04d029204a26eac04d049a09546f3911d1ba94556026802900c5454e34c85650d1e0ed427986d10d9e1b4c5dc8bab0a6613446cf5151806e29f46e0514f8c42103a500c6d10d9e1b742998a00a2270a64889514d8e3a2034385804d00620f5403147278da21ea43d587ff0f061e4c39383bd014a0e0c1c48299229710847014f8f8b3e3e3a4ebc1af13ad45261388639081517c636785f0a28f0a6419c800d001e06642038272a11b013484651459f7638e28a1c4d1217941de0a480dd0ffe41da88ec15d223935260a48d48a28305248745083a10638cc2268e3ca27f40dc709513da0c236c489dc21d205944e61ed8480a26f0ce45d651359f763842899d133053e0a846f651339bf60a7470e513182ba447a83cd0791c7144be70283cd092e19dc2fa512d8da21b3c6fe8e030dba14cc66c51118bca4442137c62104dd44ae36786d30dba0ce430e8bd0a25318845d9502da05a08f2137c26f0c721032893c44501491fde40887f70d0544960a790e8a247087419c828504d9442e36886cf0da6442c1a883551771448636886cf0da62c7c603835716fd447e026911d805e017a1adc33906b5446e264859b0b25446670682811bd1445e2cf84d1174917c62f88668a22b188471c511385423832888c3d5077940462cf848088af115c808510fa0da0902886cdd50ce6375a885c6d10d9e1b4c5ac83531611370e6e382811b8519160e990450da21b4c0d480e30daa07940e780c701ae06ac14b821d00de049c3968733101a1fbc3a587230eb607d405282430b361b4436981a900361b3c22186450166165415490111c9d44263398660a20f441c6e04281844a0a02883c3391c191cf60ed806d0e791e363ff878ca20b0a8c6f547818da60a3c13f473d86b6064c3c087d50e79440e84b80a4a203203c38f80a49f1f02942408f8f0e3943f61548678a1f7036c06c8daf2052365a140c6d3051a0a0287bd0c503e51d3e0268dc51aae02f40f9802b21ee1d3a45ac14d1169093e34b868f0d9e093a87bc0610fde1c42875d0c30e3143a606e8126a13f12842b38536a087195434b868f0be6116c33c50178da63e5e1498dd185460a0a6d1c6d3132d35b681490d902ed1dce40887729a93013405e81d303e6049c612cc250e99055636886d3034a1b5480380e3039e01cc8148d491ada05546c94d958992164c6de471b8f061c6a148c0c70522427a6b7c7650f09265e11382ab050524d649a80f301ee27ea49ac99701f624d260cc1e507012a3e6d286dd1b5128f6347869909e605b42744a39814a405c0304969802a00e40e781a6829b05346c9815f1a5105360a8814d1a5922d66d18dd1029234fa40fc057208120160b283808f8b19d433247098e121ed23d7c4990b491dc629b88170ecf20443e24765900e20123abcdb32052366a395c81105b61dcc19e42cd8f821f8440e428b90221eba144c2db067908be1bc86d3059a0a247cb40fd80a21b4c80e823b210e36c201bc0370d361a3c36786d301fa0a9c117828b2052400c1b9831905820b3c1248a910cc243a4547428b806e03f415386cf0da60ddc01b822f01fa0a9c3b282c1059e409c5488db10e561b3c6d782970eae17641454765806e40ac07e422f81fa0a9c36786d320ae2a5207ec0fd0d361a3c367822f1b661d9416282c1059a1d9c1a98d1d062a09541248dbf1a261804683476781fa08bc6d9876505820b3415b82c50d361a3c3b3876f84920c523b3c6cf0cc230646e04765845e36cc07e869b0d1e1b3c54a835306ae291c51b82cf15220c54395c255049236fc5478601150d0b3636782cd06a20d5c61042cd8d9e2dd41a98b24845f40a407e86d10d361a3c36786d3062e08bc1608381152a28dc1ab81a9034a366c07181fd1af6051c49f422f8d361a3c18b80fd0d9e0b341628a95146e291c1a9822f1b350b3634d868f062e03f436782cd164a307461083571b360c2c6f682551c36307c3068c10859b1a6c347831701fa1b3c166835306a2) (ReplayFast.packedGroup 6 0x39048d8c2a9234311943688421003e1b3c8dd86648def0aa422380bf0d9e1994334866b0bb211f47c891b4831b0aa48a582a9174a39040c691a11c121bdc0ed81d12362386237bc6cf0cd217645d28e39088a02fc036804d0da646f470c83770dee46ac71785f11bee0a5c89d51ab888a01341c491aaa37b1b3c33485d9088a02fc036804d0532029438f8721101e1ffc39c875f0f261d648a391b51c5e17c48428df6a36b01348d5c3db0779468636786650da609fc141801d04d30b2c059418d974a38e472084691c5e0e241ed82691c32063470491a1235307448d851a18da61b3c1b9837707b62e9471c8389088a013437b83bd0bb2425616786608def0c1471c8445017e01b402687930f2a1ffc3f787210e66029414b8df720420c446e9914122d9063636786d306ee0c141b98e41017e01b40268da3050637dc10b82251bca00bc031870b101a1bdc008818d235509a65d284691c5e0f6c1c480ab088a02fc134806d009a1b3c0ed90c31c120a64052871d0e3e1c84406880f0ffe1e943af8793077a1764330866b08fa108c2018425085209c47128d65050a4252861c04d0da6368c1418df7044a0a748618de4974b0aa45d2519d8f4a11f28c6c62d04e52e9636791a917494266368919c974b1b543688ba5231a1b3c5d28665213214cc3698e1322a70dcc7c3d00d1f9d2e961349099234214cc0ee806d0daa1a3c369869908d211947148e131f0e13cc8b6915309a215ac5d290210b85468629986d10d9e1b4c8d08665236a467c2108dfd003e3f3c1b951b58d9e1b4c7098e0306e646be164827ea3431b3c36984651c26468470150998d9e46a484c519d8842007c8dd50998daa1b4484c8465231b46bc20e5099a1320a648da853303ba09a4036804d0d9e45b471a80dd017e1124052871d0e3e1c84406880f0ffe1c2c3d287390ebe1e4c3ac8193231a1994334866b0bb246dc71485f11be20c3c10e8242a31b38d405f80ab08d238a41ed919d231a09b284cc53303ba01b4368901f2132119400f8420a36b1b3c8d491b4a3771b448d3841ca36b015c13486d50da2426414c91b508ca107421080b323730e340638440a36b14cc0ee806d009a1b3c71a80bf0892029438e8721101a1ffc3d287930eb246d433286690cd617648db8e290be242146f851b7889202fc02683db0902159c1df51b580da14cc71a80bf03ba013422480a50e421ffc3c9871f101e1d7c39c871d101a1e943858057015611a471483db233a09b48c6819301ae003400183bb00c246ce264814102714676026800500c546360d586d5050a46340478095008610ea8c6ce3508921b5436786d3087a358403e8b9b0ad611ea84cc53303ba01b480f919f21a6463484c501f8da638d470184491b460a0c8c58217233909a60c7818b032209a480f91b3056a1bf470c51b39b4a1b3c36986fd1c320ddc1b9830506f235248d8d0211ba5407e154901ea35b007c059501fa03e452e22f86cf0f89407e8a5806d0daa1b448d68465083a10842118383071a110403991b1052a0ad489f901f22c146c68d686d108ca107436a91af88420e34220801f231d46b68a5853304d206440c586cf0da645b470982b506ee0dcc18283791a9246468108dcca29714cc36886d30672464400e801f015a02bc141914a84d306440c786cf0da6015c13486fd1c320ad41bb83111bee46a48d2c6cf056a1b4c1bb830506e6013472080bf2356469471c51ab9c8201b422291ad235638228d6c6d321bb0b0413f46fd80da1b3c36983391c12368c157919f050637dc71c8217044a0a746f2802f0dfa46a472046fd809a1b3c05f8445205a02942ec871f0cd2203c23486fb21ba38ba134c0570d9e46441349161056a1bf48d4c45f0f891bf63698057232209a48b082b50d9e0dcc299818f00da1bf47c391a588ca0b4e05982d30cc93e1e71a844923591bf602b91910a664692134c057232214cc0c8818b031e01b402686d1076a114c8d491af08de117c7c3913f1c2602dc015841d0842108c1c180810e321c5c3ff880f0dfa1c7c008826901493e1e22f86970d1e1b3c36982b51f0e0ddc33483110bf146be0c7853300ae46441da8453235201b436a86d1235a119420e842108460e0c1c6844100e646bc14a82b5232644fa8d7c06d031e14cc22991ad0da2119420e86d508420e342208057231d46b602686cf0da6384c71a82b5017e0ddc18283111be246ae14b90caa353015c36886cf234a117c8cb8e031bfa107415a8665234f123405951a580ae1b5436891a308ca10748cf84211bfa0e3415a918f0881468e36786d31c06384c15691a1a0ae09fa8c8c533031e01b436786d3067246448af8da3055e0a0c10b919f1c52467422d87c4a33f1b4c1578283004a1b442328420a33b01343678e291c6a37c423480bf08920a748cdc669233317648165191867214cc0c5818f00da013436883b508a642648c6846f01a6117c8cb8e0322fe107405b802b0166108c040829522054636229853300da1b54368918b08ca1074210842307060e342209191018a464c05982af1c09462e02686d31c0638d46d182af017e462a84cc453076a14cc036804d0da21b3c8c6846f08be465c7018dc722fe107405e802b0846426414a917d0cc9465e22f86970d1e1b3c6d182af0cca19a433885f8a31b114c299806d0daa))) (q (q (ReplayFast.packedGroup 6 0xe0c14a868f1f761a5c2fe845703ba01b402686cf0da60ce45d580a5016e02fc60d91810dba2f2c2f290a897570a5434786970bfa077436786d317561b745e58bd10c7a0af45ea4bab8e461fbc3bf87210ffe1e4c22b804d1bf638cc713904307aa15bc1dd435d8dee0d745d580bd016e02fc89f917fa0ae40846e74bab831a115c03681dd0dfe0d7470e829b009a029439087ff0eb21e4c38e880d0f4a1d2c34786d10dee3eec34b85fd0daa1b3c3699057175647348bf8bcb17a218f48ee8bbb9c2240846e585c3177547761ed85e5202237b48108dc4a2ff01b40ee829b009a029438e880d0e96062c8bf91baa39b1b447dd86cf0da615ac5d48e1106e640841bc8dcb239305740fc4bab975638aa8bfc71d101a1d2c8bf8a3d9c2228f4810859f1b9546ee36786d31bda0dcc81083791b8a46b60ae81f2a2ff1c943ea87f1053617943285099860a0dda82bc6d120ad2eae14d804d0d9e1b4c6f98e15043a17941bb8305048528f636786d31c220dcc810837903ee372a1aec18d0d1e1b4437b8fbb0d2e17f437f81dd00da1b3c3698339053245fc36e8bcb17a218f45ea8bab06ba02fc8dd435d8dba115c02680a50e3a1c8c40687ef0f4a1dfc1af835d06f228f25d5c459213128f636e86cf0da62f4434786d11f761a5c2fe8bcb0c7a2f5445c86d5147a107421080b3213246e251ec6dd0d9e1b4c34786d11f761a5c2fe8bcb08ae02ac22c8bab0bca28f46f94bab860e37ba51ec6cf0da62f4431e85e507b61204808859b0ace371410a8a3d175545fe8bf80b7017e46028bfcdfb0532115c02680a50e3a1c84391880d0ffe1fbc3d287930efe1b447dd8e3308ae410c5d48e4520af116406a91ad08412ea602683db0da215bc2b583bb08f60e0c211841e8dff1b4437b8fbb031a115c0ee806d0d1e1b3c369869922fe387437f8da322be37f4158837706e64764182831106f240846cc84f31b8e03742688d49217a062c5d4864917551bfe37f82a30dfe06348bf8e1d0dee1b3c36991d904fe472482b9132a3931b443698283004a107c211842108b209fc1428fbb08ae0774036804d014a1c744068715239946ee6f985e51c55464e31f86412122062c5064e1da012387237fd17f0da21bdc7dd818d08ae0774036804d1c1a37ac6fe829f2376476437f9192a37745fc1538dfca3271d6414f86cf0da60ddc18290cca2ff46ec15291bb05461bdc36891bb016210841c1841d08460a540c6915f1c1a464c8e480b722fd46ee37b818d23b246ec6d191db22bd2e4636986cf1721476e6d1845700da07740269113014a1c943ea87f11c1a1b7432891c18bba09547054651a38219428ecc6d3016a02dc05f917f0506007405984590f02358a8ddc18d069e44cc36886f71f76115c0ee806d009a1b4c052871d101a1c548dd91c904fe0a0c14280250842107c22c8423239b1e048e691d78056020a8e6cd631aae357c1ed91cb8bca42328e4c6dd031a115c03681dd069e44cc02680a50e4a1f543f8868f0da21bdc7dd86970bfa1b3c8af8deb0bca344c8e0c6270c9d46ee03686d10da6383413f8283050a0094112841f1bd2108c7c9802f010635a237bc5330dee473437b82a5031a14cc71e86dd2376380c19c8df1060e0d3c34d868f0d9e1b4c18a8b16a3770a8c37b5043860e0d7a37bd1bb031a14cc71e845703ba01b402686cf0da61bdc701829b208647247098377060a4644052871f0e42203c3ff875f0e621d648e591c0a32302f48c851c99c061b3c36983390dba22e48e1c0d50165410e0c685331c7a1bdc701829b2376115c0ee806d009a1a5c34786cf0da6116c8e180a5017a37348108e1306721b745e891bf208647228eacbcb23a709542f9504388b638a436786d30cee410c71d85dd1795470e0c685331c7a1bdc701829b2376077402686cf0da61c843ff87310eb247448e18e12a3a31c943ea87f11c7a0a6c22b83390dba116c8df8e291c7a473c33586770c9e177471d51cf8d9e1b4c5e886970d1e47265ea82550c7a17cc5e551bf9c7a1a5c34786cf0da6472237bc18d0a6638f422b81dd00da46fc37b91c4a37f02dc3c08d60a3770634299845703ba01b40268e35017e46fc14a80a50e461fbc3bf82a31c0646ec8e6c2a71c2546ee1528533237638f28e4c5fd21562f2a8dfc5331c6a02fc0c68e3d08ae0774036804d0d9e1b4c8df91c51c060a6c052871f0e42203c3ff875f0e621d648e080592392384c1bb830523970c44810916d228237328e4ce3d06721b7405980d1238f38d436a86cf0da6170c6e68bbb8b3e2eea8e0c29b0d9e1b4c6f891c71c260ddc18291c0a38f37c410e829b00da0ce48c6d18d04d9471602686d31b460a0c6f8801d004a085c14f902d0bb20f2485551bf8a6638d405f818d1c7a115c0ee806d009a1b3c369846d076a1bdc701829b014a1c8439187ff0fde1cc43ac877f237e45848e1c377060a47046f88311224a45b28e0c04d203946fe2998e3d1c6a0ce436e91bb22b61b3c3698bd50cde46f612a8e3aa3770ce40ee829b0dba0d7c2998ba5860e37c237bc0af031a14cc71e845703ba01b402686cf0da6368c1418df10042085c112829f1bc20294017871d0e4220343ff870b0eb2017c11d8141060a04dc1bb916d061e384a0c6c6d1174a06347dd8465083a1084717842307060e3471283d50dee) (ReplayFast.packedGroup 6 0x455a8c1c22f0542076c0c6806d009a1b4436780a50e421ffc3c987312306368c701918b1c0241ec2338d990b32037426484db02520544703518b9b460e248c5908d809a1b4436785990b2a13241dd83df07b642328c5cda308ba38148e091aaa30708bc15081db031a088c888516f809a1b443678def20f6119c6cb859901ba132426d812902a237d21aecdf50b6237ca111c06d009a02940c686d305460a043c0827f05060a1400e82170446455c1ae8e28a2af1b5436886cf08ce16642ca80b309b6035406885c686bb1c7c40786fb0e3a203438a806d009a377c6af802f06b9088e036804d014a1c7c40786fb0e3a203438a9157005e456c6f88d570712088a8adc04d0bca40b28abc71f101e1bec38e880d0e2a01b40268de11aa60e240158223844601fa888c2a100da076c02680a50e421ffc3c986d10d9e380c6f5913f1c0241ec23391111b3144fe02686d10d9e0e242f283c123561324702845d0b3108be0c68de9069e1b4434d868f0d9e1b4c7068e3d1b4637ec89f9083088a101483d8e45063a36a47c2822f01ba0c3c6eb8b110316352289fce0d1b460d3c89981db00da013485480a4a223166406e830f099242f2854c7210ffe1d6438e880d0e1638346d18dfb069e44cc02686d322320a8c10c911f050608ec0a0801d00420c1418781371b5137a60ed806d0da21b3c23585950b3637a46d182b30be219943348e01219619ac2f690a91c161e3c1f0880d0f4a12048be50cba19638a47008445232e38aa865c3b5089a111c70191971c6942a636886cf08d616642648595009a419c1c483c1077617641ef83db0cd20abc846ce050b62381a833c3b51c06465c8c54de98da21b3c23585990b2a1b5434b868f0552199433486750ce617e402d84db0b8e1d8606880b28def03740fbc30f21790636368818d03ee1bdc7dd8e2f0ec237a44578e1923523896727829b08aa01b402686cf0da6029439087ff0e6238946fb82b106ee408418283112087374c8a08da49c4b0a6c22a8a3c915f37a403681db067222ba6f4c0b7017e460a5c8c643179922be3688fbb1bd2393c717845505360134052871d101a1c2c39087ff0f261d64457871f101e1d7c3d282a520ae39045c891b50bba09547264b9185361b441c1800f083e09cc2118b910c7e11f2457ce4f053638bc22a804d0d2e1a3c3698df70bfa08742f28243115e0ef41df8305061e001c2648da500c2050409e4761831a07dc72786d10dee3eec717845500da382471286ff1c32076c3b04e2583ee382437b82a323b137a63688fbb1c5e0f541ed8e25083239023b0c6d11f7638bc15190c320ae0f6c72046f7831a07dc727806d0d2e1a3c3698e390dee02d405e80b7017e374c6b28e41204238643c08e090c420ce44598761054a02cc22d8e2f04aa17cc72685dd178d1d8636786d317a202dc6b287811c1202fc720809b1c9e37dc10e82730ec21ffc3ac8de90c82177c5e68e0f8cee39326f4c09b009a4212631cdf71c9e1a5c34786d31c5e2f562fe8bcb8bca2f1a3c0c2a30f011bde0c681f71c9e38e4228806d0306013436786d30dee386437f8e0905362f2c6fb82b106ee408418283111ba60574833907522d92f2e0c681f71c9e1bfc704829b147b01b402686cf0da60a9c81083771ba60c140e890ca8dff01b402686cf0da6368c1568df705060ddc14f8217060a08ec3ae87d50e4a46a405246f7831a07dc727845100da01340ed82a1014a1c7c40787390ebe1e8437b8da322de382237bc18d03ee393c228806d03b6013415080a50e3e203c3af8df70dee38243108339043a09ca37bc1f7031a393c228806d03b6013415080a50e3e203c37d871d101a1c540fb806d009a1b4c151878104fe0a0c6b28285042e00ac1aed1d700fe1004111c189002107de0c686f70dfe0d7411181f7017a02dc05f913f056245fa0fbc18d08ae01b40ee86ff0dee0d741118e1d0536013405287210ffe1cc43c9871d101a1e943a586cf0da60a9482b81f7147a38541bb917f060a0c445ddc15d21d2368251ed0570da23eec36a86cf0da647345e88bbb0ca3013436883db06be18f45e5435f87b60134368835e83ef0a9482b806d03ba0a6c02680a50e3a20343a586cf0da6062c0fb8e1506e645fc1bc91ac83ef0a9402680a50e3a20343a586d11f7628f402680a50e3a20343a587a50e421ffc3c982a503ee1b441ed86510efe2f2e240847d0ace108c1dd8383083d1dfe367863d18c5194602680a50e3a20343a587a50e421ffc3c981f70e4a1f543f8865083ef415c36786d30ad6473470a837322fe0de40fb422383ba01b419c82a50da23eec11180b7017e460436e877f017e016405a80b308b21b447dd8e2b0bba2ea612a8e428eff1a5c34786cf0da64752111c29904450d7e8da83bf0706159c8ab841e8447115c02680a50e4a1f543f886d11f761b3c369905704461b745e8835f0c7a456c5ea435f8c9e19ac8e74223a0ae115c02680a50e461fbc3bf87210ffe1e4c38e880d0f4a1c2c02c86d11f7638cc7228ba907b60d7c1828bab0bb2092c1118de9005e018a5d5c3db21190d7637f86f7031a0d745d58bcb016e02fc153913e9797063437b86ff06ba2eac36880b108420e341c1829508ae0774036804d014a1c843ff8793054e063470e804d22c237b48888e0e97571b440588421071a)) (q (ReplayFast.packedGroup 6 0x41a438347178312357438b902103a235425cac6d500e610a421e8b94972f1b3c3698e032156384c13f909106e60b245e44b958d9e1b4c5cb8b9b0c862e523d3c189031a11ac70e8443015602c4057806d009a063c0c587a708661c5c3c08dfd1bd6408414f8dc702ba413238bc189031a11ac70e84630886356438b8d568f4f06240c6846b1c3a118c2218e031be21c5e14f8222886700ac1c4842901021c6438b87ff101e1e4c3d38de883130634368869b0d1e1b3c369834f031202d405e80b7017e38dc19c8433116644e460d90e11f0a37346e58dc500b641ec8d0831d1b26375c8c0c30f0c422c42870c8b3069e159434d868f0da638ac71a90a3237a37cc02d831d061e468458886211c8922ce22e84671c5510ce0c68189017a02dc05f90e11c6e0ce405a86d10d2e1a3c36786d3076a22cc2ca913913be43448c085fd206e10746e78df3086616cc2f289d7171544e602c91d49167063423188b2a1c31b443678d631f0a3542868c3b50da21a5c34786cf0da6277c2fe8f931f0a37346eb8dc50c422f2a7c9ce351c8a18841174e378da21b3c5ea8f851b8e1e046a84bd59ac61e047024ba99c1a1e046b449df8d2e1a3c36790e09167062405f80b7031a1b4c22e846b211a38d46b187811c0a0ce4310822f171a02fc1f08ba884e31ce43af87a1227108be1da86970d1e1b4c5ea8df28313063436886cf045e0ce413884630b2a06244598e210da2063423184210d9e165400f91a113bd388e316826c93bf1b44231841d1f760ff40c186d50d2e1a3c36786d3201e17f42258c1b1c5601cc7c2848922ea072c4ef919313c122ce0c486d1031a1b3c13884630b2a08bc19c829908aa111c4598e210da2118c210801f2341275e1ef83d51c4522ce368818d08c610841c686cf083a01b40c186d50da6389c7c991811c8a0f547c28dd70396275a0c4c6d1031a1b3c13884630b2a16642648421071a0e0c20e8423045e0a640ed806d009a029438e8721101a1ffc3d287930e6222cc0c4916f1c431b44210838d003e107415290570166031c7cd418984e21b440c6846308420e347dd86cf0b2a107421183830b321324117829900da076c02680a50e3a20343d287210ffe1e4c4598e1f00621c7c40786fb0e2a166c10e86f7002236740c484df21a238b41f8847a916701346f483bb07be0f5471185b11c4109c6117833903b60634036804d0da21b3c13884430b3213248d688b31c52016c83d84db1b3e38dc06e815102521ccc3f7876323620a948ab45f1856617c28d8cd9f08860a641a7869b0d1e1b3c3698df1063a08741878273162e191c8d08e3c916706341178271235a1b4436784430b2a0ce43698451088a0ffc2028b97116646c48e78e450916475615280b2a39f0acc8c451b18da622cc221834f0d361a3c8d09083236237ec83d830f063a2c428d0c6970d1e1b3c15486650cd2455c8d051ad876a113422390831c6a452e154914a84e308bc14c81db031a01b402686d10d9e029438f8721101e1ffc39c875f0f421cc413891ad227238a483d84671b3e166406e84c909b604a40a88e36a35b09c4117829900da076c02680a50e421ffc398871d101a1e940c6913b238246b48e6c6d10d9e16542cd8e30a3831b44367913b0b3213240268e332362136c06e812902a2392a718c2a50d9e46242f886650cd619cc24083f31c6146b6368818d0d9e44ec2cc84c9045e0a6403681db009a029439087ff0e6245bc10e86f7235a46c28ded0a31b4146b615491aca36338cc83d8da88def076c03686f6a35b44ec8c18e332337016c8ab5183809a1b3c8cd513b88ce11ac7194271845e0a6403681db009a029439087ff0f261c7c40787a10ebe1ce419c818d0da21b3c1389139227616642ca84c92352460c1dd51a987be0f6c71b85b11c69460e3af806d001e1874139513b845e0a6403681db009a029438f880f0e721d7c3d08271227244ec0c6845d1c6a0f6c03681db009a029439087ff0f261c74406870b229246d42ee91bca29301340038062a27709c41da822f053201b40ed804d014a1c7c40787a10ebe1ce489c8df1215644ea89cc3390532076c036914884e308bc14c806d03b60134052871d101a1e940c686d10d9e460c15282711c7a11ac332914b0b2a19ac71a859b227109c6117829900da076c02680a50e421ffc3c9871f101e1d7c39c871d101a1e943858339031a1b44367914722c60f6c6f483bb0846100c21484c922aa09c42cc8285015611ac0498d68a3070ed40c686970d1e1b3c8c18e3d08d6438615490e0a34319cc2fc5183845e0a6403681db009a029439087ff0f261c7c407875f0e721c7440687a50672063436886cf228e460c84691630b32165415484c91c8a0eec2d8919787be392a8c1c04d0da21b3c1ed8de90776100c26482730b3208742358dfaa2c7013436886cf211a16642ca84c907760f041ef85d90cd239142d88e4aa11b11742358e449bd3013436886cf07b60eec88d847a845f076c0c6806d0da21b4c1178463084200946f48dd1211943ae8758082a11b0ff48698455088e38348d88e049bd31b442318421004a1b4c6e886d10d9e118c2ca859b08420e341c1841d08460ff402690d31bfe42341ea878f0f2620343ff87a50e4211ec0528e05052a4684889422f831a37a4117918308aa420c8b1805b0546) (ReplayFast.packedGroup 6 0x1b442e1818d014a0a6414e90671bee37ac6e287810b3e10f46ab842918d9063623280b1015e0f6c2238081009a1a6c34786cf0e3e1c8440787ff0e721e4c0c483bb236a13242ec86610ce606346d3cda70bc237dc2688d969b4f39342688da68e2f02bc381c69b0d1e06360c68191862a04fa0c6c1db016201b4369802101ae03841418199032a0ce48ac418983b60204036800d0712066419c9066810306340c48081016a02f405f877f054e40846e7845d0e05020638b8dd501021b440c686cf032216542cc8189030e424406a9138a1231b5471584db0b8d41b63a581f89bcf03746f34717a0da06340c89075054e1c5a836d06d0c7602040c486d11c2242447dd90f4a0db3754368818d0d9e06442ca85990312387436a86cf13be0aa40c384db0cca19d42e34dd5831206440c686d10d9e16642ca80811baa0acc70e844b1b4611bc264806d0daa1b4c152906d06ee40841828311183642662e384db1c02367414d90e2a0db06240c880811baa0acc70e844b22ce41b2159c6cf0da60acc2f886651c220b3c1b94dd588de06340c881891baa38742259075212344cc83650758da21b3c2ca85990daa1a6c34786d3054e40841bb85c709be0c62836c081031a1b4436781910b3213240c4806d009a3e46708907b09b6366c70b80dd03b20544052906f025137560c8818d1793277c154919a971b029438e8721101a1ffc385879300c2001c1dd477f8da21b3c3bf49dd87060e245cd8e348eff38547c28dc8882f0acc20b4081876a1b440c686cf032216542cc818900da013434786d30d32020471082a50efe061c4ee8e1d21062e5c14d8c1b014a2f247098b8d1c69306e0c186cf0da607448598dc906220dda5e4c3890992013438e8721101a1ffc385879307760f846ea4b979b461b4436785950b321a3c36986991c0a37f45c6c5b106ee0c4427749dd854a1b3c36986650cea454c70a477f81020a94368818d0d9e06442ca8e211b46166c2cc84c9031201b402686d3088e0f6c20b8e1d0efe384c701902106ee0a6c6e68305062207448718d9e8eff06240268191031a1b443678599099216542cd8081054a0f6c20b8e1d088e01b4369838907761e3c3c9880d0ffe1e94390847b0852100c3bf80a5031e2e323bfcda3053635640639138882f111c36786650cd219ac2ec877e81030ed40c88189031a01b402689df1c3a115420b8b9706ba1e4c3ff8721014a074404081871b9a3724117c2a722fd061e36886cf1f0a408470a408183120ed40c889df1c3a11540368417172e01340c6835d0f261ffc39080a5030e063c0e8878f101a1c540c186d50da21b3c36983fd21a238dc039802b0102100c11789dd1f0a072a1aec455076a1b44367859909921654026835d07060e245cd90ab23520efa5cdc6d108412e5e14a829f226637cc38bc0d50e074034059435d88aa1b4436785990992165402683bb07820f7c2f2835c882f06241da819113be387422a86d1031a1b3c2ca859b0b321324036804d07b61c5c20b87030bca2e6c6f6829b204202940e88dc48e0701340c8818d0da21b3c2cc84c90b2a166c0c483b513be38741ed8717082e115434786970bfa01b41df8b970f1e063c0c5880d014a1d2c3814b9b876a1b4436990ab0bca10846f580251ba12e5e22a90910eff0efc7c88480882f11541da86d10e3a1c8440687ff0f4a1e4c23d83bb077e108c1c1841721551c5e1ed8189076a06444ef8e1d08aa1a3c34b85fd0da2063436785950b361664264806d009a0e241dd878f0f2620343ff874b0f4a1c84240847b0806088c0c7818b014a1c0e14a829f2375088e33586cf0da62f4432087a683231b3c05886d30312063423381911c220ddc182846b1c3a110c036804d2042372c0e8815d0446368c1888e010e2e3672111c18d08ce06440c48e112042372c0e886d301621b3c1bb830508d63874231844300da01346f7829f0446029483690cc83231b3c05886d30312063422e81911c2a0ddc182846b1c3a110c036804d2042373c0e8815d0e06368c1888e051b421c5e14d90748e0706440c6845d031238548108dcf03a211ac70e8463088601b40268df3053e1794111902d043a38120c8c189031a11ac70e87170536118c22180b100da060c02686cf0da61c0c0c88e1306ee408418883052166367c0a79074832306440c4818d08d6387438b83db17350646381818d08c602c40c486cf0da6062c0c8877f1c260ddc1b99021060a0c441bc8dcd1a92367a3bfc44300da06240c6846b1c3a1c5c14d804d031e029439087ff0f261c7440687a507b61b44367838923560eec26485930b361204320877e8e0706240c6846b1c3a1c5c14d83db08c6119c221806d0306013402e86970d1e17f45cb8bc921561c0a5e4c18d08d6062470e8b9b8da618845c64b97831206342358e1d0e2e0a6c2318443016201b402686cf0da6063c0c580a50e3a1c8440687ff0e961e4c3ac91bb043a17948d582432132384a3d3c6d321222f2238bc18d08c6110c05580b10312013436786d30e2e368c7018dfd07120ddc1b99021060a0c441bc8dc720d236640a780dd1a92049c0d581af22b21cb43998d59007e20343f780910f4a1e542118de88e2f06240c6846b1c3a118c233845d088602c4036804d0d2e1a3c2fe87a7172e2e5438b87811bfa37ac810829f227e)))) (q (q (q (ReplayFast.packedGroup 6 0x11263688449088a41e26b3c1db0e360634040806d009a1b4436786d31ace44cc05287230fde1f4c8c7805b21c237dc6fd86dd177215dc19c859f1bd6371489fc2a30ec143863688fbb00da076c02680a50e3e203c3d080810d9e1b4c87083f1227e456419c8bb922a6076c03680810e3e203c39c83390332035c02d90cd22f2392c0b684e10271456639187ef0fa61c7c40787a103b602040369159215144fe02d806d03b6013405287210ffe1d641c1800f079217641838242a1c31c7c40787390e3a203438581db010201b402690e1227e45ee19c81990006018a8a9d14f22f544fe3688fbb0e3e203c3d0808100da1b3c854913f22a5463e36886970d1e1b3c3698e2f1c6617f436e8cd91772337c483863d0672338c70090c38546464a6b3c0810da21b3c36989df05521994334805b1f7619ac33985d92326430c6b38df91bd60fcc8684d6783b60204036804d053a029438f880f0f4245fc1f98e3b081210a48c78d66a2ff0134052871d101a1c2c03180052059430e0ed806d009a001c00690c31bee37e41f98deb22fe0a6405251938da609a413f517f810201b4026871d0e3e2034407870b0f4a1ce40308481202206540a0859b1b8a06ac068820ea187003c0ed806d009a0a74816471b831a0204036804d0da202c4221871b1c3238440ee8fbb08d2384c8998e1d014a1c7438f880d101e1c543af87a12122001c00790c304de37f2861c6d30f0209fc6ae82850852020a848d14f081237f421487811ab91c6e221818d010201b402686d10d9e1b4c0ed871b2266029438f8723101e1fbc3d087d3151e3eec8618e272122456419c914f177245ee36e8e38a2b311bc36a86d10d9e454c36e857708e2102463790d30f0210f28a9ce391c1210243c084291ac942460c6804d01021c6c221806d03b644cc0528e27151e1c7c40787390e461fbc3e986d11f76454c86183f10e421ffc3ac80af0706003400781990672424426483cb0bb208f2848c1db088602c405786d30dee448c6d28e091c8e0a0c27090910e2d389e38f880f0ebe1ce40ed806d201e42a48a38e26a2a71b443678df71be245ec6fd50c38da23eec38f880f0f42020436790e11c4e430c89fc6dd1891430e0ed84430162020403690c29c4f1c7c40787a10e72076c22180ab010201b480790a908120ce421184250852065c7138d690356010c04850c3a18638e48a78e08a2471b742bd50e18e3a20343859148951f02c404086d10d2e1a3c36786d31c5e38cc2fe86dd1772337c66c83390c7a380467182c504fd1c6e0ed8443016201b4369846508d238a46f7829d014a1c7438f880d101e1c5439c875f0f4206442048007228e0ee6700878104fe357c142808283230a74055806d084610942148e1f1abe1e040218e012246024a0c6c08100da013436886970d1e1b3c1da844707b606344ef91330bfa064470c8ded1c3a07742f280a519b2335438e87210c7e20343ff87a50f2612042b6870283230ed40c689df22660f6c223808100da060c02686d10d361a3c0ed80a50e3e1c84391880f0ffe1fbc39c87930fa61c0c264871b01a20ee4210801f004602cc1518191151d0ee639087ff0f261c7c40787a10d1e0ed434b85fd088e020403683b9236a438485585e5081244de8a7842921c737ac3c08d56a1c302041ed86d10da642a4868c339170d0ee636886cf07120ee471c8e3d21431b7466c471b809a111c1ed83b513be1c843ff87930e061c7c40787a10e721c7440687a50e16076c34786970bfa020436886cf219a1c6c20e842108460e0c23e90a123691c6e23786d50b860f6c22383b5010201b438d91b5215617942078df71b8a18f480850cd88de1b542e180810da21b4c7278dd72152167c89b471b810201b402686d1000e00341c483b900c206546e681eb19851c0e1da83bb077e0e0c1c48b9b215638f20c6c3db088e0ed4040806d009a1b4434b868f0d9e063470c8ded03ba1c0c70e91330bfa17940528cd919aa1c74390863f101a1ffc3d28793090215b41df47038162111c040806d009a1b3c2328e1307121c0c8d585d90bc219843398e1a8e071e443c9880f0ffe1e843908409014a10a414b86fd9aba1e046fe418d87b6111c1da846f00da01340ed818d226611b4052871d0e3e1c84406880f0ffe1c2c39c87930dfa132438d870320ce05040b28061000e00b48da8d8f0bca35d2381c0af01021c0a38dc06d03b6013405287230fde1f4c38f880f0e7202c404081830da62a3c8c390c30506134410b915b1b2d1bf639087ff0f261c7c40787390e3a20343d2870b03b602ac1ed8447010201b402686d107760efc1c18007001a107c0308199032a108c0a08339035611ec854859b03d617941078dc4831b076c05880af088e01b402686d3031a1c6c26486fd014a0a6414e8df71bd6134426582831b2e37d4848c02102da04e237ec71b099211940ed80b107b6111c040804d0da21b3c369871d0e3e1c84406880f0ffe1c2c3d287390f2606248da85d90cc219ac33984811b4e419c0a0806100062e1c624856d0df9419e0578dd58d361a3c3ccc31502791c6e23281db01620f6c223806d009a1b4c63680a505320a748338deb07121e0413f83bb1aae0a143cc84290e36475a636c04d0e3e1c8440787ff0e721e4c0c483ba831b11940ed844708de0204036804d0daa) (ReplayFast.packedGroup 6 0x2034407870b0e961e842048429029a0a043c08d53226235420a6cdc700ff167c8e4400f87b61b3c15386d306ee0c1402680a50e3a1c8440687ff0f4a1e4c3ac807f236a003c121407f8c76408415386cf0bb21784330910d0cd64042003c0810da2001c03f8e1501aa0534221819721ea0d7489a414d800e01fc70a80d5010201b402686d10d9e053470c877f08ba07440cb859922660d7426480a51c221c8483d87ff1b361cc46f3414d800e01fc70a80d51bda0204036804d0da207740a6819722663874052871f101e1d7c3d0835d1c22016c7dd8e1301660a8c6fe821d04dd0d7670e8ded0da21a5c34786cf0da60ed42f285fd120233545d88cd9016618fc1518cd71bfa0ae41338a76832f1b3c15487c4829b001c03f8e151bda0204036804d0da21a5c34786cf08b2116c22f8e131c2217f48998e1d071217940528cd519b21c8431f87ff19ae1e4c33b83bd07c2386a03fc00701021b4434d868f0d9e076c03f8443032e16642ca8bc90b360d7420c8fbb20f6136c18e91692216053485f830f16b2191c5ab414d80ba1b443678e452382392c7c2872d029a375c406906c88331b4422186cf0b2a02040c186d5210638ac81b84191f0a16c40e58e1f22ea38b41f589ec86bb1b4422186cf0b2a02040c186d3076a11548418e4520ae10642d882a313ae441c5c3419788861b440af84571c9e11542289145231d057e22186d10d9e277c15486651f7619d4720844f1c6901fe0ed800700da013403f8197179244cc05287210ffe1e4c398870306ba45bc03f8007032e076c036804d01022f2489980a50e421ffc3c987310e060d7438e880d0e961c2c36886cf0b2a166c2cc84c90aca017434d868f0dee46f47c285b102be41ec18e8d93116a442c0fc415f9b9638b40af81f5223e06ac0d78ddf0522357a381c6d10d9e16642648595009a39148e085b1232e1c0a0cbc0810da21a5c34786cf0da602c422e846708d6118c84688b31be638d42fe85e519aa2ec466c862106a618fc8888c03235e335a03fc1db000e020403686d10d9e1b4c03f8799032e37dc6f98dfb0dba03545dc890701660ce4882419783b601b4026800700fe1e6489980a50e461fbc3e980810da21b3c3698f91076a3eec0cb8a0106722ecc8b88bb894031b447dd83b500b6076c03690871402434c15191c4a10f390470480d50e35280602d806d03b61e6404086970d1e1b7489185770992166c50080b3054644ba500c1830daa035406380d117aa373c0e581af1401065e0ed806d009a029438f880f0f421d7c39c80811c8a42a480780d5067208748a38409032e09b4211807d03560a1404a8d689f2344cc04086d10d2e1a3c36786d30bfa463c7c885e5120233545d88cd906721b7431f8e092186335a7c8c71f101e1d7c040806d0da21b4c8548339043a388c5d947998d9e277c154866500b619d48c98df31c0a0a7410e918280ff076c003808100da013436886cf0da602c43cc9133014a1c7440687150e161d447c88a8f08b6390472286dd17720ce47028bd505020a0c13f802b1bc6005c0108217050a447c118807f02820bcc07981ab022e361a7c8c1db00da013405287230fde1f4c04086d10d2e1a3c36783b50bfa3e446fb8dfb0dba448c66c83b718913e460ed806d009a029439087ff0eb202c404086d10d9e1b4c7c885e51762336419c83570dba382484382429f23076c036804d014a020436886d31c9e3914854845923a237a619c861f17651e6605880af03b6001c040806d009a1a6c347846508be11a471a8e411be638ac1c4829d014a1c7c390880f0ffe1ce43c9818d20fe0ef41e08da107be132471f8717077305b43cc418d8d9e17642f086610ce6390a003c18d0772001c6f6818d010201b402686d10d9e37a42cc8595179213242cd91331c3a3e4436886970d1e1b3c1da83db032217942fe878f19b2335440690e18c7e1e942404de9810201b4233846b08c6384470e8e130bca0e248d590910f22359e40787a0800f063400383b98886111c22584451792403a003c1db031a11bc040806d009a1b5436886cf000e16642ca84c9179244cc052871f0e42203c3ff87390ebe1e843c9873103220ee48e0916f00b63eec83d84db0dee45cc2e3913f22211c6e15180b287731b44367859909922f2403681db009a029439087ff0f26064438f880f0f421c7440687a50e1616542cd8def1c661bdc6ce84df1c5a0fc423d84230772107471443b9810201b48a48429229e357c3c08e00832301341ed8702800f076c0c6808100da0134233846b08c644cc052871d0e3e1c84406880f0ffe1e943d08793000e37bc6f88dfb071244dc6f4400780da076c02680a50e3e203c3d0875f0e3a203438a846308ce02c404086d30e360f6c89d8e29032210342048621000e0ee238dc06d03b60134052871f101e1e843af871d101a1c2c347846b0d2e119c2fe8463015e020438d8e2903224524204471b80da076c02680a50e421ffc3c9871f101e1ce438e880d0e16020436886d30e360ce40cc8bb101ae003400180dd0bca0eec03091b31b511c6e03681db009a02948e590a8831b0204036804d0da2063438d84491ace38646f68e1103ba016c7dd8e1321c244cc70e80a50e3e203c3d090910706003c8cc83c8a1c31b3c15486650cd219cc8c985d91c3637f41f9829722fd)) (q (ReplayFast.packedGroup 6 0x204036804d071246ac1dd84090bb2134421184290cc245546a682c9012505b634c868f076a13cc23786d50b861b446e38d990b3e1344653400f82da003c0ed806308ce3842007c16d000e368c007915d010201b402686d1014a1c7c40787a1030a10366fe8e111c3a3eec7098621084e10320c2c0071b46003c8ae806d009a02940b6846f01021b4436786d31c4e0614219833917662ee4310863f0c862ed45d886790bde38bc2318e28886738242338e00830b368c36886cf0da61b745dc8cdf0672186c869416d801e001c1528da3010201b402686d10da60f6c0b681db1836018c6fe8e1d08c6384c1c4862121222ecc3d181850ffe10cc4ff870f1aba07146bd802d02b201820b6c0071b46003c8ae808100da0134052816d0e3e203c3d084cb1c3238742318e1307124242265c0071b46003c8ae806d009a029438f880f0e721c74406870b02da0f6c040917b081f368c704846303bb1c843ff87931b4642a48c58e0282db003c003806d02da38745d585dd04aa386a0c4ccab077e190c657416d87b6020436886d321a2476c003400f800e368c04086d10da611ac232846900c6003c7088e011bd238a2031c1db03ba3862007c46b000e368c036804d001e02940c4806d009a003c05283db08ca11ac00382a51b46016404086cf02be1c0c39f82991c260e243d486610cd6018c406878f0e6e1e7c1dd840f09921344265826b1b36385c0cc816d01ae04e2031c04d0e161e940328063090205040ac802b0b3635ec6ae81c51f691ea61c483db010201b402685d923561e3c3c8880d101e1c2c39c87a100c6103c001826b03311cfe0038da300da013400780a5010211ac0af870307b61194055846f054a1b3c6fe901f07121f14330866b0e7e166c2ce8e070f521c2c406878f077613446cc816d059e08523d4c04d00ca018c0a0815900563ed46bb81c51ab11cfe036804d09021ea43d587a50ffe1e0c406870f0e7e1f3c031857700060d640cc415f88de1b540f2859f0b86057a3e2c3db1b4601342ec91ab0f1e2034385806500c605740a7816302b200a401580310e0636647038d771ab237fc0e284bf1f3d003e1ed846508d6001c1528da3010201b402686cf0e3a1c7c007880d101e176438587a50e7219848aa866b08fa12043e28e1922f638223e2c4230d9e119400785d90cc20f6c05587c513ae384c214874f1ab9275e04086d10d9e1b4c63683390ada2ee23e2c4230d9e119400785d90cc202ac237806d1bfa407c2148d590e9f0b1404947039b920a646e341899c320a64704415f8da21b3c3698bad1996331413583591bf9003e39087ff0f261c7c4078739235646d40c48e12800f1a6c34786cf0da6001c15383770632003c22181d1089e277c83d815e889f0a9c804845708aa11448519057210641ec71c41d1888611bc22390750891003e00382a7201a003c22781d1238637ca0e8c44f001e001c153900d20421c0c0e891c31b9d1c0e003800f0e0627b480447038da60a9c37fc6cf0e060dca227c00f0da6001c15386cf06e6408404086d50da211bc83a85c3089e37146fb859f199633147c38665198e18fc804444fa042113c36982a70d9e0dcc1a786ff1c3a1c0e1678664801f001c810874f001e0744227845d1b9d003e3a78007001e402403687030f8a37cc22d8dee8f8b1b3c15386d306ee0c144eb4799809a1e62381c74f000e003c80486d3054e1b3c1b987031be6415c6f883890f8a0a6c86e8dea8e07003c003870320111d3e00382a7201a40843a78a0103a2113c8ab8dca94031d3c2378007001e4024347869b0da60a9c367837306ee0c641bc9021010201b402686d50da227b46f78dc520f605742e18df70b3e332c66281f90c92412a4f6c6d3054e1b3c1bb830500da275e026829f014a1c74390880d0ffe1c2c3ac88b50f33057402f800504751bfe14f806d009a029439087ff0eb222d423786cf054e1b4c1bb830520421b542e18799147a1bfc70448b58d9e0a9c3698377060a4084026823b203a08646e1479980da013414f80810da21b3c2cf8ccb198a190c323474f800e003c80486cf054e1b4c1bb8305204201341ed874f014207446e285e520ca09023a7c68f001e1a5c1da85fd07b6001c80486d3054e1b3c1b98379204202043818dc502ba1e642318df107121f1414d8deb0f02355c0d7874e8f8b001c8108dc5054e0574007900901564034040806d009a0294826871f035e203c6ab87a10f02453c6f547999b8a11bc36a86d10d9e170c6fb859f199633143218cc28e071b3c00382a70da60ddc182806d009a0a7c2f28646801f1b3c00382a70da60ddc1828373204201b4026846b08be11a4227800f1be638ac0c68647052e43747024647a21e0292007c007204211ac227845f0daa170c23486d3054e1b3c1b980810da2003c7178dcb0b3e2eb466282c104fe29cc1338e00889f07740e88dd2801f0f6c22f800720421b5423585c30d1e1a6c36982a70d9e0dcc1bb831906f2020402686d1001e37dc6e2859f02ba268c0fc81330e9a329c3ff84cb0e1e37d40308169005a35d2007c45f08d6001c806800f234909be14b901c801f001c23286d3054e1b3c1b9834f00da003c14b844f23460e2413791aa889f1b3c36985d90bc2198433982c904fe382a137c6d3054e1b3c1b9837920420204036878f0f22) (ReplayFast.packedGroup 6 0xa946d1805900da013436786d300fe04a48108377060a0c4432491892012132c14d80a50e421ffc39891c305651926036804d02da062414d80a50e421ffc39882b308b61c0a159c04d1776373a094c07f001e001c1528da300b20204036804d029a46248b380a50e421ffc39884db02520acc26544dba3863852159c1dd0565132e8e18e04829b22cc0a6816d0312103c0ee840c881f385422d8e1083bb1b4436786d306721b745dc4189829a391422d8e3282db381422d8e00829b117c2348e2a80ff003c00382a51b46020403686d10d9e1b4c1da807f069e0ddc1828311029a061480481dd01ba05b40c48599172e132414d90bc830b1b4c37f414d80fe001c36782a50da60ddc18883052042003c6d1808100da01340a6900903ba05b40c4845d08c6381471a829b030905b61da868f0d321594279816c83bb01fc00386cf054a1b4c1bb8311001e368c040806d009a36846cc90570536367c0c2c0a50e1e359c38f416d80da1b4436780dd09a232ac6578649217905361da806d0daa1b44347869908d6117c0a885c309e638146d0842701ba1344655826b217901fe0078007054a368c040806d009a1b44367807f030a4574052871f0e42203c3ff87a10f2605b40a6872d0e4e165471081dd23520e243879162829b01b402680071b460a94007807f030a4574052805901021b4436786d3029a0ce45dc86dd056702cc06a8e44830b013436786650cd2065c339917d0bb238544ee8e4305320f84845407f801e001c6d1806d009a01fc0a8915d014a061470a845d1c31061638f880f0f42003c0a880071b460204036840f0e4e1174231908d0e1e38d20a8c46b08be390203fc00f000e0a946d1808100da013403f915d014a1c7c40787a102a205b66fe8e151c3a415c3878e1282a301b402680a50e3e203c3af873901021b44369814d06722ecc0cc800b1c4505360078007054a368c04086d10d9e42a470286dd20ae337c30d8e0280ff1b44369846508be38d470a8de91c09003e00382a500b2003c03f81db0ec2306a03fc00f08de001c1528da300da1b5436886cf0da605441a7902106ee0c14188816d00fe0acc804814d0b3216542649098829b01b40268e09029a0a6c838416d82a2001c367800f010201b402686d107b6132c03f816d2012389414d8595014a166c38e880d188a4384624416d8da60a9437f407f82a2001c36782a50da60ddc188830506e60de4810834f001e368c03f8e1d02bf3e1c3324151801e001c152805900da01340af9167014a1c74390880d0ffe1e94398816d030a04a470c91571c2104a61528da300b2020436886cf0da610342cc8595238238840948339176618848ab8e28825313240268e0109ca136c6cc8e0701ba0544094440d8da21b4c7178e091c9e3eec19c91291c7106162f891cd1c5d05b6036804d001e001c152815f22ce029438f880f0f421c7440687a51b460204368818502da10320c2c00f000e0a9402c85f11c62167c3b08dca82bf003c0038da3010201b402686d10d9e0f6c0af818522ba029438f880f0f421cb46fe8e1d1c321c3c2ca8e211c251cb639087ff0f261c7c40787a10e72001c6d1808100da013436886cf0e4e16642ca84c91c420eec0ee800d22ed1c9e040806d1c9e3824457870f1c7106161ed80071b46105c0c28e18882f0f6c02686d10d9e16642ca84c90b36105a0c2c0810da21b4c8688e0882bf003c0038da3010201b402686d102be4574052871f101e1e840b68dfd1c3a1c3c8a68e1282db003c00382a500b21d8439187ef0fa615940038da301021b4436786d3219a1b745dc85770672167c6e3415f87b6003c00382a51b460164040806d009a1b3c332866b02da057c3b08dc882bf15940af8f8e82db001c152800f0d9e19a42ec86650cd6368c02c876107b60204036804d0da21b4c0b690d11b8d05b63939010801f001c1528da300da013436786d3001e0d3c810837306ee306c1bc8305062205b40c2900900fe10cc14d80a50e421ffc398814d08ce1c0e6ce91411b950536026904280ff01b4026814d0536029438e8721101a1ffc3a58731224a01fa0a6c04d029a371c6cc90770e990616026846b08d238bc6ce8dcb029e167c8748c2503f105b600780070d9e0a94369837706220c141b98379069e408460d8da3010201b402686d107b60614804816d0312118c265829b014a1c7438f8721101a203c3ff874b0f421e4c39887030992164c2cd870f1b9a367c0a481f88e1f0e248a74703877600341c4812f1b3d132e00386cf054a1b4c1bb8311060a0d3c8108c1b1b4601346e384cb1b3106267128e0882db0f6c1da808100da013434786990aca05b4279829b014a1c74390880d0ffe1d2c3c9818909a201fe03f8d9283131b443678188830b0f6c00780070d9e0a94369837706220c141a790211836013423581851ba63694265c14921d21cb4406870b00c9061634c800f000e1b3c15286d306ee0c4434783b508d613cc23790210daa170c1a78c1b1b460204036804d0da205b40c280a5084e09ac66f8cc50ada32aa213c6d10d9e1b4c5dc8bad0ada2e8a0c2c465001e001c36782a50da60ddc188834f2042306c02687210ffe1cc40c28dcd1b3e052406e84d10251061639087ff0f261c7c40787a10e3a203438583db001e001c36782a50da60ddc18883730156))) (q (q (ReplayFast.packedGroup 6 0x35c2688caf17460d64383474d800e11ac05a84690886452c3d582a9009a1c0c0378299014a1c74406870b0f510276003846b016a11a4232844300fe452c3d582a90da21a3c36786d30d32027426d8db91c7201bc14c90290352367c27980d709a232bc5d1870786ae42f204ec7071b46001c23580b5088602bc8a587ab0552013436886d3013a40a40d4802101ae038c39f85d9235602043ca82990fde38246cc8d770e66134488e473f8d361a3c18b824a813b1c1c6d1800708d602d422180ab22961eac15486cf1b620a6404e80810846109421485d91b6a353c33080430e9d1c1e003846b016a1194221914b0f560aa436886d30e7e37c426d8db91c720a7403787068e7f001c23580b508860aa436886d30e7e40a40d4802105061d3414c879f853a37aa3a6c38900e20f6c8a587ab055201343678081014a176439086610ffe19cc3c98da707751cfe003846b016a110c8a587ab05521b3c6d7829d010217642f086610ce636fa03fd14b0f560aa400386d50da21b4c03f8db31c2a41140d4801b01c604a400387571b661b4436981a901c635ec0a290f3006e0134221846508d611a47098e190e7e384203fd14b0f560aa400386d50da21b4c3a6807f08ff36ec20bd0450352006c07181298f3e02ca03fd14b0f561d3400386d50da21b4c094807f0be236dc82281a92272038c3cf407f8da2452c3d5874d13be3eec02d81290d9e0aa433286730cd2176403f829900de001c02691a1016602d422480d1014a1c7440687a5082e37c471d83f322fd105e339866b22961eac31d8007006e100c23f847d07e639342cf910c82531b3c154914b0f561d34332866b0cd2176403f829900de001c02686d1076a111c1ed89df082e02d405281290e3a1c8440687ff0f4a1e4c8db847d1c72108c20e47ab800e02f405b80bf1b9e358c8298dba8e9b001c23580b508d21194221807f053201bc8a582a9009a1b4436980a50e3a1c8440687ff0e161cc43d4874d1b76054481481a91b42035c07184d1223a361a3d4c007009a1b443698db7205206a46ce80e31b0200b40a2805e8e9b001c02686d10da604a46dc8e39205206a46cf80d701c6134488e8d828e0f40a40d48d9f01ae0636187914280ff452c15480070daa1b443698707031a368c7028db100fe41140d480e30e9a44e43cfc0c701a2073a3a6c0071b6240a46cc86d10da606a40718d77028a00b401b804d08ca11ac23484db1c121c0c39fc4070e1f0f6c268806107761b2e823870a8bd7001c36886d31b66132c6fe418d8e0e0aa400386cf031a277c334866500b60ed42ec85eb2326434c7028deb1c1601c4222829d07e6455c05a917e831b1c1c154800708ca11ac23486cb0e06136c05a829d03191c1e05b80bf17a9063603884430552001c02680a50e421ffc3c981291b7605440c6902920fe3682381c0070da21b4c6db84cb1c011b2e00386d10da636bc2658dea89b7001c36886d31b72380c265d07d035104a600380370806027205ac1df03c636948148dbc813b01c41ed804d0d9e020405285d90e3a1984406866b2339020602680710e0e46aa003c129000e02fc05b80bd013a026404d80b5010201b402686cf0da60a9c810822f06ee373c6e68d51060a1e0480680b31b8e116c22f8dcb20121c3c3d187ff0e621d6445a8dc5062244946c941298996020400380b7017e1b2c09486d10d2e1a3c3818059054a415c39f8e1d09b6384c22d840f0c42095470d85f30bba335239fc081000e02dc05f86cb02521c0c1529057099602d436886d306722ecc89c845d0e7e077488a473f8102001c05b80bf0d9604a405a87030da61b4489c845b0d2e1a3c12a8e510be62ebc5d88603176d1c0e2658081000e02dc05f86cb025202d436887031aba387481b8e130c42240c39b845b01660adc15e8a790c66336a39bcded1c3a1b4434b868f0bfa38442f28cd48e071b4400380b50da602042658339115a02fc36580b702521c0c393c0b30d361a3c39b47038d9e1b4c3688bb917661a6c34b868f08b617f45d886430e0637ea265c081000e02dc05f86cb025202f434b868f175238dc37e872700b2368c1528e0920ae132c22d814d04aa382c2f985dd22591c9e00380b721c602f405f8e370d962ea404080b50d361a3c393872d231e016c059873785760c5437f472d8da21a5c34786cf076a17942fe890119b21b7484347278102001c05b80bf0d9604a436886970d1e1b3c22d85fd151e179466a8cd90e4e18fc36e83e11c1e003a393c6d1188504a636886970d1e1b3c3698e151c8a2f5419c81dd17662ee472086210c8638d45d88fbb08c604a42fe46cba296001c05f80b7017a020434386d10d361b4c70a8dcf17aa0ce4393824d04aa378c17e8e43154e2edc17b832f0d96361c4b281711c7d1c9e70a86d10d361a3c3698df30e070c541838b088dff442c89046498da241e220cc0d3016510368608dfa85670ce41878b08832f1b742f28cd8801f1b443678ce319b6190c66b4007800e01646d182a5001e110c03f81872312115c0cb8e1d08a2470c094419788ae020420691570831061e03f8443054a0ed422684530252415c0cb908282531b443678e411c6a38842ca407f88861b44367844708961114224900f0b2a17c47108e28801f001c152800f00fe076c60d9021030e018a03fc00f000e) (ReplayFast.packedGroup 6 0x115c39987ef0e46105c0524081800e1b4c6db809d00b60a8c13f82c3016500c603f8085000e013436886cf01021664264823d07fa1074210842300460e0c1c690071b6a3704853803107aa11541e0878f101a1e2c1d280070c5200da11ec0850da21b3c0408599099216541da807f2266001c01b869b0d1e1a640c8902903120c7427782a30b62148c2d987ab02aa08f41af83db23521884702435f8d9e1b4c4a9898506ae258211ec1552052001c01b804d1b5238346fd8dd7061e19120c8c3b52106001c0268dc11b5e36e404e85e507120a041e08dad0f2e08643ea875d04790206347807f0d2e0ed42fe9133010a001c02686d10d9e02d404083fd0842008c1c1838d200e36d46e08dbd214e0f5422a86dd077a247c3c987ff0e42029405b87ab206e353a040c68f00fe1a5c1da85fd2266021400380370d361b3c34c9083010206448148189063a13cc15181f700de11fc31090ab1c72367c36e835e88ff1b4436981a901ae40a400380b51b52461c6fd830f217a105e05e80b70ca106463478697076a17f400386cf1b7637046d78dbd013a035436e85e505462474059408180fe0ed48418007016a44cc0428037009a1b4434d868f0da602fc04090290352062418e80d701c60a8c0fb847f00de029439087ff0f261cc40c8847b09a2418a040c0bf076a420c0038dc11b5e36e42f2808083131b5436886d3082d02760039150810b001c01b86d10162021404e8da30c9e06240b686210bde38a422d8e348c9f02c4057807f1b4604a481486d10da606a4010873f0d2e1a3c1da91d28c9736646a48dc68253001c01b8dbb1b82415c53e409d800e021423e80b5016201fc01b86d10da644cc04e818909b640a40d4802101ae038c141816d0c4204a42f7cfbb20ae38aa094c1290f56116c71444db9b76116c6db447d8162001c01b86d10da6117484684631b7638d40d4862100420a0c702409d8d1e01fc34b83b50bfa021405880070d9e1a6404e90571c8a36ec6f98e410bca40a436e8da109e60d7e2688cba813b001c05a807f226602c401b86d10d361a3c369809d205206a418e802101ae038c1418129017a02dc0fb86510c4237348298d6083ef1a3c34b83b50bfa3824224835e813b110c0588007006e1b4c6e08daf1b7229f403887810506353c10b80b722b5021605880af00fe001c36886970d1e1b4c042847d016a07dc6d19113013a40a40d4802101c61cfc26d8fbb23a5136e2ec8da32226001c05a80bf08de110c01b804d08da17bc26d806f014a1c74392880d0faa1c2c3f8864b0c42192471d86dd0cde193a325c0bf009a36a46c78e51005a05141f9806089b711bc33c86cf1c1a382470586dd0cde0fcc63341f7800e021423e80b500fe44cc0fb447d816202bc00380372276455c23187030c4238a20fbc0bf088602c402686d10da6027481481a90042035c071828302520ff47dd90d31bde36746c0806f061e051483541298886001c01b804d025201bc05287210ffe1cc423d86211be2367c0fb8d8288f701346d48d8f03ee37ea094c4430162013402e84db1bd63664038830f014a41bc864409d817e110c0588007006e013436886d31b6e37047dd8a7d1b720a043c0827f00e236b46a78285014a00bc214909701050216347807f025240a404280af0da21b4c0d480210d2e0ed405891d30e7d021636980b10da206a4010828301c6035c8148007006e1a6c347831d010a118c04e81df1b52367c206c6211b31027688980bf0886001c01b804d013a112403780a50e421ffc398840d009a17946d48d8f03ef0c3c863409d876a1a3c34b85fd017e110c058804d0d9e020471e8df109b6367c6c1821d00de07da042d0290d361a3c18e83b50d2e17f436980b10da206a401082832226038c06b8023208a06ac1ed80bf08de110c0038037009a1a6405a846d09e6107c211847f013a461403780a50e3a203438a87a508fa11ec2cd859f084e099c042864b0c7a19466eb90531ad1192e36886cf19b215b4654447f800e02d41da868f0d2e17f4889804d0d9e393c7048df71b4a363403785e5043a07de18781450c962dba04ed11307b602fc0038037009a0274224806f014a1c74390880d0ffe1e943c9847b0ca2159c6d481f71bf5112670685e51bd502761da868f0d2e17f488980bf009a0d7c037809c86bf1b3c7068deb1b320a8636e830f16dd04a600380371b8204a46d1861d1b6104a60038dc105420f6c1da80bf088600dc36886970d1e1b3c2fe8daf0bca0d6453e84631b7a04a48504359800e01343c086f91a9d04a60038dc11b5e17941da868f0d2e17f415080bf08de110c02686cf016a11b46de86dd123e0276052871d0e4220343ff87a50f260d7a03fc0070daa1b4436982a922961eac03f8db31c2a41140d4801b01c604a400387571b661b4436981a901c635ec0a290f3009a110c232846b08d2384c70c8e1107121c3a03fd14b0552001c36a86d10da6027423f809d05521c1c1ac89df00fe016c8ab844886b31b3c15483590cc901fe36782a9013a199433485d900fe452c3d58007009a1a6c34789df00b6455c8c98fcf016a1bfc18e90291b5e0a7489e47078d9e0aa433283b513be0d661689138813b01fc8a587ab000e1b4434786cf0da61a64221846508d611a405a874d013a36ec0a88e35205206a40388da109e6)) (q (ReplayFast.packedGroup 6 0x382c183866f16d901a60038d3302d6033470180571c1214cc03483b5029a02ec84e8d5880d3383434b868f1c0217f4224912c8063001c699816b1c1a11446f58051019a37f402b87210e461ffc3f787930fa600c4219838908920f042648069002a04e2018c4510dba14cc2bd84c920cd003670181291c1a11446f58051000e34cc0668db100ae027c8308dc70062003405280b91ab202cc095c0cd211e0adc849400d9c1a11446f580510da21b3c39087ff0f26003483d85991c0213241c484490781003639187ef0fa61c7c40787391b8e383422880071a6603346f58dfd1c121b742998577100a167c0ca872d001a124a018cdc71c0638342288deb00a2027c34b868f006202940608e0502da117422d84491c1217f489640319c1a11446f58051000e34cc39087ff0f2600c4704843308ba0e242248e05077a0f6412e8e0a80631c8c3f787d30e3e203c39c84511bfa1b7429980310af504a60038d33019a015c15480b31c060aa46d88dfd000e34cc34d86970d1e1b3c23584691c1214cc12e83150bf2425437f40fd81820194059409f813e0a6414b8dec813f1e7c6fe406588d2422423584432296418405280650702027c07e90ed1b6503f622184692112029439087ff0eb211ac00380a31a6a37b4708825d210a178470d40a3860a1bfc5d28533060e37da04fc44308d2422405287210ffe1d64154809f01fa36ba04fc44308d2422405287210ffe1d64235869b0d1e0c5480e8ded1be237dc29986fe813b09b4005c00b043a06646f885331bed0206127866080cb1c8c3f787d30e3e203c39c84431bfa380c6d88e051c12371c299859f0aea00c62648716800f1b3c369803101020194158837306ee0de41828311000e4084859809d08c60622003c09f0062019436786d305620ddc188830506e60de46d190210312001c04e846b2011027e01880650d9e1b4c15883770622020481090b2800f0204003803720d2188486a409d8da21b4c0d480d7208a06ac8148081013a35240f08dd2813b364c0eb8da480cb02040518099014200c400386d10d361a3c36786d3054e40840328377063240a46d78dab03ae36f483d8db7010a402404e81910bca0d6426483db08fa1662042c46b13bd020601880850252027c36786d305620ddc188830506e60de46d186d1204204ac82281a9010206240d580d708ca192c14d9008825702140188129013e0ac482b90210d9e1b4c1bb8311060a0dcc6d180590da23eec0038037009a36dc8308db11b2236ec0c3814f07b60554052829b04d6370409582d282ab013438e8721101a1ffc385873120e60182094c031017a02fc117409f810a01963688fbb0062001c026869b0d1e1b3c36982a720420ddc82b8305063240a46d78db71b5636ec1ed815d00ca1c2c406875501fa0a5c14f8db1233e3702042c031000e00dc36886cf0da602146d182b106e60ddc1bc8305062204a43d59191013e41140d481ab01ae40848a5864b0c424022094c031010a1b3c36982b106ee0c446d181290da21b4c0af81a901ae41140d5803121b21b3c1bb830506e60de4003803700ba1b54810818902aa35b432581cf053609ac132900912ca24ec8a5846b011a0b242e1896312d611d44b3415f8da600c43678373000e00dc04e8db104d640848a5815f025736ec6d58d910daa1a3c369869908d611a46de84f30b86445c6db4129810a04a4040c6d10da606a406b9045035600c486c86cf05620ddc188830506e60de46d18059009a40840c481550c9602ac221806f209a02946b8802d010104a601880850d9e1b4c15883770622368c0038db9013a41846c8814f0d9e00c43698377060a0dcc1bc8007009a1b44810914b1b5636ec22280a50e3a1c8440687ff0e961cc40fc812d0b36167c6ca408580621a6c3478085013e40a418c9002813f02f40188007204236aa042c0310d361a3c36786d3010a0a541bb809f20520c6204fc031013e001c6dc8daf052e0a7c6d88dc120420a043c09027229636ac6d68d4f050a36ec0ae802f223e10a487540858062001c026869b0d1e1b3c36982a720420ddc1828319205236e46d78dab00e20214052844303a2061422740858e3a1c8440687ff0e161d643cc4081809a1c74406870b00bd01fe2068da88063001c01b804d0da21b4c03f80311b661d5c70e81a921e6008c0718d7b028a0204037829b0c42384c7dd84211c22110c22c84630f56385470c83db03c228e2040c0310bd60a8c6fe403180fe1b5436880850062368c152818902520274237841d084246e489c4031810a001c36886d3006202047dd84211b6e008c0d44081806201fc8998085000e00dc02686d10d361a3c36786d3010240a40d48189063a006c01180d701c60a8c11e85990992105c1af86211be238a46cf8d83043a0c3c0a2838302550d7e8148e031b32077c1af4417809a36a47068dfb1c66077c187821d08f60e0e39987ef0eb6090c2ec83c8847b0a8c36886d30352038c06b9029000e00dc02686cf016a08f41af90d30c9237c46cf8d83043a1b741878145162e049c133873314761fbc15c875b16f218f4121435f8da21b4c0d480e301ae40a40038037009a01c422886211bd635dc6cc8145061e049c39987ef0e46029405e80b71b8e414c6ac423d800e02d436886d30352038c06b9029009a3834727847b00de) (q (ReplayFast.packedGroup 6 0x1ccc3f7875b04ae03f66ed8219047503ce12e85f481971b443678e0922be1b745ac409d9c1a1a5c3478e010bfa1124034c61b16d5003600680659b7236c430f8036801b0aa4005800d00d2016c2349157055205b403240698d361a3c18e809f20c21b4434c808509e601940348e131bda384470c8d9b09a214cc1858b4a80d31a64347808509e6277c8a586d3067201a404e916d019637c47148e39061e1344583409d8da21b4c37f8b09174602741048965024a0c1c6cb40cb8d321a3c27986d50da645b42998df71c5e0c3c5888b07080613345818e47087a00e47d040698d321a3c279844321121b542e1809d22da01a406e8df11c5238e40af818c813b1b443698b09084e37dc1878da480d3110c369853322da37dc6e9815101ba0c3c0608b0b014a1c7c390880f0ffe1ce4398819303d6049a032c69b0d1e0c7400386d10da634c46948d3514e20aca006c2a90d361a3c18e80071a6637f47018deb1b320154066830f001a11a4059400d9b321b443478699010a38042798e0909a214cc5a5400b801a002c8a880650196033404e800d00164544065806920f60ed403280cd00ae027c36880f31c2637248b08e1d0c4202cc847812b13fe06bc6ae40f3a0f60ed48a8906101e603f4895864881fb0ce483d80cd00ae1b4436984510c4222c45d9853304e202cc6e9880f0e3e029405c812b1ac903ce19c907b076a033402b86d10da6375c8b580b3211e04ac4ec81af1ad1027604e80cd00ae0aec05940698d1e1a5c2fe8065019a1b4c0348e131bda384470e835d0bca18840a640698d1e1a5c2fe80cd00ae0ce40348df11c5238f42f287a701b70af4059406986721a3c34b85fd0da21b3c36980690b32137c12e80db0c422f1c85c8def0bba37e206dc68f0d2e17f43698dfb1c66392c72883dd0bc22e2a034c3390d9e1b4c034862117a21b7463140698d1e1a5c2fe8e331c9e14cc12e8068819702ac005800d0daa019406d80fd0196119c22d84e10b7e4292065c06501fa05ac0558057013e1b4434d86970d1e1b3c36985fd01963e142c18fa3042a06ac1bc831504ba0b3c09b80d701e6384c6f88e3d174a0ce485c8b0e81e71a3c34b85fd01e637b470a8e1d1c3642e4310866f1a1d03ce36983390e7a03cc310815584462f32079c3071bf5036e006800b00ca110c04f906101e641ec22e908901b6384c6f88e2902be38f405287210ffe1d645d290ce81b71a3c005869720c2003403280f320f617f422e85650156027c36980db1bda384470e85e50c421cdc0a6cbc70316423c50640db82460ce406d8f932379036e19c868f0d2e17f484484430da6036c3108271178e203c38f80a5018237142f28dca81b7110c05580570d361a3c6fd8dd7043a0304052871f101e1ce43af826d050a40540c980d701b6363c0b38315026d03ce06583b508b603cc7098e391c7a0ce436e91c681e71b542e18443013e03cc70c8df71c9e374c72080510182440413840f38da214cc0a680f31b9238742cf8621198903ce36886d3067207745d6859f1bad032e236846f04ba032c7098e391c7a0ce436e91be8197032c70c8e4f0672188463140cb8d1e1a5c2fe8533029a01a439b86211c3901a636886d3067207745d88dfb0bc23942032c0070da21a5c34786d31a6234d469d8d45067218845d98a7120f617f45e58d388017015c154800b01a202cc00580d10552001c34b868f0d9e11a40328d2b013a09740aa406588d211ac00580d1001a015c04f80070d0e1a6c34786d300d2019470c8df71a820ce40b5809d06f20c5409b830701ae03844a7873d1b1a0bfc0798a9880d3422406880071a76384c6f8809d00d22e94131877c813b423c065406986f22e941ad406588d24224221800b01a2003404f90610a660194407871f0f221f44052809d01fa1324034857482ab0b3c2fc866081fb05ac02b8dd4813b14cc234908908d6110c8a58057000e1b54368869b0d1e1b3c3698d351a7a34e419c8389177202745d685750b7e13241dc409d8ada0552032c53308d211ac22180d122961b543d0806502d6027470a8e110712102421184291aba00e40498fa1058216fc10a409d88d61d7c39c85330da21b4c19c809d0c5a2eca032c75f000e34c469a821d0672187c139400ba2960aa402b809f000e002c6958dbb1b56033407e400ba2960aa4006809f20c21b3c00589df0cd241ec2ec80651bee38e46e98e4100a2087422280c12059019683d82a900ae001c032816d14e101968a586d520f6170c1548057000e019419c8d3502db03340594065a2960aa402b80070da21b4c5d68427016613840668d3f0b3a34f2005d14b001a027c830844308d611a4032812902be002c6e980c102a1057e71a80c11b99002e19c803121121b542e186d10d1e1b3c36986990a66002c5dc8bad084e203c2b684e90f2205bc4b281ef1b96373c1c4815588f20eea094ce1501823722005c75f0e720ce4005918c8063001c69680c11a79003604f9061000e1b443678d331c0636c46f5805102523834228800d0062055483d85991c0213241c4844907821e5c3ea82570eba42d46ed4155800e34cc0668db11c0637f402b8e090a661c9a034c59b214900c60038d331c0638342288deb00a237f404f86d10d361a5c34786cf00620294034856520f63e1421985fd1c0a112412e83150cf2) (ReplayFast.packedGroup 6 0x1b4c5bf8b830a661884727400f8daa170c00386d10da629c46a08d3d1a5a167c5d6400d8da21b4c5888b0908062c0a005c0070daa1b3c369800b0f020a8c141801d001a003c6d98db91a5636bc6e08d4f019a02cc03483b522ae028c12e80f309b636f421e8dbf08521b742ef8c7a80d3002c36982a305060074003800f1a560334059800d1b8236bc6dc8db30f021b5434d86970d1e1b3c2fe8db70bca01a418e8d91061e02145b7843d0dba11746de40698d1e003434b85fd001e37046d78db91b661b4c00582a3050600743c086d50d3604bc0c68315087a0c1c0b7400f801a1b4c00582a30506007400380691a6a387406680b300ea0ed48ab80a304ba03cc8b0840f0cf2386c337800e80eb002c13080690dfa0a046ee80331bda014400690f51c3a384c03691330da60a8c14182171c220e242f280751b3603740ec80110df6203c38f8791014a41fc05d80b90efe386203acded001a387470885e50d1e1a5c2fe80071a6a002c13086fd1c261b4c1518283004200743c086d50d36027418a818d026e10f470a816702d610a40e690d713ed01a6036800d0da6002c1518283003a09fc14287810502098434d868f0d9e076c03483b522ae028c03a8083063a03cc12e8679019638ec6f88e3d1c6a192433785df0dba345a065c6790daa10f409580cb02a205b4187800f1be619bc6fc41518d9e021485786430c7a2de2065cdfb061e032a079c6970d1e03ca065c6d11c8a2ea48b58429166501d600380751a75028e06a845b0165020e00586d305460a0c00e806922ae00843c086d50d361a3c18a813702ce05ac0e6838121ae028c0c74075800e35142288d3100a201d2034c1db00da0034369800b05460a0c00e87810daa1a6c34b868f0bfa032c18e8069031a10f40418df11b3e38f4855830f16d618ac59b40838daa1e0421e82a30da609fc14282830d1e1a5c2fe9089042e0984041816f02a21b5421e86cf061e36846a68d9d08522e542f2835718f505be3c082610d9e02140c390e302de37ca042c6d1010a2d520c3c6cf0bca38ac6af816f88522ce43218b3e810b2dac2018b36810701b46d48e451752446471980dd010501a634d868f00da076c065831d001a1a5c2fe86cf00d237c46cf8e3d21560a8471c40698da6002c1518283003a0a043c0827f050a003403681db010a1a3c12e80cb0d360c74034816d030d01a634786970bfa1b440348dfb1bde37dc6fc85330bba2d52034c6990d1e13cc368806916aa2d2c85c91871c6501a62998e4f217201a2042d0832112001c69d8075031a0212065c68f001a420c84486d300160a8c1418021003a09fc14287810502098436a869b025e063421e80cb019a02cc18a8137027e059c0b7816b0b0607341c090d7031e0c1c8718df51be637142d089f508522e920c7c6cf0da6274c4e483531395063606a845d016504be00686d300160a8c141809d010b1a3c34b85fd000e1b443678d311a8a34e453881971a810036369800b05460a0c3c080070daa1a6c3478699229610f4042846b08d200346de8db71b6636e46958daf1b76353c04e8429063a3644279830f09a22cc2006c00b010a11a423586d50f02452c21e86d305460a0c13080070da21a3c34c800d1a6a384c70a86fd1c32384404e84290a66366c27984d118d5021636982a30506007436791930cc90036036800d2296002c15186d304fe0a1414187810502098484480852196032c04e812f1be2367c7148e351ac238e414e830f01ba062626880bb217904be042868f0d360c74844806d0f02452c36982a30506085c13f8285050204ac06e812f0a66061e16086fe825f39047178de51aca020e1c48033085202ec041801122ca1c62095c6d5087a1b4436786d322da36846a68429172631bc1ab8b328197001c03a8d3a813b008400e869b0d1e1a6418a8137027e05bc2744075800e34c469e8d2f1a460a7401984290176018e881808280171a5c34786d3001600348a881db03b2018c7098ded1bfa38746cd907b0c4217f470887370bca063c5e3400d80ea36cc0ef80b5001a364203ac1db03b2018c6cd800da0f60212005c09f20c21a6c347800b063a00348a8809d025601d47098ded1c3a366c310830b01ba01441da86d10d9e2d5c8b084670b321324819812e80eb1a6c347831d013e1b4436786d3067201d46f88d9f1c7a014410e80dd061e2c5c58886dd0c8638e412184670b321d7426487d50e6a04ba03ac69b0d1e0c7404f83b50672032c0668075030b0c1c0a8416d8a6645b41878df680eb0ce436886cf0da6221c5848b11080a14cc03f8621080e03746fd8e4f227608742cc84c90dee04bc39987310fde1ffc38087630e7600441368193005201d414281ab011e35a2095c09d001a1a6c347800b063a1a5c2fe812b1c2637b47088e1d1b36179431090b682571a3c00686970bfa02748a8869b00160c743698339025637c46cf8e3d21560c3c587412b813a00348a8869b0d1e002c18e812a829b27241aa89d482570ce4065812b0d1e1a5c2fe814d02a30c246cb414d8da60c3c6ce8da900fe2f2a095c68f0d2e17f43698b11161e18846fd8e330bc2097472840cb800e1b4c6988d292302351204ec00d22a21a6c347800b063a027c00386d10d9e34cc6fe8e031bd63664706805101ba0c3c04e83b50196119c2cc84c9025e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28e0038d3c813f001c69c4085800e34da041c0071a5902060038d2280ff001c695406f800e34d2034c0071a85019687b805e806f015c0b29040806316f424b400d8b66083a005c00b2052060c00386d10d361a3c369800d1b4600dc1268253062e34d469d8d291a6634bc03281df05321884184905301a2351482281a9006206f406b837920be349a032c00d1b46002c0038d3b1a6601943108d4480cb001c69681d500e20a946d1805920521b4436980852296057c05185d90e7e003e01081a8801b002c8148183000e1a1c368869b0d1e1b4c18e800f20a641140d481bd004201a404f800d0eae34d46f68d5d1af637f412b90ef05fe377480b830b00dd003636886d30352008403480d70046005482281bd01a2414c0c1803720521b5434386970d1e1b3c34c800d030a095c12e901700fe00c42fa80651f0a05d47c184ed09860554040843f025638f46cf8d611bc238e414386dd14c902060118015076101960c286d5087a01940958d9f028e360a03fd029030600dc82986d10da606a40108069208a06f400680150036034480c406f85ee285a034c6d31ba1019603286d5087a04ac7018e3d1b3e38d46b0806f03be049c22580bb20e100c636886d30352035c00d8183006e40a436a82a9229602cc21e844308d611a405a80311c06367c71a8d611c7238a40378188806301a437f400d800e1b543688d311a7634a46938d33001a0c3c31081fd028e35144ab914b080610f44aa400d8dfe001c36a8d311a7634a4699830f080618840068d45229610f2007c00b205201940c18037000e003c3ab8d351c2637b46e481d300e2095c12e8ddd1c360c2c10c803104c242c415186fd058a02e404091331c3a43d42ef902c806301c46f6809f1bfa4074310875d1c3a1f548a587251c2a04a4893400f80161b4c0188687001640a434d868f063a003c12e869702a217d412b82fd070244cc06680a501064364065814102f601fc6f88dcd1c7a37846c18e3b06f60bdc2ef8aba80ff40a40328183006e1b54343869900fe04ac0ef830902d6122482281cf086e131c29384c9025a1ccc3f7875b203a03f2041c6970d1e003c12e85f50d361a1c12b82fd019a060c01b90290d9e4364065814102f603cc6f88e3d1bc2360c71d808305ee177c57b40f3819a43648148065030600dc36a86d10da601fc09581df061205ac82281cf011a0b5405881a9092e008c06b85b11f06049c8198154819705b482840a5870244cc005818320521a6c347831d006e04bc14990f1014a43546e68de11b3e2e946c1837b01b2417a052c07100fe032c05280f30c42052c6eb416d80761b5436886d312d105560fb8e00810718fc041412b8dfe01fc201815500190296032807100fe032c0ef816d0c42363c09580d9014905b60ef8deb1b8e38347028e0b061e03042ef8646814b0194038807f0196029439087ff0e62049c0aac30f1bd618846fd41518016003c06682a92296095c12e8081058a42c4097c3810016060c814869b0d1e0c7401b86d3013e05446e68e03174a0dec09741518dfe01548148065030600dc36a8071080a100c079815103be0c24006843d21e200e40b5901d0eba1f54840815482d70c240ef8dc51aea376487d837b20bd05563928735014a049c06c8d710182361a0a8c6d31b2e364c1bd8307025f2c041338a2c81031b3c04040f380ca37ac6e390691b3238146ed8e0b061e03041bd8219205a2c9c3018b2280d3100c006c00d1635019602780511b2d003e0c180372052001c3698d311a7634b4694829d03aa0c3c0078d450c4234cc018c2a321fe0a0a007c07100a2001c36982a9229634f40188445014a1c843ff8759001e090c10b821d050634ca007c2a9000e1b3c2ec86610cd219cc2348d430bc234e2005c00b1b460194005800f00d102765108a7b00eb0cb45204069800e0272007c00b001e01a4079825306720a946d18059000e1b4434b868f0d9e1b4c69d8d4500ea18847c2915704aa19e42f9815480d3002c00380690016003c07982530672034400386870d36054412682fd02d604bc36886d316fe2edc1968aa682d71a6c343824d05fa001c69780d10da21b4c1609139202611ac6938a7105ee2a9a0afc2a50d9e17b48844151800e452c69e80d10daa1b443698d23087a10a45c9812f94e211ac89c40f38016368c00382531a65032e22284511c89003e0058007013a002c00380690196003c0058da320c2094c079412ba072375a079c1db1b4645741528059000e1b4c6a28d3308a2188419c88b104e2203c38f80a5031a00c2065c00b000e027400582a50d9e003c23586690bb21994339866b010a452c6d190610da2076c0658e031c6a057c7148e3b0532014c22383d9014a1c74390880d0ffe1e943c9848122360efa065c1db00160a94367800f08d619a42ec86650ce602148a58da320c2094c051c0071a6600c469e8d391a860a64222805307120f64845400f8016001c007809d84a634d2007c00b001e001c034c2531a75003e0058da3001e0e0404e8dd31c120ce41bd8068813b14cc04e833903ba01a41bd8dd6813b1b443678e0d1b8e1b741bd8c06801f002c6d1914b04a6003a042c4690be1003e0038d330672003a006c6cf001a0d4c59f40838da6020c1ab8b910f4d020e5b68643215d01d60038d3314e207746a040698da2) (ReplayFast.packedGroup 6 0x7940bb47498c5e24223a3c55307711d0e02d874307b60f9c765474380b6015472c83cf1cad1c8e02b80550e451cfe23b88a08e7b007c00983b08e77016c02a873b1eca0fcc74b473b87b60f64752473980b6015c02a8e97029e3bfa39bc17f02fa041c7cc47338e661cdc47a851911a11cde281850711a51cce41a882d09fe20c2398c05b00ae128c277472d80b6015c02a8ea11cd6133474b472782a6397a391c71f0e46055c392c14b1ca51c8e02b871f00aa1c8672f81471ca91c7e0ae8159029e3aea38ec4bd0db11c6602d805900ae3bfc1858f2c85371b8c14d881c8e2f016c02c86530bf51c5602c805706d60bac18e470f8aa21b62385c839105a0edc418470780b2015c17183188e0b223444783a3112d1c0e02b80550e06399c0a58e748e0705740a78ed88e0320ec31788368dff236437ec62f11a91bee02c805706ca01aa37cc78d0f451bde360818e86730ce404741bf818a06fc0474399895a0e643514241852e090237ac20b0916170a379c62b0c5231da378c1cb21f20efa163c2c701651bbe24582030d1d06de29b87c3036d1bb636986d88dbb194c365c6bd030d1a6635686cc8d2f1b1c351439382661b1c1c9468f8ab6170a343c6c106ca06121c9c4ab02be0e4c27946838d561b3229ac56b0a6919d610483808ce73bd41838ee683af1af40eb466f9de20c2c793466b9da2057472e440388063dba328c56108790bde17b81908c9f155c28f847c8c97127427e84b8836700ac02641b18aca06120d6c1b3035a3b140d88eac836706cc78446498b0a1702323c56b0a6d19167858f13035e3ac2310c1fd0701187e38484b883673b0c0d98eaa835b06b40d78ea68c371a8c114834c8be33dbc28085670ece1f6c2d245ef821604a22f6c469017517ae308860d18b5177e303860b0c06315a2eec8131001116e02b85dc848712ac22d406180c2090a2eec05b09e116ce15680b28093012401345a18b9e1b14351446181d204fa1c9c461072516761b082eb01e516662b0808d039d15ee24e84f70971151e24e85468aef127427b856d1fca12e22bac4f70a9b15b4389854b8b4a1526127881c8a8f13dc38984b90a8b1ec440c453d820e04aa29dc10d025514e62ab86d88a67155c0974121895605ba08dc121002a046a275c26b0fb50ece156837487270e4c0aa43af808e0eba1d5c3ab00320eca270c0c90125137e2a884a502e9136e2b7853c898f129409644c586a60cfa261c6d10db113061728198888f0234223449385ca04aa240c1330d8e13ca23cc2e308f111fe3d884ba88fb128c0ba447b85c6066223cc6c7062f04cc18b44758aaa116a236c7db0b45116e0ce816e88af15ac29c4451893e113e7f387c6889708d41ae4111822204b2224c50d097212dc078839d088f073c22081e508de16a2134c2b904d11116367818708871a1436c44378cb602ca101c203016510ce0848174884f183436644178d4a3eda207d0bb0e81103617280f288170b6c1a04409844a09f2203c567213e10163b387db07bb30642d243cd891e02ca1e5c49f0a750f2635f8194878f154c0b543c1883a10841c68f9a8697034c1a543bf8ab6073a030c6cb00c10ef601c809087770aa433a845f0cc50bde2c886bf031d03b607682e50341076e255854f0afa057a0d2c0e3037a0682077c1a1034a03bc0af406d808e0bda028c06d00a20a740ed903087731a9c36c43978aba3fe21c8c55f0db10e3e360818687130e5c1ca86a28707156421d437b88b605521afc659030d0d761718fb886b71afc2c2818486b3156c36c434b8b6a084a1a4c55d0db10d1e153818c86733df404940e5823204840728fb886670334828431b81c204fa189c2b307610c4618581dd207e049a0f7c49f03dd07d686281f48607119c05c41f983f2077a180c30b03b90bfe16d833a83df09940f742fd820608cc01342f7897e0ec20fcc75b03f20cca075c02101d604ac11c42d583be40fc0ee42d382b20132159c391071e1a8a150c04d207a077214fc6bf0b0a061a14dc24f0b450a6624f839f096d00f601e9050852b04e4363831480d70c4c34a831a80c701ac0314287808e3e92140c03b20a109ce27584ec84e31b4c7e0405f8da63ef2026c04d00bd01860268060832701b40c9405380a60ef2038c0710815090e02983ba847f014411f424180a2090a093c0510481013e027812684df201c3fc426d900e1ef2135c8110e85099e3c4878684cb1e243bd42638f121da212ec7890e91093e3f087de849b1f843e5424b8fc21f0211ec7e10f6908ee3f08746845f1fcc3f542238fe61f9210cc7f30f39078640a81e0842f1e0c3eb41f98fde1db20fbc80f0ea507be3fe868283d71fec34141e18fea1a0a008c7050021019605e804d00c9077e028826e83bb0374027905483af1b3c7fe41d180b63e020ccc6a70601065e02c824a832b1b3c37a41918d9e1bca0c7c6cf0ddd06263698348830f1b3c37641858d9e1bc20bac6a5098505be368854682db1b442a4416b8da2152a0afc6d10a89055602d83c8826f015c09b413d80ae04f209fc057027d04ee02b813a8273015c09c41518d4a1312097c6a5098104b635284c682571a9c17f41298d4e0c0a07ec6d3069503ce369834681af1b442a640cb80b60f2a05dc05b079902e602d83c6816b1a9c7d840a587263eb2003c0071a7d)) (q (ReplayFast.packedGroup 6 0x2bca146c28d04bd258e610832b1379258650780fb1939255e2808517185d234e366849f11a5255624f85349277127c29a850d1faa1a0a490c4b709a60f3c2d1491f895e1a8a489c62913c923ae24f88eb0795240e5708ae715f62bf424f850d0a6a23ae7ec84b68887110c1af48e599e615ac66e48d39faa14d2458c32d17ed22be3148bf490a318a4604471b9fae1f62377c48907810a8e221818481a318a45724001882a104c2a98001115e0a8c068447f855a1bbc2d942a391a60234151871b0506122c42842c7979a18bc5df40d191ca104c2a9808d115e23ac16388d311621c6c06880d50b3211040788903073a060c13089130fbe1f943fd847f0815244e31486271781240e1ce818304c21f1447a887f1206102a23fc50d08fe1dd2481c7750f621f5c480c50d097523d61968b8291d7072c469913e91cb22c43cf4851802e214218dc31b02fd0b1e4578413058e234e00e80ad05050b1e15182c6916b0cb4459c31f11451ed63da886e9163104c4578dd1003a09a2457c553033a3dfc0b748ad916620523e9c7d31931206e1db85e6902b1734321862483c718a40f146198c321b7a261c3a31f89000600084c2900f08f440586828987154c0b7868b09851fee31488148ff318a43138cb68fc318a43e9c32d17e9067e31487d3065a067a3e9cc15063e2d9a3b4c7c30ed11f3e19689e68f870cb43e74769983e0c7c5b9454386320dd2268c81b0dc100d61938aa28003000401a4453865a342214ec32d1245000600084130ff1078e3138d0a817f341c3178d1c8003104c00087c30aa622b2000c5430da2154c36c88af082612242df85c30596079427a834303061f84106804b00aa015c02c805b0ed21f4c0a087fb100e03ec6c58d791ad635cc6bf8d251b0a078c14e845309a202fc1ea80008a871b442a986d90d0a150c20986f50fc2015c02d84f311621f0a459c26f0fd122c624485bf0b86082429548af882622bc3fcc7f90342006c38d48af8aa6104c0fa88ad8fc2122c06885c2912b33cc443c32d181521fe674862f19e121461d88440906b178433048158c4e3422409c50b0a1a3162408c50b0a1a18a462c480f8c52067a406ca050c5e283a403c0fb09761d140da47fb909a18a4428428f918618a44634035882600d43fd828f0ff20b1424b480597ea18a45fb47ff86462c8a120c191030a1af412047fd863a18bc50247fb802a06823fcc0a9050600840d047f583da308a3f9c50b0a1a13dc61f4715957a2bec217c32715490d1603586c8851f0a3c2a98441082a0ec20cfc627182500d6147855308261b44142819f068a0d0c36c803505861f8218ec62700c718a450340358d0a108c009805700b2047c18e8715085e07d43f7805b00b2015402587f3006a03ec42a8323108500d66c58d791afa35cc6bf8d2503c600d414e8453016e018a3f9c05900ae356c6a38d4b1aaa03ec18788428e2b1c5422047f181f61fbe47787eb8646223a3f2c6270c5233aa3f0c27501651f7e3138629192d1f5e64e862f19291f5656b862915b11f4e475862911cd1f4619689168f9f0c8c59247cb865a30423e2cd1b0c5e34123e1c7c30c4e18a448a47c3922618bc49044c59556131457e47c1957a18a455c47bd90de220c3dac32710d51e7e3cf8aed0c4e2bba3cfc62f0c522be20fac87b0c5221fa05ec0bd03e91bc62ad86f086731b4c19c42fd846e0bf2075c0e101d50a0606782808ebb11bc3cf475987c21d623adc75b0eb917ae30185ea8e230a9c3b044db8942136a327c5510e21165632785948e9f15843a746b786aa1ada121c55504851eae0568057003e1b44057842100b242b400542ab85563dea3d4c61502a91e9e34a80f28f4b08143474711833a1e4a37bc69500bd0b4e1758314824f03dc325406186ca1bda004c34f0ded00065c6800100120182050c06b114502663628319009f1a7c2fc404d8616053c06c802d05a6013c0508099024e40ec02642d3805a1cd47d9902f0e22049c04d82d28f471a8418c466385ca062218dc13d0636060204ac0c90129090623282af0cc5087610e82408de71bcc3d186310c5e31d23d1c6f31a0618d463e46f38c4e1bca3d0c55702e91ae635c86af0d6a34620adc15b1ca5182630786090c2633fa3cfc3db0f011e663cc8aad0f3b0cbc4b74799865a0cc44a144e58d8e139418c47978c02183c3068c5c8bbf31642ef8c528f2b20fc805883c877b030c1de4793894a05ba3c8c5d1004d19863558f750dbd089e1138fc8871f0dcc1c7836e8cbf197c05886608087010c047478f9cb6053c75f478d8f1a239428088e08f1b143427d88f48f1715740964789893e12da3c3c49b09e516de2db86d88e9b21dc1db887c8b2b015c02d84f1015e137c3a685948f071bb40d047818f020f9c1f68f5e8f033d341f98f508eff154c21e477d8abe11f23bdce711cea0f3c739476d879e399a3acc3d90eb11da600d8013023e149408b41f5829207d402647638e121b323afc6a10d2a13ca3aec75d1e9e0fd47a8475d87d60fb47b1475b87aa0f841ef8f58852f0a5c84d4715803e004c35283b084431b0438a421f8442087c0f0475987a63a2a3abc60b0c2224423aac6a71ef917ee42a81ed119517de2fd86910bed1d4e35586de8e9f023422047178d7a1c5a3a6c6bf0e611cfe39f88948e97093c2bd85a501e2) (ReplayFast.packedGroup 6 0xb24156808d0ac20ff455e834115f61bbc26d80b1099502fe0048001067e067c16380bf063a08ba224c32d0ffd09d61918b1e833f0b1c05f8275033e1f7c3128451011a0ff422b86290c4e33ac3bb8d0a858f1fec05f4241893e02342b08599039603c40c184b91fb20f2a05fc22f0f8a134405f88b0832b0cbc12040bf845e1f142688275011a18941fe876f032a02fc443832f048207fc3e0868e84830cb44bb40bf8eee02fa0cac76f093e08bc3e284d10da602341208195058e225428684490f9e1f8430687e998220c9c5b147e18d9a1ac41968b248f9f30741938b708edf1f1411788d309a309d4312819f08a2134464e8c8b1942258464744d1811a189422883fd047613443b7832f0f9d189600f86248f9f02342b083fd19d233c44d5860d03fa072c0c183cb0f8e1d943fe86828edf24942288cf489a3127c28687770892347468387e90c1a344c36686a90d622dd417583610edd110e2568026867f0004004822f04ea02342b0826108860cfc16487cf09a21fb43f082c9011a0ff4402c7770c520cbc1968561181225cc24481ff0b851fb6314832d182d13463eb84d10b6718a464c44d18b660ff4268862907fa33fc3e68ced0912185433c47cd893e15ac4aa87c70ece1ec43ed88110f991f5e3148d0c8f9f14d41c7c629071d14d63148cd2867f00040048561011a110c117833f0a6a1f2664f82c90e9f0cb44024535811a15847dd83fd093e14d4377848908221d3c2df839d09ea12dc1d887ad008e3f5c0e68183079514d604683fd0a6a1f243bb82c911291f2616487ec8a6b127c1fe8cf31a3e15ac29a82c90f8e09343b38c1f0f6220743ed86b716e61f243e6c5a50972079407885988f9313d428784f7137621fc65f433f867e08ba3e0c459091602ca26dc4db039511462b082050dea2c4c3474035806a2ae220cc451156d0d0e1938a9e848309d4046856108ca108400f838d0e9e10641a18240883310640e545b388ca108400f838d234e1d3a221c6d30546110c1a184210b6607340e58023003207ee0fd811c8c4b02bc210434195c20d0456c419586d60652224c5611006202c145824f089108be046856107fa1f5403186250c5208bc3cf8af315e20b2455c877715ca12242e181ff0ef30cc44a54777893e15844aa87c70ece1ec43ed84488c4b018c117879f0ac20ff457d82c9157a0d0424485c309b707fc223c33112990d0657d8afd0ac22b9c481850d12aa113c1ce876701e21f6c223422f83ea08bc3cf42c79eee1a140c3422f8da61584221826880c7259c57040098002018c13083fd001208bc16384570c52189c64b8a0706822f0222bc6290c4e3342163c00100c600241178457101a08bc16341958d820652163c26107fa0b1c0c5840b0ef209341e587d688af00040318009045e08ee4b58cda845f09944cb8fbb04c20ff4156823b0c52115c26d8b9d193627e40c5840b0eee08bc40a87c11925136e156823b07fa0984314845704ca265c7dd849f09b6282c4ed82db0c4a280c3e0c6150bed18962e686b31159136e1fe82610c520d045e182c9065a2e0222bccd3071f0cb41648c0084770ab413083fd067e0e3c5cf8ca113f6062c20587790476093426d8457190e323c2ac84890b8616fc0f28523126a06d21c7c33f04c20e3c50882c90f9d0e3e1fe8341179e0b2447a434183160f2c7ed840a867f337418bc32d05923012156c26503220ab4164838e84cb119415789848013018c000899704c20ff43ea879f00120c5c3148aa915be2714579818b07961f243e6822f04ca205419f834121ce2bac1a782d7154613163628314862f1e7c5558ae1138e0c5c0c587cd04ca131416487c0862f2aac57089d5138d002636e83170c522aa45788adf138a2bac0c5849f0b9a1ab41e587c70f921f34137822f04ca0b74312833f154618ec004431795562bb457d8ae1138e2bd40c5849f0b92180c35683cb0f8e1f343b2826f04ca1a6416b82dd067e13ec28a8aa5069e2b744a686c1062d27560c583ca930b0a0c012842092c31aac2b58ffb1869234e1968c0490ff04cc27847fd8a1a144462647ed865a30823f4c6070d311ece2868511189d13463598643102a1ecc117834f09a11ece24f85cd0d6620543f487ed04de093416b898507951da630986cc8cdb1904303900a88a30c9c550419f86c60902031c2c504ea00047dd83fd033e1da4031431d865a203a031c0630ab21b4c7bc86d90d1a1a14344879f08a2189c3fd87df04c20c7407d86290cda342c668849f09721ecc11e822f101620543418cfd0bfe17ca3b4c4650cc919b627a84fb09d21fe2228c7d71ef211443e287fd1ef203ec4b580bf0d56127c317876909721eb411e8f731fae202c1e58683030619b40c4834f0dc11da627a84fb09d232d2228ccdb12c2346c24f845109721eb47eb83cb03060cb41918189183a0d845b8445189ea13ec2748cbc80c71e7c3b487df0fca189c03180fb0ff618a42868d0b08a233423b4c7d710fe234c4ea89ff142628443b48a0493ab03ec31787c5199e113c68348d39a3a336c4b08d1b089f255424f850d089d1da6355850d0c1a234a0cfc79f0ed209041b58363033d1da6120836306d61da43cf45b38842007c2d949c9869e26160c1818892df142c228c45112a925ae3178cce92d31acc32086de92cf18a456f49658c52))) (q (q (ReplayFast.packedGroup 6 0x6fe6b786cc81a3031400087c915b100060df80c503d603442d980010592031415f81e305d616743bb836104fa089c01081a304c21a1418a41eb837e0314000841d083e02c401282c904fa16cc2ce838f03c70c8c3148b42837f18a406287d301a30c5c062c0c508a203440df82c50e2a078c4a580c501a206fc228816483c711440f140d180020b1406841bf818a114400082c501a21f04314862d0fc903461b181910546119432d89dd0841031637a80d1049a00040df83fd058a06fc312894d093e06fc223832f018a07ac3b740c5837e111c3b785590b8616fc06284f508ca19e42ff868310060a2c25b832d063a07fc4bb4447938e1a3c3d281ff088e2af2312cae119ba27fc3d288d287fb2bf4509868f0f4a07fc4b1424d81a2000416283fd12d618944a6824d19d218dc540424d8d5625542b5850d127609343b385ff103a1f6c36f87ed0b45189653c8637199d11fe3e58aec8673142c1d184b684c31b4c7be41eb837e1e9437740d1800207ac0df86f5058a03444b341bf88b2276a068c68b0ab2170c2df80c509ea119433c81bf120617fc1fe86ab0d06200c196833903fe081430a80d1065e09844ba43398dde244a0dfc1bf040a1acc3eb41bf8c52282a062c62508420f0400c80c5067206fc047868d069a11fc0c442618b9a127c3b387e70fee0f2c13088148d6718b43e646198c861acc36f41eb80020b144cb87c112060ff431481ea889f0c8c51841eb93ae07ac17ac62d14fd07ae24f86ab12aa15ac227824d05ea207430c81ea93af18b453a48878c52221a4b7c32d08ad1bd616286f50002275c0d5881101f625ac3b786ef12de18dc1fe89d892df25bc67449dd804a09f24b7cccf07fa25bc62a49db891210724ebc6f5058a275c40849d994f22a044b78a5893af25343e589bd865a18dc523496b9a0e18dc54a48ad8c6e289a265c4cb0f950986130896a8deb259c0d580010dea0b1445686ef137a265a377c55909121bbc37685c301621a341bf82f101e6068c010827c93ab14345ad48ad915a0b1448149bd81f618a41fe862d14ea29fc4b78a54932f18a43168a8c930b031404748ad92ce0b1431488ac8deb0b1434546ef884200642ac86ef0dea023a19fd0fd067d20362ac880c92d7060c16b834c92cf0b143e04965865a25861918a2c8bcf202411185e690371734321881a92430c8c5a048b1916218b431b8c949163299c3fcc62914d1092e127824b047a1ad424e856d12411ef617581fb8d8a0c620e5c2d10165022604481cb03f60732000c7bd000221fc45887f9129b34144a5c63715251fe64a587f90fa318dc3e847f99296154c19686370ff2291a4a5c94b06462d8a4a5c553065a1fe46084935830606d2458c0011162240a492c4890b85240e31488f58c5a2a2a458c00110fe22c4314862d116b0c8c51a48b18c5200043de887f0aa61fe4456c32d110f18b4522487f8f822046513863715d9203624485be900b122433c40db85a2036a3ffc22705a51fe62ce83610dda089c34282d28f8318a43e047ed88de18ec33c47e5946a0c7c52247e1864e2ae23efca17064e28623eac041012d1f461918a368f9f0cb452347cd865a29223e0c62d14491ef600087a78d161dba3bbc2eb06c206223b7c76f0c6e18d4530476f950e18e463a474f8d162a4c31c8c7e8d1718ac314862d14bd19a618f8b5e8933126468245438c5618a463c44578c52115a29ac6111559099e133837c82cb1f0c0b244db863e2cf2000c2c90001134622c841a88a30dac3608184888b0cb46074001888a000422884cb8c52132c31a8bec899718a419684998c6a31fa228c44500021144608846d865a3412228c45108af18ac5f54451865a18ac63c444580020e3c217caed0c6a2b421c7c62b0c522b3a1a0c68b0dd90cfe2328668863b27941d189e285471e9c0c240018002104c2a982a305921bb4346868501e609a402b8059015a150a18bc62915ad0a8e369855308260a8c1b1800904d10b1e22c85be855b07b478c429d864e3162120c55d0d4a1bb211dc60d0c222b22117c42108b211020fac5a509321b320f1c4491a0904462ae83a90221067e5ef8195864e2ca20b2c42f157902fe3de88b500c7232c191888a801307d4147829d0c521f42000c0011f7600242b0808d017e018c11781a9039a072c0f2823b03fe05c40b284f1032a1f7c1fe8c8f1916321c2f88c9e832b3eec0468561045e06a40e681cb047605940b884f103fe07f43cf819f032a02342b0822f0352073407881e30c4e18a440787e50ff22f041a985468477047400b8dd0845f00840118283016210820cac08d0f8a08bc11d86f103fe065211dc3fd058e234a117c08d045e0814378422f811a0ff411d82ad045e0234286877704820cbc0fe89bc855b34743bb8cf084cb1d9c236422f8c5e33a20cfc2650ac21112031c2c900c61f543a785b3193d018e0008009011a02fc11782c9055a067c0318317011a0ff43f68805071d0c5e1fe808d045e067c15685350c5233b43e68d0c81a318a46004063811a08bc0cf82ad07fa0c5c03189650eee034218bc08d045e067c3148af0845f158437784890b8602c40ff8283002e00840d4811d0399067e0cf82c9055a02341fe822f062e0b1e1968c210eee302a117c2c9055a307c66e826107fa347c5e78cf306a625547ed82fe833f) (ReplayFast.packedGroup 6 0x1d226dc2790c6e18a43e7434d884e0d3426d858c869b0d34213854d0b1b18dc510454d8db609e4213819d0aaa06241a78637143e2874280854d0ba2278a1a6c275084e0f2426d854315c509d613c8427069a1b6c13a819d07650d3613c8427069a09d40ce894907650d361e48279084e136c13a4201833a09c4120834d044e080226dc19d03121a94252864f0fe61ba430d44278f9a09e41e484270ff1113e1198237004d109e4b38647128d101613881bd02550f2607e862912d509e6502836a845318ec2fb4201833a0d3411480250aaa090c255858902d609e4100841a844b08945f743af8d8e3fd210bc2e50a7a066c10b4343895a168210bc59d06c2089c20f86c70fad03f610b83af01fa0d0c57283c90646252c5ad434393fe0b94604853d066226a207ec3af042e0f2407e8183033a10144e4834312960f221a1c50d089e1afc3bc85650a1a0d8c1a18426889f0d8c2278b53080e2d32227c363084e101c1918ada884f2b7c4ab89ec880b085c64a862d14cd0f261d782170792150c522832714690f261d782170c5a3044193854316c50ebe10b836b951618b468242f781e215ea10bc58d0d7e252410b83af06d60f2407e87790306159417b86250c6e2a045118a731466172c24f86b105b23f421e4c2170b1a1afc31b83c90fa628ca1e4c3af042e18dc1938a4286d70ebc2c6821706d60bdc56a862512410bde1b1894905ed0dae10b83af17e627dc10b83af0b1a1afc172836b128a107c5a0436b85ca0dac4a28b40875f085c4fc4347875e2ba210bc58d12921afc3fc8217140a143431b8347079203f43bc8625030615942c784050686113a202c50d1442216450b894d1f9e1ac43e38a290eca109a1e4c6bf07920cb435f841f12c10f2650c8327083e285a1a3c36306d625943ef4343880a253213ac275065a0d0a13ac275156909f632986dd068e19e2112c4db15a5085e4a489c9129228144b886370c5229e43318183081a1434172849f016a089413e82af042e0f224b8c36b0c6e25c431489c692e318a44b849c7864e28da4b8c2e5164a0ca44e342178aca085a4a2c327065225c23e9c36b083d16362c6894b128a28143e983230c522d723e9c58d129625145008a0506c62a8431087d2928b16344a580fd033a1fe450289c9128a281c314832316a1281e28680fd033a060c1b18407128f18dc3148a78928b252c07e819d03060d8c4a38a9d065218844a249478a1a0d8c2038947153d281631b8629152528062c689ff81fa06744e449f98c5233ca4fbc32d15a916364fb842f0f4e18dc314858d144e2a4c4fc87c293f718dc4438a4693f30dac3608451031e19642c8458d84c21a342c647f98c6e1fe22c6c19d0aaa16340cd8271069a090411380170452022413c49f78d4e25ba4fac7b910010bd617a8ce88ee31ad4250856f0ee21b8a0cdc021033527b65a9832113491a2e130868a93cf15942a5c54b0dc510be21786270c5a18a4544499b8ad615b44cd461b8da6186c12047f38aaa067423a87f302d5278e5158547143d25be13087a692cf06744b7458d8b1a104c0b6421792ce14da008c2170021277e27a84b893bb0e7c7aa8f5308523aca4edc0ab0b2d25d60ce897493b3146461c49d7876e3d8a4e4c36305ef103417b827d044a02d217bc0b1055e0bda4e3c53d12ed25c629e8970932f14f44d549678f621f1a0a1c64b09aa050c2d246478ad6127c172850d0f621f1c40c86471fde060c1a786628f631ec44b384b892eb0b944b7c2710169259e078812a87670d341d9818881fb0d8c07e4963873e3f124abc323065a255c58f494786c60ca4310894692af0d8c310495592aa18e43158a3692ab2ce43168a2e929b127c29b494b8b3a089c36082d28c8f127c32349498b16090a287c50f102924ee28685110a2a25fa287c50f0a263142489cbf30a2e2f623ccc7991596260c1958be6902b26bc4c1850b13311fce23185968fcf015402b817e8fcb1f9c3f989570fc909e600e822b04f202ca3ffc323104d1f9e40a87ff0fcd234e0e4846102f520566428c910a0a30c23ffc4fb0a2230ea3f6c05700aa05f23f3cc5109f232c23f2cc8909fe30e23ebc361027201aa132d09f0ace09923e9c32912911f36089812a8f97146c280851712f9066e0cd82408f931f24284851d18751f264bf8505133903f60c4869501f91bde37b877885e30d8c1c0422f845e10fa07ec36305e203f4157818e8f4b02c42c8477986c606123b7c32311491c5645186f5864220f224cc4990c5a189c54b42d386c20b4a377c3610c411ace1d78323065a2c82334c5f90bea11a405c441f85d6107a312c3610b3a1b1c3ff45d181e207940e445b385d60dac0c4454385d6132e1b586c1083d126668d8633152510be21786330c5e2a1a223cb630c5e2dc2217cd030c6e2a420f5c1bd0345000600081eb085e07ac000849903d6111c00082c90995137e197893e888f00040f5876e862f1a9418b400183d600042a1441f8ffe03ca1fec6c50ba21a8a1d7c66918190e3e063808e863b15bc2b58cb0862f157c376424d8ef22ae2000c00103d60e3a120c34d1f7e0622000c001049a0904164868a83c70cb40f142bf88e2168a126c96f03d7090400040d18aa2129406841e3865e25ca068c12f09be0e341d740c593923fba000c0c500023254068863714d1)) (q (ReplayFast.packedGroup 6 0x161c44e87108a730a9c44e8187030a0d7c15a853901660abe1578b248a73082c4a74465964a0cc44ad44378a4a1e82153c68502da3eda0dfc659086d05b62ab855b0b5e2d144e781bf041205b44ad80f5054e0d6c0c2819116a21aa435e865916e613ec3258b6b16e2181c3b142a781de06fe2ab8b450ab22ce42d785bb03ca2c941538465037e0d7c15144fd846a02d20dfc34f0d521b9c35f8b5116e613ec3188b710cf217fc0df837c854f16bc2ac8b39164a0a9c44e819116e60cc44ad82070166196415144658b5e156459c816d164a0a9c44e80b3055f081c4ad833116e50a9e15381910cb60a8e3188b7082db156c4e78557168a153c5ab85af03ca22741058209129e02cc4ad835b03220abc5a882a309fa1d1458840ef840a273c104895b0416079444e8363129e2c442c380ef0d261a1435f8b5116e614240b68b4501ea1d143258b570f6e153c0b7825d126905b6367853881df08144e7836316222274105894f0b0e08244ad81e50d9e0d7c0c38b7108ca117c4b280ef0b7e05b427a8b570e8a3fe45a24745893e03d425c87451fe125962ac89618c622ce24abc94f031e0e04154c2a90ec1253e1b380b2929716042e1494983da16924a3cb4509f62d423fec7fd186a145c647475b8eb6346c3188c7e8eb7189c3158c808bbb177434143d38eb63a341e98ea282ab04d4277815509d9251609883188cd31b141248668927f030c04946b3902a02fa20cc6b308311f5e1a9894e8fa31b142fc431d863a1f4466446b98fae309a256c4ad0735186e35c861a927b0a4c15c82828b430b8c2d0467d8cfa1b8a48fc6c3123d003e007827a92430d4c19e445d88ba165a34bc4ab0d2d1e3e0f88f18828f1e3c0ac81471cd103a607481368b3f3c042cf8ede92272e6c005490f825a23d6350812a916b04e418c415588ce05523ebcbd706a22dea14acfed05c60a523e5c2e30d2d0a5614a806a87a70f4c74a46218c421f5a3e4c7cb0f9122b60818026912b0b9c1748026902b016405682028ff32974541850b14d51fce4fa8fea8fbf1f7c4bd851b18611f7e28a850d12fd1f5e5c28357164d1f4e23885a88fa315b4656450f8a1e20544ec8c908f9f243c483856711fd1f3647884f711fd12be36384af05de1a8a328c08d0ca11f1e099806a8f83041c09447918a5e120429346f1922614442868bdc8ddf07fc2e2468b86a225b2340c99b134615bc4ce464f934e159c4d0462596fa0d5c58e462186aa0d4c58a460f88e2183a101c05706e601aa043c2030166021c378461b8d5a32ea307c39f0a163d522c6c76f110910162028fb88b130cb450d45138b1a162428984fd187d17462e88fa88c0b10f42e8c3c108223eaa2cec5110a3a26422c6cc891332141c61c4589930613e44cf440d881210322a6cef91cc60f6c77b44df826e13ba26ac32d09a9136e35586b116f11356308860d17c9132e0548374879b121c1e64407880e2bfa23fc6051a2911261968aa4862f1b4c1dc41cb8dba075c2c3836d03950bd62278fb884030d8c1ad419b8336220a0cec36d0cb6063a0cdc8b3119503f610282f0813b18dc43340898916120c059407580ea0bd418b8075013a341407e8c951a0e06740cd8b630d8e0224667864715da0cb420f83611821022617589750111066e03a809d1a0a03f46838c95099601d404e8d0512ea066a0cec075013a341407e8d07192a0674667864715da0cb4224419d84020bac04e80751a0a06744b3877708fd080603a809d1a0a03f46838c9516c60804265cccf0c8e066a224cc11044f0b3c2174201813a01d45b180fd1a0a1fcc350896703370c8c576409d813a1a34345409d862e112404e862509aa01d426d8449013a080407e84ca813b066c224822700ea135404e84db8c5a22d43e0409d81fa0274265c07509aa14f42a684cb09b60ca4323899489970ca44dc444989aa01d422484cb09aa01d4443862d066224f41968fed0f81132e26a8075006a1f3403a84d5006a01d426a84cb12ce137c193854d96862d4c3238b6889bf2fd460b86471801132e265807509aa112617582e5006b112401a44cb8a86132a26dcb5306522692265c4cb09aa01d422444cb8996135403a80350f9a03f226ac8f500eb01d417582790c521f4403a862905ca22b2213c33110dd101e3078aca87931b0c35182178b9e1e4203ac21700ea09e431483c9065e0c8c4d586ef16b90f2610b80750c5222521a6c3fd004d085e13c80750c522b9c1a682170a7a2d7419489aa869b01d43148ae704f2302c198899686830e9c0964189859a135203ac27900ea140428d850d0c5218dc537893f1fc629a2062c6810a6d01d60c4807504f218a41a0856b069a26f431b83c91fc629a424f80c4879318dc26f434d8ad626f431b8a6f0942031606286830c1a0b3c5484341862e0f22062c80310021d9c7b980c50a6d050e401880110160a2c3dc824f028509d602f836304e9089e1b0859d044e18843eb42758306101a0c4c4270c5222b203ac42704f201d40c48275040218a4191862516ad09d6100862915c1062618b8947013b155407e83410fe501d62138275069a1b1c03a86a50946186c0ce809c80eb0d3413a8279084e022403a858c8113066c0ce84ab048615540c4824102d616241b48017003a009420d80890165027631b809c869b136c1a640758c6e) (q (ReplayFast.packedGroup 6 0x246c46d8121059e249c33384970c8211dc79741219106228c190883d11de24ac056805b00ae006c009830b060e048477f8eeb0ad60ddc482824310aa047c07d8ebc824323bc44188a305b224ac056805700aa006c00985e30bca1b8440b881d05161fdc127849f120a04840bb80f1023e12ec12183d506ee3982090c1e503fa16a442a83cf01f612ea06fc4dd0d7e1b0c363868501be21ac039887d110a13d402b80550036004c194882510e23fcc405824f037e047c0bb81e50b4a1f4c2b5887310f2154c3c18120837f01cc43e88711fe620047b98329104a221405780ad014e015c0fe82cf1102199c24b86410cda25a4184859e81bf01cc27a86bf0d861b1c1bc80af015a029c02b805506460cbc44c88a5111e209c4468ff310062004405828b1ee6093c0df81ab03fa0b3c0bb88a10cce1cfc24b80f10c8225a42cf8e9f0b5212e406f8d48837f223c02b80550036004c08f884302ee03ec0f289010b520e743a141b982fe05ee0be81fd023d01ce0bd807283231afc02d8057095606420dbc6c70e0d06462c584f282f70b140bd418d80b2015c34f86910631026602d805900ae02620bdc8610c6e24220b6c25f058208e205dc177021a149a044c37f00d5021e30f86cc80f71b1438340738e92242a02ec4c90f1a23bc27b890c802301cc5b9801100ba0cc41788b24802300445a28557082d00465888073011202ec5ab8b7300ba1b6c2cd889f1136145424f808716a20d6c2c2834f0b861a3c2ac89cf167203d43a281e703162cac25c839f0f5a1edc4758fd7217609741ff84010a6e0cf40dc857905c20b7c03d80108177153c4a5408796e601740db8b110176127402e8b730a2a1b3c04384b9024e03d455289cf027b1a9c1ac40878aca14c458880730f5a3f5c29b81830316273c1c08587113a0d9c043903512a902ee24e8b7300ba145404480730b861a3c2ac89cf167203d40c584b90f5a1edc7eb825d079610ac0dc408981122ce4244844681132274151848f037e0a8c02e8089113a123c5b980bb0b6205b40c840bb965601cc02e8089053e2d442838b7302f61abc2378141027a06340c881d70aca16045b580bb16ae0edc2508f151dfa134c0a487bf04320fea0c6c48f00ba022444e816d929e06da067c2351f710226237805d0b0e117c2438459053e061c3658b2b16e22d4434986a916e62dac2838613076e05b4401880910020a2c10c87b901120fec0af8b570942053c26b40898a9e155c5ab82991689017602e889d0396033c0448b2a819f0d6c14f836708be470a044c1cb12b62dcc02e8b510d5e141406785b10a4a2d140448287090e120c5b88b390ed21c244b140898a0a1abc44e820b031a2dc41b387690112200c59c828b12c50a1e44e828701aa253a143c3bb0321033e4ad80730396017444e8287019e0e02143c487090625845b8418d8d7a063c0c2865d0319033e4a780cf0635082e243848f129e075a0e5c95b16e6017423787c303962a9414384f50b6214942918b4516562d44357820b02da2dc44048653091208645b58b390c160e7c1fb428792b62dcc02e8073050e19242ac8b39054f18d45b1428796562d44282820b16e2194c3388b6b0bda182c4eb41cb83962dc414f8b5112b61f0c5528b2b04171abc30985050d9a200c1458633146e08d409480f1021a3f745a241cb853e2d4402e846f12b612245958b390396061c365869316e62dac28287c30c163fcc552880904320fdc1cf8b45021a10da0e5c5ad16e61b3c3e183b9154905ee3088b6280bb256c039889d04160a7c5a8836d00ba170c2e385650b02161c2928b57168a2dcc59584a10d5e0abc22487bb10063fac3b48b6b16e23f3c0e5813f857a0dba02ec95b027e082c14f8b510a9e2d5c25085591672156c4e78557168a0db4039889d05e22c440c5817b0b562dcc59586cb0d5e0e7c15782a716d623ac3cd87bb0f6e182c1db83f70852097426b83f90372048c02e80f102ed05ee1c085c50636161c37480cd12ad04fe4ad813f154a1f0c5b9413f84160a7c5a8854f16ae12842ab8b4506da2cac1578803027e16ac5b986af02d904fe1b68557168a082c14f8b510a9e2d5c2508b2b054e1eb47eb82af0f76156459c855b139e1b5c03986cf0b8a15942c38feb0a6e0c6c20e8b6b03160ef409f86bd162227740bd80b5050e011c1d6413f82ce04fc25bc2e902550db6105829f00e613d42e38557128e2dca105cb7304160d6c5a8807306da171c2e2854f0aae15945ab8b45128e1284595844986b62d4435782af0f76200c7f5876916d6075c5b8436d84160d6c5a886af09ea14945a28b2b093a0abc401876916e2194c7f98b6a855f01cc14582a70b8616045ab878907462d8a153c559096e0e7c59c420b80e61bac2e185c50aae156459584f50a462d1459c8b7316a20e7c3578fc5047a202c0b6c6cd1fe6184c5b586dd16e101ce0398b7281df034c86f4073854e01cc0c28187056a03bc1b78b2502da22740db895b040e02cc22f85bf02e2124c22441b786622c92077c2a700e603bc0c24073854e22742c38073164a082c4ab4073855e2dc45b9858516a216045ab84a10b6a161c0b681e5113a0cc4196895b154a07fc10389cf016601cc0c1818b16220db4331407396ae15940db80730c62181459c42af854e227429c818f037e082c15745398a72) (ReplayFast.packedGroup 6 0x14c362814304ea0d3c1b086e30342205c0fe877302ee0a2407888ab0a8e22a20a1c05b00b2015c02a801b002604742948f311e063a847b08ecf028a0b8441c40538fde0c6c36485d906f21aa402986cd06460cbc2ff8827061a151416c4053893a200c400880b02860a2c7b987b9049e092c2bd8fc31fde1d4c26985a30b4a03ec1c281d508aa014a060c8ff11e209b413a876e80a703040f9905900a509b624e86a9069e1dbc3628361123a22e416d82890eea1d94136826f0d9a176c26940d7815e037c12185970d26007c0b780d70aa6106a13ac05900ae01aa121c2430dd201cc07b81e10d7a1b0406f833b03ce202c127828d07b9090e07b807303c2037c19d828d0d0a09d414c83770aaa090a1bbc2990d7a1b040f3880b049e1a4c02b80550036004c0d0816f0aa2169408f81e506460cbc0bb882685331af436081e710060a641a781f906461d9c3b986a9112222242508f6f05b60bfc3fb862311390a6635e86c105310cee36080730a020c6a14cc1e71016093c1ee42758d821af414681e101ee037c342869500e6006c37b829903460cec376855f0f1a238c13a88e0867714340f3880b049e16940f282f085331bdc36086bd051a078403980f701be1a4c1d684750aa2154c2a0878d03ce200c405828b049e168c3f5831b0026029c048857b1f8603ec423842d084a3ada146c1e100e603dc06f82990d7a1b0419d83770a02159c0f3880305160c8c449830d111e1a1414643ad8d0a1bb21bbc6c106350cee360830586460cbc41341e7860a079a14cc0df0676037c151856503c203dc349807300b2015c280856d06460cbc452829f0d8a01ac48e834f06c222e40d282db0532149a1b6c07300ae015429488f10af603c407d817703fa215a14cc5650aa205bc14c81831fe63f4c19e41a580ae015400d801303490cee151856503c203dc349807300b2015c02a801b00260c8c448832f00d60a7c1b0833b034b05f40bf81fd034a047c2a8816e86771a14349805b051a1e4218dc32311210c3602b80550af603c407d817703fa210a182cff3064622320fcc3231125078603980df0d0a21dc0f0856710f207e424e8875051b154412141f981be21dc03981f90d8221ac35e887d01ee140435488710c163fcc1db88091002088c3dc84d7061617a42e4887a83c307e4360886b01ee01cc06f805b00b2015c0f0828d1e5a0cec770428d81be07e435e874d10e10786360886b0d7a21f443b85010d52015c14685e50bc21b3440081e106163c1c37383071de1078635e887d0bc61b0443586a9060a133c18681e0860b1ba437286bd10fa1794360886b00b2015c339428d8d8221ac02d80570e321ba418583071dd507e607b807301be21dc28080af0b2e22142b6830503f21ce441241f98282016402d8f2d00aa015c77f8379003a0c2c43581f900d63cdc1a783611f9617742ff828c860b01cc06f8877110a15b4057859701ee140402c805700aa0c1473e831b0bba0d9e1a7817b00d621aa1adc16f10f10d160a78824860b1aa402b805505c221f4362886b0396133c735830506370f84438430590d605ec2ee42e18bca20d20e5c17b1fde0c2c0c440f781ee220a093c56d110903de18280df0396049c36088a301ee23f402e88ef0d5201cc170831a86771ba419ac3091e4103de47e805d11de015c00d8013107a0474294812501ee3afa170c49d05c215ec3d687b90616135a18dc3050396037c47e805d00b601642938f2a85c3015c02a82e0860b037c47e81270d7a246c1db88da85bf016c02c80571e623c0c7b0830f103a092c46d412780e6072c49580df050e02bc2cb88ef11fa017402d805900ae0c147988f031ec20c3c40b82df0516049c41e430f8d521b8c36f830f0bca228c362891a860b072c06f852685c303c407d885503fa05da16fc05700aa205c40e828b0e950b66354805b00b2015c37186df069e18ec2fb8344855f0f547ab42a380e61f3c2b6856b11e50a7e41f856d10610a66468856d11b9072e06f81ca850f24ac2b688fc83bf15b439c856d06f2016c02c80570e323bfc79688a300d60cd41a783610ed61c4c45b905d209e205c0ee81df0ee6102a121c7ab0db1072e34280730f56072c35e86c111fa236c48d88a3076e090c38c85670e1e2412121c685015e16442a88fb683971a1403987ab015e165c1c881ca841722442b688a48397016c02c8057003624ac47e88db0ada072c45186c500d6246c1a78361076e1c4c45b81a11dfe1ce47968f0d102e0b6c16a87730675072e47e84ff125615b435483050d9205ec14d84770e761854493417b80b2015c18483071dc5037e34286930f5602bc02d80570d8e037c0bd888311460c8441e852108b61c3c7d7417b81be1b0c363817b037f01cc02b805506460cbc44c88270a4205fc22d81e50aca06fc446417b80e6015c02a887d02f6148422d856502fe079443881bf8a2e1ebc7f9417b90d60ca441240df80e6015c02a801b0026037c0bd888310ea14340df8825023a051a0dfc05700aa06e600d8013037105ee06f81bf039605ea0f3c323113105ee363805700aa05ec0bf87fe82f71b1c02b80550036004c0bd87fe83970cbc0dfc0df0d8e228c0df87ed0de906fe02b80550036004c08f811d024307f40bf40df8d7e1b0c36386a900e602bc05680a700b213d426e80df1256))))) (q (q (q (ReplayFast.packedGroup 6 0x5f402d80590a02051c41f829f0e5a3d847988f031d820b840264003800623fc03980050a0224aa002c02b000623fc44280af0b2e00b4039805900ae01443968f311e0624ac002830b065a20fc45288cd02120c64169814510ae1a840d288b91e1e062c483405180e6014414f832f125501461518551015e165c252816f00e6029c02c805700aa006c084817f0342084c169892b0646082a015c00311fe221407880af0b2e00b4039805900ae015400d80130f9a23c408f811d0af60a2c3ed817f03ca07f40de81c7119a1694151816f063e1a8418c820a800702bc2cb80730036004c001811f023a01442b6872d00ba015c78180591e62050402a817f061606f40e28f0f1d7202dc01582a080a3006c0098003023a047c43b805700aa23f41968121117d000e01680530546000c43b88fd11e603c402c805700aa0cb4191832f117e2244418806b05a604240bf834f1156212c0f28fef1fe209ac40b400380a60a8c0578597005a01cc053805900ae015400d872d00c6000c4828005107a04240bf88550346084c0ef8051099a3cc4787830b0316228c16988b680a3015c0cd8f02800b140c0a78f0280071cb435a807300b6016402b801b002614047b08f311e060b8426781cb000606ac08b81a302823c3c0ee8735205e0c4411f809b000a0a82001c6b500e6140402c8f3100ae3c0c02d8f61099e072c1708063015a006c009801d0006045c42181a302823c3c0ec80dd03ba1cbc39a9049205e064c10e83371e7209ec160820280071ad4039850100b23cc402b8f0300b63d8426781cb0e5a0424028814903a60cb46a4800300c9014635a80730a02016479880571e06016c7b084cf03961cb478c81bd038a3c3c75c80b700a20cbc41940518a021ad42f885a5089a1f647b9821f00a21b8a031c72d0d6a01cc02c8057110621e428084a11e623c0c0e5886b00c62104084834480c721e4039801b0356068c787818b10da1ddc093405380e602bc2cb805b00b2015c00d8013094a15440b7805301b21ad43968063110614047b08f311e06133c0e5886b01be045c4208145024f3e64156886e81bf015c78180d7037a06d441240638e5a12942a8816f00e6015c06f812710aa018c06b81bd1e0620f40dac1491e31049e039801b002606ac08b8127033713fc46d412780b2015c7988f03014e015c02a830b02fe228c0a2821281bf1cb435a84a50aa205bc0c180f100b6016402b80550036004c2808f611e623c0c26781cb01be06ac08b817f03ca06d427585a481bf0164798805b1ec20b84252855102de015c00d80df01ae068442787bd1085037e02b8f030036004c08b81bd03823c6475c814903a600ac196806481b3129443b88fd01b2212c06b80de81b3129443b855102de006c00981ab01b2045a07fc32d117d014e25280af0b2e15440b780730036004c2b6887700a606ac08b88fd01b30cb40ea88be80a712942b6884b01ae0a7c1978286805b00b4029807301b2140428680ff10de22fc45e86c70d8606fa07fc073005a036428080ff065a21da07fc05301fe3e64039802d01b2146c28684f50036004c3f381170b2a20ba07fc073005a036428d850d00a61a4c09380ff117a3f8c415412780e6146c28084f50f1a035c41840ff80e600b406c851b0a1a1b1c193888f1fc6209a06cc88300a6232c039802d09ea015c02a80d91f32090c47e850302fe20f206cc02d0d2609b4031c4f500e6017428180d7107900b6031888300a6232c093828d0992014c03181e10532149c16c805300c6078414680af0992165c465807300b6015c02a802d1e2e07c42fd80c1107900b625a805903c2016c057828d0992165c16c8f2d00ae3bfc02a8e9700a6018c14c892b0d26029c10a821302e205040d58ecd03361acc01680d901fe01ac23a8729069e241482e83010ee10b660298063051a066c46d86c5076e246a14cc0af0992165c495807311961a4c053805b00b2015c16f8f611e623c0c477830f103a093c4a4885501ae20f410a878e851b018c13641e180c60784136c0531196220c47e82438d8e22ca0f0c05300c6232c03984c911060a1c093c6c11165018e029812710de07840398243117e15b446686c100c5090e3638062824f0cb40f0807300a61ed436386c1024e21da0f0c05300b2015c0f0832d064e21ac36286c100d621f4442834f0bba182c43841e180b2015c437832311161b14360806b118a23341a785dd0c1622ea07bc32f084d037e197883080a70a6402980df04860a340f080f700e60b64186832304d90c3648388dd0ede1284362891d0fe63fca136c0af0b2e01cc186826d0d910c6e2ee829b0bfe1cea186c6a90d8a09d41a785dd0bfe0b6c39d829a85b7235c33682cf11b10b6635488d11ff60b3c47d429980e603dc06f85010a2e234206bc55f0865014e0f0807301ee037c06b80530a02146c3c6883103ab051418d405381ae090c0f080f700a6075414c832f107d0a660a2876e83ab037c121828d03c203dc0ea86c9064609b602d8059111a09b42fb863b059e198430988a084db18540f9c8970c5e22820eac05301ae060c14681e101ee1aa402c8057028a01ac1a783610dc60cbc40b872b1051051602b8055003609d41b081a1028707f4060c10902ed014e06b8183015e037c1218597051a078403980f70d52015c02a801b0182) (ReplayFast.packedGroup 6 0xa22146c52108f907ae0138f71074e04b2064c0c9011d003e007849301c607aa0adc69f0d220c520a3c14702a6058c0ad426584ca0a341aa835712bd0b7e21884e10032134216cc5df0bd61e5c63242d586462b12169c5010a1a2fc2163c53f03450ace6308cf30a16327a024c2b300910ab61568e8d07b63d52156c3cf07aa3a6a154c50f0fbe24ec28e851713250a8e7dc8fe9008a046214dcb69182e0d445e2429985322c8c1ab8b8085330d541a98b0c851b0994345897884cb09944ae4289851239dc0a78eda8513058c39342878c421ae213dc15d029e3b52136c58706bd099e1c683b084cb1f5c4a842638c6e28fa121cb4917420d445fd423f8c6a292a0a2c71f028a1c8211cc3db079e3a42114c1ed1fe1088624e84fb0971087e2ff83e10f01013e34a804e843b09242fc869f0629082e11a87c08407008c25881a1078d07c6063809083cf0c7c59741e195b6184456040ef856a03ba0efc58f06bd077664c881319d9075628881d483b3312c4098c3283ab145c64641cb98b2071e3178c64838b06d433c41c18d02193c4d840618d0e06d403041bf8d4a0e420dec3650d0e01841c081b588d60aa20d8c55302bd06ae35286d10e1d069635785671f8d062635a81890dc5066e24e86b50e2615b427b818880e30e1c03886f9074900e601c893e8327244c1c6800a825b157c096418189120e0a0bdc92f12720c9c49640d38b7e034c2e04161829605740b08e6880ff411403f416f8c6618bc52a41578a4a06020a4c2dd067905160ab81e50e3e1c920a1c30b0669049e6738c930a1a33fa090c0e1027503fe2bf82c702bd03de07b8b1b065a2a6a07bc32706462aba06fc10d025103762b385a481b3225401381010255035e24e84fb100e12e205fc1131fd10286350869509d9026635385a080cb1b443a34005800a018e4918629122d0016001800501320284015802d00e60cb4191806500c6232431388c680c7028435287ab072201cc01680030056001404c80a106460194196805900ae222c18c86a100c622ec035834f0442229c2808141014e015400d8213034205dc25e80d7017e15942b3816f1181035e02c80550026007412f82c5047102fe35785ff0c2a1b3446188c51006202440083b70b921dcc11187b909b217a414482d505fd019635786fb00ca223405f8ffb059e228205fc01b0aca159c3bc8893034215443c9409991fa026419186fb11210286002802b005a01cc02c805700aa006c00987e50a4e05fc0be81e501e2047c0fe80bf00d60c641a782d70132035c46588bd0d5e02842bd40d7865a23bc2bd80c184ce1eda04cc0ff11f9001600280bf05820b3c42c86331101019602b8055028501760f2837f03621692002c87700e6000c01588830d5e140437d822110da00b402c805706321a3416b86a100d60d3c43880991006202c3b9828b049e0cf40c1805d10e201cc43787ab000a11c41a48872800b001403280c081331b347f985ff013221f2060c05700aa25242d3884103ca0302032c5650ace0d6a031c05700aa05fc06b8f9880bb21dc015807300ae0154293887505ee05f2015c0030056209402e886b0df603dc441405d800600ac4128329110500ae01583050e2900ae37d802b10560cb441e402b865e0cac46540058aa2168c2b3887880070174015800309ea02bc2cb802d00e602b402c805700ca03641968323000a0cbc357807309ea016402b805501ba01ac06f8063107d037e1a7807309ea15b4389881d049e14b402b80551fee05da06ec32300b6016402b805504160c14452817703ca16943ee87d90eca3dcc36681e70dbe17fc11440d980b2015c02a88850ada037c06c80dd031a21ac194866f00c6209206cc05900ae0362032c05d0056000c0578597005a01cc02c805700ca22142b680df0242036643780d9064e0c644354121910a13d42b685dd059e21c4309888081bf016402b836681bb15b402d80590e26177440c85ff0eca17e443e8ff310e10366056805910de0c9c43582eb04050196056805900ae0cb41918065000b222c002820280cb0cbc19180f10d5e01cc27a80af0b2e016c02c805700aa019441f88a505a60c6445c86a105ae02841b68109097a051446e885702de0a8c483818b1e1a39b41ed82648143016402a87b7047a098c40582f90d9a08b42ff825e80cb0c8c357856d00ca0b3c4508ffb111901962b684f500b6016402b806b031a0d3c38985dd103217fc3b285f900ca02847f982da81430b3c48c406589ea184c16d405d8056000c016887711a2016402b80550a4e14b41968323117e22440358319028a0d3c350805d00c70dfc0bb405d8a4e23fc355807309ea02bc2cb84bd02de0a8c18d402b805623f2029c4770e0500ae001802b028214b2028c321114500ae00180af0b2e00b403980ad00b2015c41e802b01e20144495888300a6228c0358319069e1a8417587130a8e22dc1b9881711de05143b98109097a05bc144885503162412029c92b0d6a03c427a80550e32014c47784bf11b605ec14d83db079e3a3a029c92b02f6151a028c28700e500ae41e800309ea02bc2cb807300b2015c02a817703ca24ac14385a50fb23dcc389834f02f60282002c2eb0631000e057859700e6015c02a800302fa001447e883d0a06051a002c05700aa05f400288310a36051a002c05700aa)) (q (ReplayFast.packedGroup 6 0x6341c388fd076e124c07886a900d60d3c17184f50d4e3f8405d817111de11643d68f730f721b8c1d285b70aca24142a785c280ef124c07880b50e0e1b0402b805900f60ab43d5818d070e13d4198809b1fc2012c46e807911a1012e025891d11f223a43ab80d680973fcc40187e30516182c116844b009623dc11088e6809717242eb863707462172017c009051e1eac02c8057005e0ab40c68707070e01ec3608815009601dc198809b8896208c31b883680ef016c02b805511b620f447e891b0a0e0edc74a814f1df9012e24980f100ae0164035834f055a1eac0c6838700aa05040bf8fed1fc2079402588db11fa23bc24e84f9018212e2025c07b00ae016415687ab031a0e1c04d804b00ee144428288e080ef234427d88ce809703c438386c100f6015c02c82ad0f5606341c380770096237403cc8d7119e035c30188d480ef112c42f863711ed012e0f287070d82015c02c806b069e01ec171805b00aa012c07688f111d22084225860b076e217480985dd20163a5475a807900ee15cc2b8864d20b503b624e87b10f0a0df204dc05b003e004c4228849109e212c28883b7076221341d18f4e805f0a3c02b805500fa00bc0bf407d80fa0c9c198882680fb228c192883c805f079410a8009051e02b402b8055003605f40ff80f1021a00bc22d85650afa16140d183750cc601f442a890512560fe445b407d864e210c44988a507f22222017c009051e00bc03e8327019e225c31b885a80fb00bc078821500121a9c3d588db11fa2154477849d09f212e406787b710ce09740dd807d1eee237a017c0f100120a3c056805b00b2015c02a82e501da0bec1b7829f1146236c47e88ef116e13e41a88f0b1e3a0aac7428f251dde00bc04d429f80b20154193844d111a2244447850504be08842ff8762842b002402b8055053e1cdc14780a700ae015410a8161107a0c9c413429f80e61eac05780a700b6016402b8055055a063438382e3070e01ec36080bb0e66165c10a81610e160a7c7b04459893a277a0a1c05b00b2015c0a1430b86163c7a22ac8970c5222720a1c1431dd5114e02c805700aa39ec1858e6084f7015c02a827b1cc6110e0a58e70806302bc0538030860f016402b8309060e3b9220bc05900ae105c79442af8a420ec2109c52d02c102ee053805700aa14f410980bb02fd055e15780550fda055c2908004855f14ec094840b05d20abc221844e813b027448b444388860b3c224444d8d5e1ac44484449922a18dc43244438c5e18cc431443d951218e463b42af881614ec35083410f4d08e611c8e9d055e3d7a21bc56d03e910ce1af8f4a82eb043429d86a102ea157416786f2886331543168a5484731d7411c8e9885fb008c00d8fe905fa0d72216c3231659106620c87f88857158c36c442986361b443518427896612c4013442596ee308c1a88bd285570edc27c8f4281df06142e080ef0b7d06ce1559025062905360a681b313c1106e1b180f2883314442868a52882f0c2c779440b846a04a206ac0d5092d0d9626487c918a2140c4c1435f86ca0d7a063c559091210f40638042880f1f244cf8c3f0a3232c2202c6950d3e17d2021c43d008610ea200c0b90bf90fde0c583f687ff14347ef427d8c2a09f21fec94d0e362522062c56b01890fe61a9818b1fe21d047b990bb07f10f7e0c5849f21ca0522062c18b018905360a681b387be27ac1ab89ca816f02dc0d943fb894614ca1fcc67d12410fde1a88148847708ec20343df86a60d444e942b383ba18a415943dd99de33cc30c8cf8875b18bc31383ac86f30de435b43d98afa20321ebcb650c522dc21e8cc130c5230721e3c331181d08964c5862f131903de07b8224877b00b4398429b99ee1fd450a424d9826114c57741e383c6093214cc29905350eee5ef8ac5065a31621d6cc1108da0db21d4c1a102d50e96250856f09a50e4618e8ce4849713e4125423987b208e2101c4150405055e104815681ff153c07f427d84fa075a17bc6c305ed0d062ae834083bf1afc0ef438d85ca101213ec71704f903ae00a80ea870f1a9c3e543858da21a5a188c6ab0c350bb61a3851285430bb41fe404d9d8e3bb40268f228137053c18582a101360c42163c5590b8d070e07181c3058d0ab634987a285130a2415683df07ae0f44745428985120e141f583e31d250e167a683f11d110a261448f4e87070ac40eb428d821a0a321c0c6cf037d0de62a4894886ef15647db436d8f3e0b1440843678ab22492144c2891eb9034e06984950b7d0d961b28d150c86346a1b2c63f0c8234421afcd191a4218f468f435b81b20d360858fe886931b0445a4347868e14142ce4347868e142428a8c2e868f25ec27d897c868b1574097433d8c52296219dc18b0291063e3438365031d0cde0c78184866b0d8c0c7877886570b743fb41b586a61c4a0c7c381036a063a062cfef102e1dcc3b380c5067902e61c480b8802f005c010811885630ac41b741d38152083205ec1d301790c860738442863f14141db85e71fe506662ab810d02ea1a8425384a9089e066204cc2e301320d3218dc0e30345032e1c480ca861f10641a3430d8c422dea180c31d19f10b6616c8609060218443058cfc86031824684860908fd0bfe25184a70cd10be61d4878a85ef173c1e285f285c30b8c1d74289855a0f9c74a416182c2) (ReplayFast.packedGroup 6 0xa4c15c82cb0ac2073405984850ca2118c2098013127a13040004013804209dc0d4400d864e0cc44a940098b721b62001c00d0f5606fc0318009059e000c057805b00b2015c02a801301aa14bc00d816106fe01ac39e8289055d006e00180130a5e02bc00482cf01aa016c02a828e8027000c026800d00c60024102800300ae015400d80130e46058408e852b036e1cf413d83290e09003600482cf000602bc02b80550036004c00e802b006220f4493800d003e236c08c81610a3e01cc06a80528063000c004804b001200ac00e81b7059e000c057805700aa006c009800d0232007c0b0851f01aa0abc19482fa803f0074001801b002600ac00f800d814e015c02a812b028e1c8c00681428057004c00d8003022e013c00e80030012016c02c80570056209418286fb055a0634363806d09ea13ba015c0130036000c08b832f0006002402c805706161c8c044886a803b0024160801d00a200ac0188633065e2162018c05100ae016400480130036000c00e811700561c8c1bf806b059e04b2015c0510026006c001801d022e00ac004805900ae017437d82ad031a01b427a87a1006101b6004805900ae01ac1a782cf0006016c0f486c50bfa1f4431d85ff0f290176182882480a3004c00d8003003a045c027c883000620f4004805900ae1c8c1bf806b00a1007600482cf0006016c02c8057003a3fa4094812b04b2013c02e883d124e23f445189170e46049403e837f060e3bca02ec009003a04a412c805900b604ac0278fe9059e000c04d806d06fe017418381f280db002416780030e461c0202ec055082e3a1c7648159104d0076031801b003a002402c805700d60d840d0835d04b20dfc1a7807b0182000c04d83510026029c00482c1011e0b3c001805700aa07a41be805d0cd63b740d78ea880bb01540a7814b1cf1007600e8003009b0024025c2cf10760b043198822805b16040c3401d803a002419482cf11420b04319885a803f046405387ab000a083a00ec0030036004c08c87ab042600162ab83b8800701dc00f801d00120b3c1608259000600b40948004805b00b408680048007007412c800905820b3c03b801f00c617fc001804d0009000e039850d0096202c1278803051612d403680f102520174001406d8af601b203bc01d0bfe018c00f80d709ea012c00482c104ba03c4076807710060a2c00482c1059e0884036c8fb0c66217a025c00903761a0c36686fb0d5e23fa00fc21500f2002400f82cf058200b6476863310b9007e004804b00e6007c004802d08ee0b3c1608448805b018c00e85ff0a1a00b4366880b049e168c2b2814304b23ee2016c1b70d62115200fc07900e6018c00e85ff0012016402b80550036004c036811f02ee07941bf806b005a19ec358801f053e21aa016c05700b201ac01680730a1a016c0fa856509e60614255858d0ad605b2036c079005a01cc031850d003a17fc004805b00b2015c02a81fd02ee03c400f849b0cf613cc366856510060a2c0be82ab0bba0d3c03581f90646064200fc01d0bfe018c2868009097208f440586830d9a1ac416782c1003e18cc004885b0df621a200fc00912521bec450401d80c6002402d8055003e004c00e815702ea035c03983a507620f4c0364157803a06e204dc009059e055c13a809b02af180c3068918803b0024057805b00aa007c009801d0a46148403682db059e0ec406a823880db0024025c2cf0dfd007627a801d00960024353801f02ae097407680f1058201b416d81bb10060a2c03b87ab00b601541de85b704710ef611088d082af149c086815685b70b6c30986fc85b7002416788d90c2209d600482cf1229012e0048fe906ba03040db807b04ea03c4086834f00960b6c46e42ab801223c416788dd055624a20fcc009111a0b3c15588a0832300b4039800910e221ac16786b1055622020bec19100121bec1ff816d83f221e202ec009005a01cc02e817c803b002402c8055002600740b641b981ae002402b8055037201e400243a58a2e143446743878ab20ee21bec8530c5e21321a8c3510a3a14144184351905a1424468415782ae0022109c0a700ae01540028113021a083c109883c86170ca4191882485f7209c39f8702855f0ca444642ab8a2e016c02b86131ff6021c2b28786853f1fc4421428f905a1cf4144425d8012015c02a820902ed085629180d680f3148403c859483d320f441d883f0cda20e20ddc44d0d9905f602b80550036004c08f81770055050e02d80570ebd0136004805700aa07f4026412d86522282076c52501af002402b8055041205fa060c6fb001100c6018883109f620ba05dc2e5083502b635087a0813b1544263409b8c0e244203ec60d0c02246a03cc10d077901de42e863711cd013608381768063145428488e0805f044c47a812c80130a3c03b8009064e1152004c28f00ee01f40178009015a007c00988a311b601e41b788b706a2050c22983e107aa0f6c20b809b00620edc15788fc8063016402b8055003e246c30a806d02ee00c4026409b80b2015c1858ee880f30b94067809c80ef00bc004828f0f56029c02d805900ae0154156818d0e0e0e1c03d86c1102a124c03b88db11fa246c1db80790a5620f4089820d10aa07a4739814f1dad01e614780090e0e1b04017881500ee24ac03d891b11b6015c02c82ad0f56))) (q (q (ReplayFast.packedGroup 6 0x17fc0ac86110175050e02e82cf00ba09f408e82490bfe05243088159065a2f745ed814317d105665618acd02862b020abc2490d8a17fc18a821d080a11a406d4149823a09242ff8148823b0924362811f0bfe04720a4c06d065a02ee5798ae502862b6a036cc0917fe050c60b405d80ba01b430880bb0475047635382e3069a047418a413181c6069a092c4a10d8a04942b7869f026101760a4806d0c220b0402e414989aa01b20a1c49d0ada140436281310d3e056c18c834f0246066a098c6ab0d8a1f442fa83b50c76134c1668752825b041401340998d8a092408f86a7069a0262092c56f09420c5418c834f0246062208fc2ef128903be0888fed01dd03ae05a823708961a9c17586d30bfe1b14124831901d6007c06e83890fa101b608f861300d9047e2ff82d90d8a092408d8c13065a0cc457789b50d4e0b8c1a682e1062a0c64098811d81ba40ac3e883890cd1046e160842e82230f1c4d940ff848a08cc12f40fd810e0d7207ccc0f01df0cb457540d585ca3ee411b82710926038c08c40538062006a027c0d518b2013c02940d580a60b3c06a80ef064e0152077c11d01a9035e29280ee80ef1b442a783b880b7147c1fd405989120b1a029c0530582016202bc6dd00ee075a006c00d0d9e0e5c02d800d0d9e0e5c02b40d3821a102a05dc44b00b902be0868fe881573164198898080ef1e941b7406b856e0b0c02540618156083202fc11101a5014e06a862f18ca02bc596404d8666097a016c69d05fd003e34e86a10801003600682cf00ee00341678053001a003c026802d0fc90136029800d005a003c2938053001a0d8c17880f900c21a5435e8f8d00be0b647a484611e0a0c24594862f165900b635f80fe801f014c0068201001e00b4176400f801a014c0168053001a013407e800f040214ac08d806b01ae36241bb406b93e6270c1978930809b01340078053001a3164562832f130200b610482f0801f1a9c1bb800d00a608041b186750a5600b41b1866301760b9417880cf0576003a006c06b001a30cc31b82c514990036006805517bd04763148b2a8007000c21441178006109a07fc003066903ee001835a81f3000c19b40f58006071206dc00301b503be001819881db000c19040dd8006085a06cc0030791026600180988093000c02440d3800607aa030c00300c1030600180d88167000c44a408d80060f32043c003089d019600187608097000c05940278006009a018c0031ee10036035800d009e3162006c003001a014c03580310d7e06740ef804b0c6e02cc1658588801b03bc035800d010e18dc1628418809f0b14046400d80a601ac07780310d4e003413086cf0db2154c032804f00e1019662c8c4b13de3104076856507fa060c2d98194801b03bc018806b001a0194060804f8006013a032c0530d4e1b3c62c80ed0b1610aa006c00d00620304001806b009f077c134400d81de014c03a800d18b100c6069803101a601ac0278637058a293a027c0d3009e18a4630404f81de1f9402982e500d6013c36786a70db2154c06980650fba18dc07a80f903da03741628a5081f30b1452940f58d9e1d5416289c081a7013c07780530d9e0eec35387550db2154c06940ef80d61b3c0778bdf17ce016c1c38aad06462c64360826d0136098a077c06b00a603bc07a80f9159603ec2c3809b011903ee22881e681f301ac07780f50c6e0b142c440f581de1b3c3538f7700b503be1dd86cf0d4e3ddc02b40ed88a2065206bc0fb01ea250a006c20b0896003206ac19f18b1034e3f28c5917be30f462589ef077631040f682e501ba1f74032c49d09f61ec202ac62917c5014e0298055058201c202ac06b00a63154316805480a7014c02780d300ca00c2069c053009e01941dd40c18c6e08fa02bc0571851016e31a805a80d701b4035862918bd02be1938be4805b153c2c0802d01a61a4c07f404d8c5e013461640a7820e166204dc00304d1023631b8a5c80a7014c044c0710861021e4098c4a80f3010c03c808e80f71b3c1c3407980323eaa038c6370679014e1628052806318a4018406380962f7a02cc05900bb18bc31b8a5a80b305bc62b405380ee0174027806303960b6403880790c1a311c029823b085a1af403d40538006127c35e8053165a0cdc1a7807d13e2062c0a4877500b2172c62f407d8d9e1d5203cc07918ad01ee001818e80f30b040b74071971218345c7406380e2071c001804f00ba01c4031862f15920c8c0de8b2c80c7018c353862f188e014c59683770d62127c3d986cd10060a2c19585d50f1101c6001805d009e31045c48c5918ae189c03882d5037a2ca2038c49f08461b3c35380530eaa0ddc59489ef18961ac40c5850d010e1b3407c880305161d9c3c4894d079615a40384077986e18bc6194073811a0a4a036c62f00d7315c3138c5480bb01743178be50c5e31941938b2d0c5e18dc52d832d08962b22031c62f171d01765ef829d1652315c62c816f065a112c562404f809e30a402dc6291855016616e86b104dd01561648a54809f18d402a804e80af18ac62a40558c720b1452a4053800606f2028c6cf0771013e0268c2d0c5e30a2026c6310c6a315a025c32d158900c65f1836d065a3182016c0030b0203bc016402b8202007e00182f4803b0d94203401b874e0d12009c003021e22b2000c003011a) (ReplayFast.packedGroup 6 0x1c407780030d322d82077c9d51685030e01786290c562cd2017c32701760c9c0178c11058a024e3178c1c805f0c9c05d8127005e030c049880f0137148c40685830135024e093802f018604cc10580790d62049c03888af0de21b3431488030516102c27e80f102163f7c0108203180101e62ae828c8083148c2ac805909120f64406820700f2174201cc52303fe156c0838649077e072401c817901de406c2608041012602a4265840c81df148c0ed857d05be1bba061c32708ad00be193802e814f07fc05340778b9a0632017c629026603bc5fa8bff018600bc27d86b100e21b34401877313ca1a9c03b8c0108ae018c1bb829906762e02077c1330186035c09340c38d6204cc061807101763dac36688030516102c078862902e9030e099812701a602ea017c127005e07fc2ad8133020e04ac3e081cf039203bc34d846102ee030c2058755012504ce3148132818b156c0ff81090a4a234a017c6b1024e01c401780c5034a1b34401828b0306067a0d2c127061e041c20580ba833f18a40cf8886830703c40838323156215ec559402f9ed6214403886b10d9a200c40482190ece049c084802f031e18a409980f7830a04aa017c323024e04240c181a5073a02740178ab501ee100c55941a580e218a45ff813317d6000c7b68c0e833f102c09941838c522f7a093c18308ca060c31481268307060c314811c833b33ec1db8c5483370a940cb4199893a17343fb82d7019e055a0c2c6a1030900ae172802a832b14040d2419189123e6a0c7c4a706810636305831e83170f5c317862716c5062602380e48227044c3be40038006047e22582c1058a047c31786270fd1056e35586b109b618bc5b4411f87a20c9c1eb40b98d861a7c0c480b2811708d420580cf05ce01cc072808b1f2d01ce03982b70505017e1d183a1130d000e21782cf023e0b8c3628249085e185405c83af00be000a05cc2e30d8a092418a83192056056c05c902282b71b1412486150ca61b742fb84e500a9047e21782cf02b5037636e86bd0ca618541c1805480070b8c3628249062a000c05a902280073fa411982e30d8a092418a902b023e0d347f686a70132021c06e8003072a09047ff85fc83130f142fe40b9816a02e417186c504920c6435381350686021a0c3c06d010e04a20b5c3c502d50616173806d05f202ca0c1c327065225da010c0b3004105f6253801e82eb2ffc1108bf480430304010801e824304ec09084a90f4100ae015849282df08dc2f7416d968613ec5a641498d5a05220adc0bb064e055a009c15b046e08cc009416b8d420ba426f415b9f7204a408780b2802702cc009812a82b30ca419889ca82af055c51a8629146d055e31681558c6e2d8a079c37505ca02d420480f2817727ec05d41498d5e1ac45a74143843e1d6474483e51d2504b6059806d025501c60168071009e18443098b6502860b04096414380e210ba08ec327065225ca038c2c500e20b3c08e8327017504e634d835880e31844038413386461f82096c3271825049e591833112b104760168a350c5a2d8a077c041008a073a062c2d317fa13ec5f940ab8d8e055202ec48d090a012a016c02d023a017400686110286049a031c6d3070d017608e802d025a049c077860b00ba018c7f680aa80bb04b4077860b005a0474062805d0bfe0eec2258a55018e04e2077c02d023a04b4093805d018a17fc077832d15d6112c54280c7026504e631c8c2880c7182c08e8062824f303c3058bde818f2014244833f018d031606281270272003401681438c1633ec1968aeb089618b45424139823a049c062802d181e182c0064127818a1844006412585c60a8c088cfcd095d03ee4ed8042818b0314305812d023a2f7c1968ac5089610c207cc47905c2091c1b940c581f604b401680c5177a04740888fe101f103ee096802d018a2ef417586d31a021aac673811d181e324c093844515d602d42498237046603c43238ccd022e04447f680fb1406049465940fb8d8e1a9c7f680fb08f2280c1c4834f03da279c24040c5825a00b408e8c0f066226cc06280af01f10316096802d023a303c6808ce7066226cc1a986ab1926049c2228aeb08963fb45428a0303da03142a58575199a159465983930aa604ce31c8c72825b1844301802d023a2f841968ac705c6033c31b8a56824b07b42bb411d859e0172075c4a50aa20ea4071816a81c30c6405cc2e302720384095406d822a04b2016c05d059e017401680b9029209242ff82e300da194c36e84e50bed02e612485ff02660ebc3e382cf0f7a1014329865706e501b612486c501d500b602e806d059e00b42ff811d0172121c33c411d80ba195406d40b984921b1480284050bea17dc34480b880db092436285ff00bf194c36e80558bea17dc2e78302805b0924362802d01d60522016c05500da092402e85ff02ae04741a7815902b600b40f0812500be14d40a1412595861844572405f8bfe1b141b6811f0ada14043898125103a093c4a4805f138618444e2405f8c521a945628adf057e1b4456782a100bd056e55f861115ad0566566861115e505263cc861103c5015619681430c2201520a1c05d058a02ea02fc10900bd02ee4438c1080db0174167805d04fa02ec0a48143049217fc03686110f39052619680bb84921b1405d80eb85c603ac81183148177)) (q (ReplayFast.packedGroup 6 0xf5408e8f4300be07442ac805a8053058403081d300c90076132816100623e2c7cd401582120054095869b0012006c3538f77003a051c041401d82521f541b880e90226004414381ad02b224e200ac0050032011c084800500320dc400d86a7003a005403085bb12261b6200ac01d0212001400c800906e2006c353801500b2121c04a8913103e058413283b90a9e16b4098817b05da02847d384f1003e247c1bd40158012006c40f8161002a156401b401582120dc40048005103e0584132806f003a006400d859b0d4e05a403f8015005200fc00f86a100ee3c4c7778e85017a0684322407f8916006408c808f01ce038c08d864500ef0bb402dcf8904e610fa00ec109009e001400c8009020e0a2402d80610f52007202dc0090212207c0b08082803b04240e98f948013006c353801d019e1a6c004840b019e1a6c162810900360e1c0188371006e207c0a54037844a18c40614031853218bc31a8b3b19060d5c5cc401d80361a9c00e85b9018a006c00e86a70b7216f4018401d803a04ac1748109026e0514041401d82120dc440f8011050e052c0404005803a006c067869b0009007600d801d006e02b40954037803a006c2ab8109020a01fc097807700b600dc008837102ea0a1c0428eef029e3a12042c15302c6398202dc01b0aae0074082807f025e01dc084805b02420584008817480ff1a840be405b820a007400d810900b601dc40f81610022250431c898e80ef0e9c03b401d8036155c00e890f013a1e9a018d01302120dc403080ee803b12fc00d851f085e006c353804f010a1e9a00dc0310036033c17282c501161bca00dc031019e08d435082e5019a0b14173840b0212084408a806d00fe006c04b86a1003612441738177010e007204bc0d101d5021e34a816a80ff00c420584bd0292033a018c03101aa00c403f80cd02120044154808106e208440438e8502ba3c4a043c62102f20c3203fc52f006300c4084815680630424108807f006204a40958133046e1a8434a82e901660e2c26f80830276050a018c115020a01fc04d8233010e00c404b409b80fe04547dc86a10166025e00d87a680ff028c1198237025a01fc0c787a681070044040c9410c5a26ea03fc0a3046608dc0968023085e042410884bf097a01fc86d8097011e05b424681370876013c7dd809a80ff12f408482110d4e060c14086d906e201bc03f8083010206bc0a64183897a12fc22087a682af0b94249810503560602077c0ef0db102a6054819682a3055c742414b82a205740a58e6082a33b4c0a78e6e819b033401e409b86e2054404d826482f719140bd414384ae051208ec9b7023a256200ec023027600742968161009e006c0a1418183460eca0acc15913a20c944f44179864a309a0bbc617033601320bac9bb0c56263a0b6c203004d05a60b486330c6218bc52f4169887a18d431b8a62813f0c7418083910ace330201ec03d20a200ec09440078a5e001a04dc09f013503be36a86d10016064c07740f79206347c5b988e501ed0596279816909d1044e01b84b7026d001e08982a9000d055e7a283e71e7d041e0ab810707ea0fa41f78e8a82a305940a883d507ce3d020b2cf3d1cfe0f6c79d4157820e055c1f583e31d39055e74883f11ead055613f822a820f041c0aa83e507ce3a8a0aace9b07da3da2052c31b048102167bb81810912029404241519d020f3c74141438b26050c0e08f668287050c4d684731311052634d83b881473ee4094869b0d4e1c7204dc77b0146052c3b68e64803b026c00e414388e211dc4c6409b8f92026a099c8f502a1049e6388c811946183c67b411b926e18bc4994109859e046a083cf591eaa0fcc7464047808e0ec207bca11193e2f3c1ef8cdc81df110420e40198046006408c40e181ca04a2069c2e30d8a0382062c12b0d361b62061c6351369029e0a18238813f053c04f854c8147110c2a6409f87ce0f5477d4085814602141e7809e813b12fc1d380f68137026c28c84ff133d026e4d78507196101de0c2801e808b3ee409580451f3901c60c4812880ab06042108fab00c20d9a01ccbc517122e9c40d8bbc806b1abc03b402f8d82092436e86530c2a0152008c02f02ae0b140c54001805e004400081270186029c0ab4011824e004400080c3041600e2008c035005e2ce4000801116ea049c0388b5101362d1427d868310060a2c4b18b2a800300bc01a8447005e00d45ae809d018a2ce45958035005e049c7f18b450a1a01c45b180c30746041c03e8b750d06200c3f1828b0c6e0ce451b867f000208b42eb40c5805e00d415340c3806a059204ec035005e2d44357807116ba140436688030516202c595809d168a258c1258b3916ea01f40b2409d806a00bc5a88b2b16ba049c084809d1672030c0aa8a36818714043578071070216645ba81e5086d027635780710a021b34405824f1012086423882bf032a15942b68b5716ea027436e839d1eda2daa048c2cb012224f204dcfe3018900d6077802f024e00d406181570136062a01ac03501a600bc03881330c522d345a1816d00061b345b08199100503be0178157005e03bc3148b5a81df049c01780c3006a034c3148b2301de102c10584fd019e200c078810b139a2c3413582290166080c5a940d3806a00bc09380d302ad00d631480348267000c0a440ef805e) (q (ReplayFast.packedGroup 6 0x2ddc67080170b921aec0f7400b982a2f0c5048cd319da00542078228800b004c00680cf05ce102c11a844b0009001e0058006802f28545e9842516ee0cec670401597862d9c1fb8cd28027000c24c40118f4e0b14379400d8816033c11a80df022a0b8c009400b8c5e002a004c0170149001e00a89be8007047c001400581c200ec0024003800610bc353801b05c6001c36980b5092609c4119823701c6009c00486c70732107c0248369001a02943d3855300ba10ea006c6c7083e0da41c68075011a00a4347400980360b8c00380b50466124c13880e3046e009c2a186a70f4e018c4b780a50aa6105408b800902bd001e00d802d085e1e9c008800700f202fc2ae86c705c61a9c7f48115020a003414080c900320e9c21f83990cee01a200cc0270cee03fa006cfe9020a157405f80fd074e1104148835c800f10bc00d802d0f4e00440068007006618a43fe400d8d8e0b8c0848489001a3fb47f48fb9027a043c168801d20a240040348251062900362ac82e302121a9c02080231fd200dc00c8017008e0152003c01b00221e9c01682e3001a3fb47dc852f0eaa001c12d8e48801b00443d3801b001a14bc01186a70daa0492011c2e30d4e3fa400c80170046011c021822f007e0462006c011003600f4353801b05c61e9c00882e1069a1b1c21786cf03be0444189800d048e09141a682e30d4e009c025805d0712019c053825106b9004621787a7003600c405f855d021200d424480d705a2004401c8115006e0e3c0c84039803602fc2178039018e096423d40398aba014201ac42f0f4e006c01880350a5a0b8c7f481050072091445a869104660af40aa4039822a014c0364035803602bc018c42f0f4e006c01a84f50fca156402c834703fe081c1a6808f006100d621787a700360b8c08480390a5600d42448559101a016407a807b20460b440088fe902063ee41288294807310bc3d3801b1fda0d3401a8559071e0b440184035803600b40848527011202ec458804f10062024400828b04463dcc3dc805b006a0c4402f862d007229fc54681b514d9017e6838cb519d206d45df40358112016c00d82e30d4e1b3c36081b30196017c3168a6d150a00d41db861d1e69017e35386cf05c61b04065802d19f632d43568221033a127426b80f11ec6048c23d82510631016e3148637098629ba027c6cd0d321abc65c8629196501360828fe8808f080c2e983848087039c055403d821203e201bc4bf004500c62448f9b04ce010a014c58301b5008e00c8046802308342e3400b96ce305419289b68013117407d40058c2e00c2000c1090016001400082350011002e002800b00223ee2009c2e70c2e00c402680a90079004635381388017001400582e5019e01d2005c0050026002c0848005058a0004004400b800a1bcc012842f046a01ca004ca0500d50016005800900c6002c17286d30d4e0014015801107120e5401b8009004613f408481810052154c271815e806707640ea81dc802300240088559062e002a008c0370012002c002802b09fa0424008802980460b940c085530962057c2cb80b101e5004600586a7000a05bc249802b004a03b401182e50da6036401b800901e23f8427e810900661a44256839d009e436c0b9816709e206042b280110566004401484bb0f5a0a2c7b987db07ba168c237877e809f0424002816f001613f401580090066124c01280ed006e008c172804f0302154c0af84e702fe26141a5877e809f00dc0058005005604240b780090066124c01280ed00460b9426e81b1030100de004800b000a00ac01182e5021210540c040338926009407682e50da61a9c0b283b303861b62004c00b001213f408482bd01e50026004800a805332444fe8bf9194a0de45a3400b801600a4067869b070e002c162800b081603c4002823501be04241b883ab009e00dc008805b0066185c16c835f0cbe3d6a019c0cf05ce08d40b7814105e6176478d8285056e07c41418eaf1e6600cc10d82310ea207dc827870d052e02dc78f82531cfd00a600582c50016033c34d802902120ee4002816f00420b9c030823501be102c0788371009e00dc008806500be10e47cb405f85ce1a7c350823500be01bc30b82d9086501be17b82550171019629387e50b26027c7a3405f8cbe465414982b7086a19941e1839a806f0a64143803700ca18441d184bb047a202c0ad86cc80530014005823501be033c173840b02120dc40b7801101220a1c1d5804f092200a402dc05b00be3262014cf3d024e31c40b8829b1e21002e217802902120dc4002816f0d4e1e9c7bb848900421b44005801108220f0414390db00dd01ae008836a80cb0a1c2888037848618941a98355160900c60cd825e805300dc11b8233021200a4002801b050e00c407b80618406030202fc39f074631e202dc3a1074631a201bcfb905ce0014094810b02020424014801b050e00c40b680f68063006c3a74029800a043406f812b04660ba400d8187031e1d3a00ec2590cf1006e0848010802b2ddc1928c22800b0334002400985ca033c0b44005800a0b9424980b5046e0424004811901c60eca004c0050036155c18b400582120dc400d86a7000a002400a80cf046a102c16286a10d361a5417480e500e2006401f804f103e0074014803105da028426f846700d500c60a88f3f1d0a) (ReplayFast.packedGroup 4 0x400182c50009000e0018007075a0932003c2c1000b09e411380050175000e00382c50006005a003c27900070424000800313f60016196887e8007000416082c500060cb43cf40038c52024a000c00b09fa0004003800505c61a9c08486c304920c540fd902b068604d400f4001800600040028109002e04fc0eb4007800a042435380070da2002400082e30d8a092418a837301620ad4069800f013100260028009005e0034004c0050006042400880cf0d3e002400b401180320012003c00502121a9c003801100020b8c3628249098a40ac1b9809901620ad40074011800600540848011000a015c0018016800f0014003801b0001001e0028013000e0b8c12481fb06920bf40224013800a001c1718249009a0d22003c011000a042402b81090006001a008c0130021006e12480d28023004403d80008033000c08480dd09310046084800500020374001875a80131af430a81d70ca60ac42fa4005800a0b940678011000a1a9c36986d90aa60e5c13082e50926029400480250055005e3fd87c4800b000c0028001002b112c13c4005802201f400280010027112c005400d8896004a002c005058a002e0018278800b004400181090d4e004c22580cf08160b5c0788377001a00140b780210406002c3178d151946)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34627 : (runProg 6 (evenMask 217) (s34627,get4 s34627 0) p34627).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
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
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h46 h54 h64 h69 h79 h84 h88 h94 h100 h114 h117 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u92 := (R u28 Z1394 28)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have good : Claims4 f s34627 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3858,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z798,Z5035,Z798,Z798⟩,⟨Z1876,(R Z5626 u114 114),Z1876,Z1876⟩,⟨Z2667,Z6468,Z2667,Z2667⟩⟩,⟨⟨Z269,Z4302,Z269,Z269⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5294 u117 117),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2055,(R Z5750 u124 124),Z2055,Z2055⟩,⟨(R u57 Z2947 57),Z6849,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z469,Z4630,Z469,Z469⟩,⟨(R Z1339 u94 94),Z5418,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2248,(R Z5856 u114 114),Z2248,Z2248⟩,⟨Z3323,Z7286,Z3323,Z3323⟩⟩,⟨⟨(R Z598 u92 92),(R (R Z4843 u100 100) u114 114),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z5515 u114 114),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2430,Z6144,Z2430,Z2430⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3935,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z827 1),Z5200,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z5649 u117 117),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2735,Z6612,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z314 7),Z4358,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1149 7),Z5320,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2095 57),(R Z5785 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2963 121),Z6878,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z492,(R Z4710 u117 117),Z492,Z492⟩,⟨(R u28 Z1397 28),Z5436,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2272,(R Z5872 u124 124),Z2272,Z2272⟩,⟨Z3385,Z7598,Z3385,Z3385⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z4875,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1724,Z5550,Z1724,Z1724⟩,⟨Z2472,Z6216,Z2472,Z2472⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4058,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z942 u20 20),Z5239,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1976 u118 118),(R (R Z5681 u100 100) u114 114),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2830,Z6680,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z343 7),Z4438,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u88 (R u84 Z1219 84) 88),(R Z5354 u100 100),(R u88 (R u84 Z1219 84) 88),(R u88 (R u84 Z1219 84) 88)⟩,⟨Z2183,(R Z5816 u124 124),Z2183,Z2183⟩,⟨(R u121 Z3057 121),Z7050,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z546,(R Z4782 u124 124),Z546,Z546⟩,⟨(R (R Z1472 u30 30) u61 61),Z5466,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2330,Z6020,Z2330,Z2330⟩,⟨Z3451,Z7777,Z3451,Z3451⟩⟩,⟨⟨Z683,(R Z4925 u100 100),Z683,Z683⟩,⟨Z1791,(R Z5574 u114 114),Z1791,Z1791⟩,⟨(R Z2503 u128 128),Z6292,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3722⟩⟩,⟨⟨⟨Z163,Z4226,Z163,Z163⟩,⟨Z1023,(R Z5264 u117 117),Z1023,Z1023⟩,⟨(R u71 Z2016 71),(R (R (R Z5703 u100 100) u117 117) u124 124),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2873 u117 117),Z6755,(R Z2873 u117 117),(R Z2873 u117 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4554,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1254 57),(R Z5393 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2224,(R Z5835 u124 124),Z2224,Z2224⟩,⟨(R (R Z3233 u61 61) u64 64),Z7220,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u28 Z565 28),(R Z4814 u100 100),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1580,(R Z5494 u114 114),Z1580,Z1580⟩,⟨(R u126 Z2394 126),Z6080,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3521,Z7827,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z723 7),Z4978,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1828,(R Z5593 u100 100),Z1828,Z1828⟩,⟨Z2623,Z6380,Z2623,Z2623⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3862,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z803,(R (R Z5045 u114 114) u124 124),Z803,Z803⟩,⟨Z1893,(R Z5632 u114 114),Z1893,Z1893⟩,⟨Z2672,Z6484,Z2672,Z2672⟩⟩,⟨⟨Z288,Z4314,Z288,Z288⟩,⟨(R u54 Z1083 54),(R Z5300 u114 114),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z2070,(R Z5759 u124 124),Z2070,Z2070⟩,⟨(R u121 Z2951 121),Z6856,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z479,(R Z4650 u114 114),Z479,Z479⟩,⟨(R u28 Z1347 28),Z5423,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2252,(R (R Z5860 u114 114) u124 124),Z2252,Z2252⟩,⟨Z3337,Z7298,Z3337,Z3337⟩⟩,⟨⟨Z606,Z4852,Z606,Z606⟩,⟨(R u1 Z1672 1),(R (R Z5526 u100 100) u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2438,Z6154,Z2438,Z2438⟩,Z3620⟩⟩,⟨⟨⟨Z35,Z3994,Z35,Z35⟩,⟨(R u65 Z856 65),Z5205,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1928,(R (R Z5657 u100 100) u114 114),Z1928,Z1928⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6632,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u71 Z321 71),Z4382,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u88 (R u71 Z1165 71) 88),(R Z5334 u114 114),(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨(R u121 Z2119 121),Z5791,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3018,Z6915,Z3018,Z3018⟩⟩,⟨⟨Z515,Z4726,Z515,Z515⟩,⟨(R u28 Z1404 28),(R (R Z5448 u100 100) u114 114),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R Z2291 u124 124),Z5964,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3412,Z7603,Z3412,Z3412⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z4883 u114 114),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1756,(R Z5555 u117 117),Z1756,Z1756⟩,⟨(R (R Z2480 u46 46) u64 64),Z6232,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4082,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z952 84),Z5246,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1986 7),(R Z5686 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2840,Z6696,Z2840,Z2840⟩⟩,⟨⟨(R u71 Z364 71),Z4458,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u88 Z1223 88),(R Z5360 u100 100),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨Z2189,(R Z5821 u124 124),Z2189,Z2189⟩,⟨(R Z3069 u124 124),Z7143,(R Z3069 u124 124),(R Z3069 u124 124)⟩⟩,⟨⟨Z551,Z4792,Z551,Z551⟩,⟨(R Z1496 u94 94),Z5472,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2345,Z6032,Z2345,Z2345⟩,⟨Z3458,Z7792,Z3458,Z3458⟩⟩,⟨⟨(R Z701 u94 94),Z4952,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1814 u100 100),Z5578,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u57 Z2509 57),Z6316,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3738⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4250,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1034,(R Z5273 u117 117),Z1034,Z1034⟩,⟨(R u71 Z2022 71),(R Z5715 u124 124),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2877 u117 117),Z6760,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4570,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1271 121),(R Z5401 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2236,(R (R Z5839 u114 114) u117 117),Z2236,Z2236⟩,⟨Z3256,Z7257,Z3256,Z3256⟩⟩,⟨⟨Z576,(R Z4822 u117 117),Z576,Z576⟩,⟨Z1590,(R Z5498 u114 114),Z1590,Z1590⟩,⟨Z2403,Z6100,Z2403,Z2403⟩,⟨Z3570,Z7844,Z3570,Z3570⟩⟩,⟨⟨Z770,(R Z4989 u124 124),Z770,Z770⟩,⟨Z1832,(R Z5597 u100 100),Z1832,Z1832⟩,⟨Z2637,Z6400,Z2637,Z2637⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3875,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z807 u79 79),(R (R Z5052 u117 117) u124 124),(R Z807 u79 79),(R Z807 u79 79)⟩,⟨Z1898,(R (R Z5639 u114 114) u117 117),Z1898,Z1898⟩,⟨Z2680,Z6576,Z2680,Z2680⟩⟩,⟨⟨(R Z295 u69 69),Z4334,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u88 Z1114 88),(R Z5307 u117 117),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R Z2077 u100 100),(R Z5772 u124 124),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u121 Z2955 121),Z6861,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z484,(R Z4674 u114 114),Z484,Z484⟩,⟨Z1384,(R Z5427 u117 117),Z1384,Z1384⟩,⟨Z2256,(R (R Z5864 u117 117) u124 124),Z2256,Z2256⟩,⟨Z3355,Z7453,Z3355,Z3355⟩⟩,⟨⟨Z618,Z4859,Z618,Z618⟩,⟨(R u65 Z1695 65),(R Z5531 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2449 u79 79),Z6172,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4014,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z885 u20 20),Z5214,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1954,(R Z5665 u100 100),Z1954,Z1954⟩,⟨(R u62 (R u54 Z2786 54) 62),Z6648,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4405 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),Z5342,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2126 121),(R Z5800 u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3022 57),Z7005,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z522,(R Z4739 u100 100),Z522,Z522⟩,⟨(R u28 Z1413 28),Z5455,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2295,Z5980,Z2295,Z2295⟩,⟨Z3425,Z7627,Z3425,Z3425⟩⟩,⟨⟨Z657,Z4888,Z657,Z657⟩,⟨(R (R Z1762 u100 100) u114 114),Z5561,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2485,Z6248,Z2485,Z2485⟩,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4106 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1000 84),(R Z5250 u100 100),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u7 Z1993 7),(R (R Z5691 u100 100) u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2851,Z6712,Z2851,Z2851⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),(R Z4478 u100 100),(R u88 (R u71 Z368 71) 88),(R u88 (R u71 Z368 71) 88)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5369 u117 117),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2207,(R Z5825 u114 114),Z2207,Z2207⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7173,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z555,Z4800,Z555,Z555⟩,⟨Z1554,(R Z5477 u117 117),Z1554,Z1554⟩,⟨(R u126 Z2380 126),Z6044,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3488,Z7801,Z3488,Z3488⟩⟩,⟨⟨(R u7 Z707 7),(R Z4964 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1820,(R Z5583 u117 117),Z1820,Z1820⟩,⟨(R u121 Z2548 121),Z6336,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3752⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4266 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1047,Z5284,Z1047,Z1047⟩,⟨Z2041,(R Z5736 u124 124),Z2041,Z2041⟩,⟨Z2910,Z6785,Z2910,Z2910⟩⟩,⟨⟨Z440,Z4586,Z440,Z440⟩,⟨(R u121 Z1279 121),(R (R Z5406 u114 114) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2240,(R Z5847 u117 117),Z2240,Z2240⟩,⟨(R Z3260 u128 128),Z7262,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z585,Z4828,Z585,Z585⟩,⟨(R Z1602 u79 79),(R Z5503 u117 117),(R Z1602 u79 79),(R Z1602 u79 79)⟩,⟨Z2418,Z6112,Z2418,Z2418⟩,Z3589⟩,⟨⟨Z777,(R Z4999 u100 100),Z777,Z777⟩,⟨Z1836,Z5608,Z1836,Z1836⟩,⟨Z2658,Z6428,Z2658,Z2658⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3883,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z814 1),Z5195,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1919 u69 69),(R Z5643 u117 117),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u54 Z2720 54),Z6592,(R u54 Z2720 54),(R u54 Z2720 54)⟩⟩,⟨⟨(R u7 Z304 7),Z4350,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1143 7),Z5313,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2082 u100 100),(R (R Z5777 u114 114) u124 124),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u121 Z2959 121),Z6867,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z488,Z4698,Z488,Z488⟩,⟨(R Z1391 u92 92),(R Z5431 u100 100),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2260,(R Z5868 u124 124),Z2260,Z2260⟩,⟨Z3375,Z7483,Z3375,Z3375⟩⟩,⟨⟨Z625,(R Z4866 u124 124),Z625,Z625⟩,⟨(R u65 Z1704 65),Z5539,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2453 u79 79),Z6188,(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4030,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z915 u114 114),Z5219,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1968,(R (R Z5670 u100 100) u124 124),Z1968,Z1968⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6664,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4418,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u88 Z1212 88),(R Z5346 u114 114),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5807 u117 117),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3032 57),Z7031,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4749 u124 124),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1461,(R Z5460 u117 117),Z1461,Z1461⟩,⟨(R (R Z2319 u46 46) u61 61),Z6004,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3443,Z7682,Z3443,Z3443⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4893 u114 114),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1779,Z5565,Z1779,Z1779⟩,⟨Z2493,Z6272,Z2493,Z2493⟩,Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4190,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u88 (R u84 Z1009 84) 88),(R (R Z5254 u100 100) u117 117),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R u71 Z2007 71),(R (R (R Z5696 u100 100) u114 114) u124 124),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2859,Z6741,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z389 1),(R Z4502 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),(R Z5378 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2214,Z5831,Z2214,Z2214⟩,⟨(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),Z7197,(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128)⟩⟩,⟨⟨(R u28 Z560 28),(R Z4807 u114 114),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1568,Z5487,Z1568,Z1568⟩,⟨(R u126 Z2388 126),Z6056,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3501,Z7813,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z716 7),Z4971,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1824,(R Z5588 u100 100),Z1824,Z1824⟩,⟨Z2613,Z6352,Z2613,Z2613⟩,Z3758⟩⟩,⟨⟨⟨Z264,Z4282,Z264,Z264⟩,⟨Z1060,(R Z5288 u117 117),Z1060,Z1060⟩,⟨Z2048,(R (R Z5741 u114 114) u124 124),Z2048,Z2048⟩,⟨(R (R Z2925 u118 118) u128 128),Z6791,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨Z458,Z4602,Z458,Z458⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5412 u117 117),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2244,(R Z5852 u124 124),Z2244,Z2244⟩,⟨Z3318,Z7267,Z3318,Z3318⟩⟩,⟨⟨Z594,Z4837,Z594,Z594⟩,⟨Z1606,Z5507,Z1606,Z1606⟩,⟨Z2426,Z6134,Z2426,Z2426⟩,Z3595⟩,⟨⟨Z783,(R Z5015 u114 114),Z783,Z783⟩,⟨Z1842,(R Z5615 u124 124),Z1842,Z1842⟩,⟨Z2663,Z6444,Z2663,Z2663⟩,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3859,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z799,(R Z5042 u114 114),Z799,Z799⟩,⟨Z1879,Z5627,Z1879,Z1879⟩,⟨Z2668,Z6472,Z2668,Z2668⟩⟩,⟨⟨Z270,(R Z4306 u124 124),Z270,Z270⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z5296 u124 124),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨Z2058,Z5751,Z2058,Z2058⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6851,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z472,(R Z4634 u117 117),Z472,Z472⟩,⟨(R (R Z1340 u92 92) u94 94),Z5420,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2249,(R (R Z5857 u114 114) u117 117),Z2249,Z2249⟩,⟨Z3326,Z7287,Z3326,Z3326⟩⟩,⟨⟨Z599,(R (R Z4847 u100 100) u124 124),Z599,Z599⟩,⟨Z1659,(R Z5517 u117 117),Z1659,Z1659⟩,⟨Z2432,Z6148,Z2432,Z2432⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3982,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z840 65),Z5201,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1924,(R Z5650 u124 124),Z1924,Z1924⟩,⟨Z2738,Z6616,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z315 7),(R Z4362 u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u88 (R u71 Z1158 71) 88),(R Z5321 u114 114),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨(R u121 Z2112 121),(R Z5786 u124 124),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2964 121),Z6879,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z493,(R (R Z4714 u117 117) u124 124),Z493,Z493⟩,⟨(R u28 Z1398 28),(R Z5437 u114 114),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2275,Z5956,Z2275,Z2275⟩,⟨Z3386,Z7600,Z3386,Z3386⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z4876,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1726,Z5551,Z1726,Z1726⟩,⟨(R (R Z2475 u46 46) u64 64),Z6220,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4062,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z943,Z5240,Z943,Z943⟩,⟨Z1977,(R Z5682 u100 100),Z1977,Z1977⟩,⟨Z2836,Z6684,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z361 71),(R Z4446 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u88 (R u84 Z1220 84) 88),(R Z5356 u100 100),(R u88 (R u84 Z1220 84) 88),(R u88 (R u84 Z1220 84) 88)⟩,⟨Z2185,Z5818,Z2185,Z2185⟩,⟨(R u121 Z3058 121),Z7059,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z547,(R Z4787 u100 100),Z547,Z547⟩,⟨Z1487,(R Z5467 u114 114),Z1487,Z1487⟩,⟨Z2339,Z6024,Z2339,Z2339⟩,⟨Z3452,Z7778,Z3452,Z3452⟩⟩,⟨⟨Z685,(R Z4940 u100 100),Z685,Z685⟩,⟨Z1803,(R (R Z5575 u114 114) u124 124),Z1803,Z1803⟩,⟨(R Z2504 u128 128),Z6296,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3733⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4230 u114 114),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1025,Z5265,Z1025,Z1025⟩,⟨(R u71 Z2018 71),(R (R Z5704 u100 100) u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2874 u117 117),Z6756,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4558,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1265 121),Z5396,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2232,Z5836,Z2232,Z2232⟩,⟨(R (R Z3234 u61 61) u64 64),Z7224,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u28 Z566 28),Z4815,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1583,(R (R Z5495 u114 114) u117 117),Z1583,Z1583⟩,⟨Z2396,Z6084,Z2396,Z2396⟩,⟨Z3522,Z7828,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z725 7),(R Z4979 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1829,(R (R Z5594 u100 100) u117 117),Z1829,Z1829⟩,⟨Z2629,Z6384,Z2629,Z2629⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3863,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z804,(R Z5046 u114 114),Z804,Z804⟩,⟨Z1894,(R Z5634 u117 117),Z1894,Z1894⟩,⟨Z2674,Z6488,Z2674,Z2674⟩⟩,⟨⟨Z292,Z4318,Z292,Z292⟩,⟨(R (R Z1097 u24 24) u30 30),(R (R Z5301 u114 114) u124 124),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2071,(R Z5764 u117 117),Z2071,Z2071⟩,⟨(R u121 Z2952 121),Z6858,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z480,Z4662,Z480,Z480⟩,⟨(R u28 Z1349 28),Z5424,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2253,(R Z5861 u114 114),Z2253,Z2253⟩,⟨Z3351,Z7366,Z3351,Z3351⟩⟩,⟨⟨Z609,(R Z4853 u114 114),Z609,Z609⟩,⟨(R u65 Z1689 65),(R Z5527 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2439,Z6158,Z2439,Z2439⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3998,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z859,Z5207,Z859,Z859⟩,⟨(R u54 Z1934 54),(R (R Z5659 u100 100) u117 117),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6636,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u71 Z322 71),Z4386,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),(R Z5336 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2121 121),(R Z5792 u117 117),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3019 57),Z6923,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z517,(R Z4730 u124 124),Z517,Z517⟩,⟨(R u28 Z1406 28),(R (R Z5450 u100 100) u117 117),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R (R Z2292 u100 100) u124 124),Z5968,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3413,Z7614,Z3413,Z3413⟩⟩,⟨⟨Z652,(R Z4885 u117 117),Z652,Z652⟩,⟨(R (R Z1759 u100 100) u114 114),Z5558,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2481,Z6236,Z2481,Z2481⟩,Z3696⟩⟩,⟨⟨⟨Z88,Z4086,Z88,Z88⟩,⟨Z969,(R Z5247 u100 100),Z969,Z969⟩,⟨(R u7 Z1987 7),(R (R Z5687 u100 100) u114 114),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2842,Z6700,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z365 71),(R Z4462 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u88 Z1224 88),(R (R Z5361 u100 100) u124 124),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2194,Z5822,Z2194,Z2194⟩,⟨(R u28 Z3091 28),Z7145,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u28 Z552 28),(R Z4793 u114 114),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R Z1497 u94 94),Z5473,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2346,Z6034,Z2346,Z2346⟩,⟨Z3469,Z7796,Z3469,Z3469⟩⟩,⟨⟨(R Z702 u94 94),Z4953,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1815 u100 100),Z5580,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u57 Z2512 57),Z6324,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4254,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1038,(R Z5275 u124 124),Z1038,Z1038⟩,⟨(R u71 Z2023 71),Z5717,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2878,Z6761,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z427 65),(R Z4574 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1274 121),(R Z5403 u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2237,(R Z5840 u114 114),Z2237,Z2237⟩,⟨Z3257,Z7258,Z3257,Z3257⟩⟩,⟨⟨Z577,Z4823,Z577,Z577⟩,⟨Z1592,(R Z5499 u117 117),Z1592,Z1592⟩,⟨Z2404,Z6102,Z2404,Z2404⟩,Z3581⟩,⟨⟨Z771,Z4990,Z771,Z771⟩,⟨Z1833,(R Z5602 u114 114),Z1833,Z1833⟩,⟨Z2645,Z6404,Z2645,Z2645⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3880,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z808 u79 79),(R Z5053 u117 117),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1899,(R Z5640 u114 114),Z1899,Z1899⟩,⟨Z2683,Z6580,Z2683,Z2683⟩⟩,⟨⟨(R Z296 u69 69),Z4338,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5308 u117 117) u124 124),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R Z2078 u100 100),(R Z5774 u114 114),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z2956 121),Z6864,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z485,(R (R Z4678 u114 114) u117 117),Z485,Z485⟩,⟨(R Z1388 u92 92),Z5428,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2257,(R Z5865 u117 117),Z2257,Z2257⟩,⟨Z3357,Z7457,Z3357,Z3357⟩⟩,⟨⟨Z620,Z4861,Z620,Z620⟩,⟨(R u65 Z1698 65),Z5534,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2450 u79 79),Z6176,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4018,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z892 84),Z5215,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1957,(R (R Z5666 u100 100) u114 114),Z1957,Z1957⟩,⟨(R u62 (R u54 Z2787 54) 62),Z6652,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),(R Z4406 u117 117),(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨(R u71 Z1174 71),Z5343,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),(R Z5802 u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3029 57),Z7012,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z529,(R Z4745 u114 114),Z529,Z529⟩,⟨(R u28 (R Z1415 u20 20) 28),Z5456,(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨Z2310,Z5984,Z2310,Z2310⟩,⟨Z3427,Z7652,Z3427,Z3427⟩⟩,⟨⟨Z663,(R Z4889 u114 114),Z663,Z663⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5562 u117 117),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2487,Z6260,Z2487,Z2487⟩,Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4110,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z5251 u100 100),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u7 Z1995 7),(R (R Z5693 u100 100) u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2856,Z6731,Z2856,Z2856⟩⟩,⟨⟨(R u71 Z369 71),(R Z4486 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u88 Z1228 88),(R Z5371 u124 124),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2210,(R (R Z5826 u114 114) u124 124),Z2210,Z2210⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7193,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u28 Z556 28),(R Z4801 u100 100),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1557,(R Z5482 u114 114),Z1557,Z1557⟩,⟨(R u126 Z2382 126),Z6048,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3489,Z7804,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z710 7),Z4965,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1821,(R Z5584 u124 124),Z1821,Z1821⟩,⟨(R (R Z2556 u114 114) u117 117),Z6340,(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,Z3754⟩⟩,⟨⟨⟨Z247,Z4270,Z247,Z247⟩,⟨Z1049,Z5285,Z1049,Z1049⟩,⟨Z2042,(R Z5738 u114 114),Z2042,Z2042⟩,⟨(R u88 Z2911 88),Z6786,(R u88 Z2911 88),(R u88 Z2911 88)⟩⟩,⟨⟨Z452,Z4590,Z452,Z452⟩,⟨Z1288,(R Z5407 u114 114),Z1288,Z1288⟩,⟨Z2241,(R (R Z5848 u117 117) u124 124),Z2241,Z2241⟩,⟨(R Z3261 u128 128),Z7263,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z587,(R Z4832 u114 114),Z587,Z587⟩,⟨(R Z1603 u79 79),(R (R Z5504 u117 117) u124 124),(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨Z2420,Z6118,Z2420,Z2420⟩,Z3591⟩,⟨⟨Z779,(R (R Z5000 u100 100) u124 124),Z779,Z779⟩,⟨Z1837,Z5610,Z1837,Z1837⟩,⟨Z2660,Z6432,Z2660,Z2660⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3884,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z817 1),(R Z5196 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1920 u69 69) u117 117),Z5644,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u54 Z2722 54),Z6596,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4353 u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1145 7),Z5316,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,(R Z5778 u114 114),Z2083,Z2083⟩,⟨(R u121 Z2960 121),Z6874,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z489,(R Z4702 u124 124),Z489,Z489⟩,⟨(R Z1392 u92 92),Z5432,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2261,(R (R Z5869 u117 117) u124 124),Z2261,Z2261⟩,⟨Z3380,Z7531,Z3380,Z3380⟩⟩,⟨⟨Z631,Z4868,Z631,Z631⟩,⟨Z1706,Z5541,Z1706,Z1706⟩,⟨Z2454,Z6200,Z2454,Z2454⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4038,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z938 u20 20),Z5221,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1971 u118 118),(R Z5673 u100 100),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2825,Z6668,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z338 7),(R Z4422 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5347,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5810,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3033 57),Z7038,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z543,Z4770,Z543,Z543⟩,⟨(R (R Z1469 u30 30) u61 61),Z5461,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6008,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3445,Z7769,Z3445,Z3445⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4899 u117 117) u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1787,Z5571,Z1787,Z1787⟩,⟨Z2495,Z6276,Z2495,Z2495⟩,Z3718⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4194,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1012 84),(R Z5255 u100 100),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u71 Z2010 71),(R Z5699 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2860,Z6744,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4506 u100 100) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),(R Z5384 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2220,(R Z5832 u117 117),Z2220,Z2220⟩,⟨Z3211,Z7198,Z3211,Z3211⟩⟩,⟨⟨(R u28 Z562 28),(R Z4809 u117 117),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1574,(R Z5488 u114 114),Z1574,Z1574⟩,⟨(R u126 Z2390 126),Z6066,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3503,Z7817,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z719 7),(R Z4973 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1825,(R Z5589 u100 100),Z1825,Z1825⟩,⟨Z2616,Z6356,Z2616,Z2616⟩,Z3759⟩⟩,⟨⟨⟨Z265,(R Z4290 u114 114),Z265,Z265⟩,⟨(R Z1070 u69 69),(R Z5290 u124 124),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2052,Z5746,Z2052,Z2052⟩,⟨(R u57 Z2940 57),Z6809,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z459,Z4610,Z459,Z459⟩,⟨Z1322,(R (R Z5413 u117 117) u124 124),Z1322,Z1322⟩,⟨Z2245,(R (R Z5853 u114 114) u117 117),Z2245,Z2245⟩,⟨Z3319,Z7273,Z3319,Z3319⟩⟩,⟨⟨(R Z595 u92 92),(R Z4839 u100 100),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u28 Z1612 28),(R Z5508 u124 124),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2427,Z6136,Z2427,Z2427⟩,Z3596⟩,⟨⟨Z795,(R Z5017 u117 117),Z795,Z795⟩,⟨Z1843,Z5616,Z1843,Z1843⟩,⟨Z2664,Z6448,Z2664,Z2664⟩,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3860,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z800,(R (R Z5043 u114 114) u117 117),Z800,Z800⟩,⟨Z1885,(R Z5628 u117 117),Z1885,Z1885⟩,⟨Z2669,Z6476,Z2669,Z2669⟩⟩,⟨⟨Z271,Z4310,Z271,Z271⟩,⟨Z1076,(R Z5298 u114 114),Z1076,Z1076⟩,⟨Z2059,Z5754,Z2059,Z2059⟩,⟨(R u121 Z2949 121),Z6852,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z476,(R Z4642 u124 124),Z476,Z476⟩,⟨Z1341,Z5421,Z1341,Z1341⟩,⟨Z2250,(R (R (R Z5858 u114 114) u117 117) u124 124),Z2250,Z2250⟩,⟨Z3327,Z7288,Z3327,Z3327⟩⟩,⟨⟨Z602,(R Z4848 u100 100),Z602,Z602⟩,⟨(R u1 Z1663 1),(R Z5519 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2433,Z6150,Z2433,Z2433⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3986,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z843 65),(R Z5202 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1925,Z5651,Z1925,Z1925⟩,⟨(R Z2745 u61 61),Z6620,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z317 7),Z4366,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u88 (R u71 Z1161 71) 88),(R Z5323 u117 117),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨(R u121 Z2115 121),(R Z5788 u124 124),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6881,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z503,(R Z4718 u117 117),Z503,Z503⟩,⟨(R u28 Z1400 28),(R Z5439 u117 117),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2281,Z5958,Z2281,Z2281⟩,⟨Z3388,Z7601,Z3388,Z3388⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z4877 u114 114),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1735,Z5552,Z1735,Z1735⟩,⟨(R (R Z2477 u46 46) u64 64),Z6224,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4074 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z945 84),(R Z5241 u114 114),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1981 7),(R (R Z5683 u100 100) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2837,Z6688,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z362 71),Z4450,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u88 (R u84 Z1221 84) 88),(R (R Z5357 u100 100) u114 114),(R u88 (R u84 Z1221 84) 88),(R u88 (R u84 Z1221 84) 88)⟩,⟨Z2186,(R Z5819 u117 117),Z2186,Z2186⟩,⟨(R u121 Z3059 121),Z7073,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z548,Z4790,Z548,Z548⟩,⟨Z1490,(R Z5469 u117 117),Z1490,Z1490⟩,⟨Z2342,Z6028,Z2342,Z2342⟩,⟨Z3454,Z7787,Z3454,Z3454⟩⟩,⟨⟨Z689,(R Z4946 u114 114),Z689,Z689⟩,⟨Z1805,(R Z5576 u114 114),Z1805,Z1805⟩,⟨(R Z2505 u128 128),Z6300,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3735⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4242,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1027,Z5267,Z1027,Z1027⟩,⟨(R u71 Z2019 71),(R (R Z5705 u100 100) u124 124),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2875 u117 117),Z6757,(R Z2875 u117 117),(R Z2875 u117 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4562,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1268 121),(R Z5397 u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2233,(R Z5837 u124 124),Z2233,Z2233⟩,⟨Z3254,Z7225,Z3254,Z3254⟩⟩,⟨⟨Z573,Z4818,Z573,Z573⟩,⟨Z1586,(R Z5496 u114 114),Z1586,Z1586⟩,⟨Z2401,Z6092,Z2401,Z2401⟩,⟨Z3527,Z7830,Z3527,Z3527⟩⟩,⟨⟨Z758,(R Z4985 u114 114),Z758,Z758⟩,⟨Z1830,(R Z5595 u100 100),Z1830,Z1830⟩,⟨Z2632,Z6392,Z2632,Z2632⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3866,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z805 u79 79),(R Z5047 u117 117),(R Z805 u79 79),(R Z805 u79 79)⟩,⟨Z1895,(R Z5636 u124 124),Z1895,Z1895⟩,⟨Z2677,Z6492,Z2677,Z2677⟩⟩,⟨⟨Z293,(R Z4322 u100 100),Z293,Z293⟩,⟨(R u88 Z1103 88),(R Z5302 u114 114),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2072,(R Z5768 u114 114),Z2072,Z2072⟩,⟨(R u121 Z2953 121),Z6859,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z482,(R Z4666 u124 124),Z482,Z482⟩,⟨Z1355,(R Z5425 u114 114),Z1355,Z1355⟩,⟨Z2254,(R (R Z5862 u114 114) u124 124),Z2254,Z2254⟩,⟨Z3352,Z7380,Z3352,Z3352⟩⟩,⟨⟨Z612,Z4856,Z612,Z612⟩,⟨(R u65 Z1692 65),(R (R Z5528 u100 100) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2441,Z6160,Z2441,Z2441⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4002 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z864,Z5209,Z864,Z864⟩,⟨Z1937,(R Z5660 u100 100),Z1937,Z1937⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6640,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u71 Z328 71),Z4390,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1169 71),(R Z5340 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2123 121),(R Z5794 u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3020 57),Z6937,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z518,Z4736,Z518,Z518⟩,⟨(R u28 Z1407 28),(R Z5451 u100 100),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R Z2293 u100 100) u124 124),Z5972,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3422,Z7615,Z3422,Z3422⟩⟩,⟨⟨Z653,Z4886,Z653,Z653⟩,⟨(R Z1760 u100 100),Z5559,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2482,Z6240,Z2482,Z2482⟩,Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4098 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u88 (R u84 Z997 84) 88),(R Z5248 u100 100),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u7 Z1990 7),(R (R Z5689 u100 100) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2843,Z6704,Z2843,Z2843⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),Z4466,(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5362 u100 100),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2198,(R Z5823 u114 114),Z2198,Z2198⟩,⟨(R (R Z3092 u58 58) u64 64),Z7155,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z553,(R Z4795 u117 117),Z553,Z553⟩,⟨(R Z1498 u94 94),(R Z5475 u114 114),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2347,Z6036,Z2347,Z2347⟩,⟨Z3471,Z7798,Z3471,Z3471⟩⟩,⟨⟨(R Z703 u94 94),(R Z4960 u114 114),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1816 u100 100),(R Z5581 u117 117),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u57 Z2518 57),Z6328,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3741⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4258,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1044,(R Z5279 u114 114),Z1044,Z1044⟩,⟨Z2024,Z5725,Z2024,Z2024⟩,⟨(R u54 Z2879 54),Z6776,(R u54 Z2879 54),(R u54 Z2879 54)⟩⟩,⟨⟨(R u65 Z430 65),Z4578,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1276 121),(R (R Z5404 u114 114) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2238,(R (R Z5841 u114 114) u124 124),Z2238,Z2238⟩,⟨(R Z3258 u128 128),Z7260,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z579,Z4825,Z579,Z579⟩,⟨Z1594,Z5500,Z1594,Z1594⟩,⟨Z2407,Z6104,Z2407,Z2407⟩,Z3585⟩,⟨⟨Z774,(R Z4994 u100 100),Z774,Z774⟩,⟨Z1834,(R Z5604 u117 117),Z1834,Z1834⟩,⟨Z2646,Z6416,Z2646,Z2646⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z809 u79 79),(R Z5054 u124 124),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1902,(R (R Z5641 u114 114) u124 124),Z1902,Z1902⟩,⟨(R u84 Z2699 84),Z6584,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R Z297 u69 69),Z4342,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1129,(R Z5309 u117 117),Z1129,Z1129⟩,⟨(R Z2079 u100 100),(R (R Z5775 u114 114) u117 117),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u121 Z2957 121),Z6865,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z486,(R Z4682 u114 114),Z486,Z486⟩,⟨(R Z1389 u92 92),(R Z5429 u124 124),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2258,(R Z5866 u124 124),Z2258,Z2258⟩,⟨Z3372,Z7470,Z3372,Z3372⟩⟩,⟨⟨Z621,(R Z4862 u114 114),Z621,Z621⟩,⟨(R u65 Z1700 65),Z5537,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2451 u79 79),Z6180,(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4022,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z901 84),(R Z5216 u114 114),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1959,(R (R Z5668 u100 100) u117 117),Z1959,Z1959⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6656,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z334,(R Z4407 u117 117),Z334,Z334⟩,⟨(R u71 Z1175 71),Z5344,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2136,(R (R Z5803 u114 114) u117 117),Z2136,Z2136⟩,⟨(R u57 Z3030 57),Z7018,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z535,(R Z4747 u117 117),Z535,Z535⟩,⟨(R u28 (R Z1419 u20 20) 28),(R Z5458 u114 114),(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5996,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3428,Z7669,Z3428,Z3428⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4891 u114 114),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1765,Z5563,Z1765,Z1765⟩,⟨Z2489,Z6264,Z2489,Z2489⟩,Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4114 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z5252 u100 100) u114 114),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u7 Z1996 7),(R (R (R Z5694 u100 100) u114 114) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2857,Z6733,Z2857,Z2857⟩⟩,⟨⟨(R u88 (R u71 Z370 71) 88),(R (R Z4490 u100 100) u114 114),(R u88 (R u71 Z370 71) 88),(R u88 (R u71 Z370 71) 88)⟩,⟨(R u88 Z1232 88),Z5375,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2212,(R Z5828 u117 117),Z2212,Z2212⟩,⟨(R u126 Z3198 126),Z7194,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z557,Z4802,Z557,Z557⟩,⟨Z1560,Z5483,Z1560,Z1560⟩,⟨(R u126 Z2384 126),Z6050,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3498,Z7808,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z713 7),Z4966,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1822,Z5585,Z1822,Z1822⟩,⟨(R u54 Z2566 54),Z6344,(R u54 Z2566 54),(R u54 Z2566 54)⟩,Z3756⟩⟩,⟨⟨⟨Z259,Z4274,Z259,Z259⟩,⟨Z1051,(R Z5286 u114 114),Z1051,Z1051⟩,⟨Z2044,(R (R Z5739 u114 114) u117 117),Z2044,Z2044⟩,⟨(R u88 Z2914 88),Z6788,(R u88 Z2914 88),(R u88 Z2914 88)⟩⟩,⟨⟨Z453,Z4594,Z453,Z453⟩,⟨(R u28 Z1291 28),(R Z5408 u117 117),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2242,(R Z5849 u117 117),Z2242,Z2242⟩,⟨Z3263,Z7264,Z3263,Z3263⟩⟩,⟨⟨Z590,Z4833,Z590,Z590⟩,⟨(R Z1604 u79 79),(R Z5505 u117 117),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2423,Z6120,Z2423,Z2423⟩,Z3593⟩,⟨⟨Z780,Z5005,Z780,Z780⟩,⟨Z1838,(R Z5611 u114 114),Z1838,Z1838⟩,⟨Z2661,Z6436,Z2661,Z2661⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3885,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z823 1),Z5198,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z5647 u117 117),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u54 Z2723 54),Z6600,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4354 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1146 7),Z5318,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2086 57),(R Z5783 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2961 121),Z6876,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z490,Z4706,Z490,Z490⟩,⟨Z1393,Z5433,Z1393,Z1393⟩,⟨Z2262,(R Z5870 u117 117),Z2262,Z2262⟩,⟨Z3382,Z7535,Z3382,Z3382⟩⟩,⟨⟨Z635,Z4869,Z635,Z635⟩,⟨Z1712,(R Z5545 u114 114),Z1712,Z1712⟩,⟨Z2459,Z6208,Z2459,Z2459⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4042 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z940 u20 20),(R Z5231 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1974 u118 118),(R (R Z5674 u100 100) u114 114),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2826,Z6672,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z339 7),Z4430,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5348 u117 117),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2175,(R Z5811 u117 117),Z2175,Z2175⟩,⟨(R u121 Z3055 121),Z7046,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4778 u114 114),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5462 u124 124),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2321 u61 61),Z6012,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3447,Z7771,Z3447,Z3447⟩⟩,⟨⟨Z679,(R Z4900 u117 117),Z679,Z679⟩,⟨Z1788,(R Z5572 u114 114),Z1788,Z1788⟩,⟨Z2498,Z6284,Z2498,Z2498⟩,Z3719⟩⟩,⟨⟨⟨Z141,Z4214,Z141,Z141⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R Z5256 u100 100) u124 124),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u71 Z2012 71),(R (R Z5700 u100 100) u124 124),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2869,Z6748,Z2869,Z2869⟩⟩,⟨⟨(R u1 Z398 1),(R Z4510 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1248 57),(R Z5386 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2221,(R (R Z5833 u117 117) u124 124),Z2221,Z2221⟩,⟨Z3231,Z7200,Z3231,Z3231⟩⟩,⟨⟨(R u28 Z563 28),Z4812,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1577,(R Z5490 u117 117),Z1577,Z1577⟩,⟨(R u126 Z2391 126),Z6068,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3505,Z7823,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z720 7),(R Z4975 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1826,(R Z5591 u100 100),Z1826,Z1826⟩,⟨Z2619,Z6368,Z2619,Z2619⟩,Z3760⟩⟩,⟨⟨⟨Z267,Z4294,Z267,Z267⟩,⟨(R (R Z1072 u69 69) u117 117),Z5291,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z2053,(R Z5747 u117 117),Z2053,Z2053⟩,⟨(R u57 Z2941 57),Z6815,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z461,(R Z4614 u124 124),Z461,Z461⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5414 u117 117),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2246,(R Z5854 u114 114),Z2246,Z2246⟩,⟨Z3321,Z7274,Z3321,Z3321⟩⟩,⟨⟨(R Z596 u92 92),(R Z4840 u100 100),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R (R (R Z1630 u24 24) u30 30) u64 64),Z5511,(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R (R Z1630 u24 24) u30 30) u64 64)⟩,⟨Z2428,Z6138,Z2428,Z2428⟩,Z3609⟩,⟨⟨Z796,(R Z5019 u124 124),Z796,Z796⟩,⟨Z1871,Z5618,Z1871,Z1871⟩,⟨Z2665,Z6460,Z2665,Z2665⟩,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3861,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z802,(R Z5044 u114 114),Z802,Z802⟩,⟨Z1888,Z5631,Z1888,Z1888⟩,⟨Z2671,Z6480,Z2671,Z2671⟩⟩,⟨⟨Z287,Z4313,Z287,Z287⟩,⟨Z1082,(R (R Z5299 u114 114) u117 117),Z1082,Z1082⟩,⟨Z2064,(R Z5757 u117 117),Z2064,Z2064⟩,⟨(R u121 Z2950 121),Z6854,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z478,Z4646,Z478,Z478⟩,⟨(R u28 Z1346 28),Z5422,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2251,(R (R Z5859 u114 114) u117 117),Z2251,Z2251⟩,⟨Z3328,Z7291,Z3328,Z3328⟩⟩,⟨⟨Z603,Z4849,Z603,Z603⟩,⟨(R u1 Z1666 1),(R Z5524 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2435,Z6152,Z2435,Z2435⟩,Z3619⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3990,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z849 65),(R Z5204 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u54 Z1927 54),(R Z5652 u124 124),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u62 (R u54 Z2774 54) 62),Z6628,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨(R u71 Z319 71),Z4370,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u88 (R u71 Z1163 71) 88),Z5332,(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨(R u121 Z2117 121),Z5789,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6892,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z514,(R Z4722 u124 124),Z514,Z514⟩,⟨(R u28 Z1401 28),(R Z5441 u124 124),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R (R Z2289 u100 100) u124 124),Z5960,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3390,Z7602,Z3390,Z3390⟩⟩,⟨⟨(R Z650 u69 69),Z4882,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1743,(R Z5553 u114 114),Z1743,Z1743⟩,⟨(R Z2479 u64 64),Z6228,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4078,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z948 84),(R Z5243 u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1984 7),(R Z5684 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2839,Z6692,Z2839,Z2839⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R Z4454 u117 117),(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨(R u88 Z1222 88),(R Z5358 u100 100),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2187,Z5820,Z2187,Z2187⟩,⟨(R u121 Z3060 121),Z7140,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u28 Z549 28),Z4791,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R Z1495 u94 94),(R Z5471 u124 124),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2344,Z6030,Z2344,Z2344⟩,⟨Z3456,Z7791,Z3456,Z3456⟩⟩,⟨⟨Z691,(R Z4948 u117 117),Z691,Z691⟩,⟨(R Z1813 u100 100),(R Z5577 u117 117),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2506 u128 128),Z6304,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3737⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4246 u124 124),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1032,(R Z5271 u114 114),Z1032,Z1032⟩,⟨(R u71 Z2021 71),(R Z5706 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2876,Z6759,Z2876,Z2876⟩⟩,⟨⟨(R u65 Z422 65),(R Z4566 u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1270 121),(R Z5399 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2234,(R Z5838 u114 114),Z2234,Z2234⟩,⟨Z3255,Z7226,Z3255,Z3255⟩⟩,⟨⟨Z574,Z4819,Z574,Z574⟩,⟨Z1588,(R (R Z5497 u114 114) u124 124),Z1588,Z1588⟩,⟨Z2402,Z6096,Z2402,Z2402⟩,⟨Z3563,Z7843,Z3563,Z3563⟩⟩,⟨⟨Z759,(R Z4987 u117 117),Z759,Z759⟩,⟨Z1831,(R (R Z5596 u100 100) u124 124),Z1831,Z1831⟩,⟨Z2634,Z6396,Z2634,Z2634⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3868,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z806 u79 79),(R Z5051 u117 117),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1897,(R Z5638 u114 114),Z1897,Z1897⟩,⟨Z2678,Z6572,Z2678,Z2678⟩⟩,⟨⟨(R Z294 u69 69),Z4330,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u88 Z1105 88),(R Z5303 u117 117),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2076,(R Z5770 u117 117),Z2076,Z2076⟩,⟨(R u121 Z2954 121),Z6860,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z483,Z4670,Z483,Z483⟩,⟨Z1358,Z5426,Z1358,Z1358⟩,⟨Z2255,(R Z5863 u117 117),Z2255,Z2255⟩,⟨Z3353,Z7392,Z3353,Z3353⟩⟩,⟨⟨Z615,(R Z4857 u124 124),Z615,Z615⟩,⟨(R u65 Z1694 65),(R Z5529 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2444,Z6168,Z2444,Z2444⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4010,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z882,Z5211,Z882,Z882⟩,⟨Z1951,(R Z5663 u100 100),Z1951,Z1951⟩,⟨(R u62 (R u54 Z2783 54) 62),Z6644,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4402,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1171 71),Z5341,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2125 121),Z5795,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3021 57),Z7001,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z519,Z4738,Z519,Z519⟩,⟨(R u28 Z1410 28),(R (R Z5452 u100 100) u124 124),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R (R Z2294 u100 100) u124 124),Z5976,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3424,Z7626,Z3424,Z3424⟩⟩,⟨⟨Z654,(R Z4887 u124 124),Z654,Z654⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5560 u114 114),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2484,Z6244,Z2484,Z2484⟩,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4102,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z999 84),(R Z5249 u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1992 7),(R Z5690 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2850,Z6708,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z367 71),(R Z4474 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5367 u114 114),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2204,(R (R Z5824 u114 114) u117 117),Z2204,Z2204⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7167,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u28 Z554 28),Z4799,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1553,Z5476,Z1553,Z1553⟩,⟨(R u126 Z2377 126),Z6040,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3472,Z7799,Z3472,Z3472⟩⟩,⟨⟨(R Z704 u94 94),(R Z4962 u117 117),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1819,(R (R Z5582 u117 117) u124 124),Z1819,Z1819⟩,⟨(R u121 Z2547 121),Z6332,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3750⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4262,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1046,(R Z5281 u117 117),Z1046,Z1046⟩,⟨Z2030,Z5731,Z2030,Z2030⟩,⟨Z2884,Z6784,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z431 65),(R Z4582 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1277 121),(R Z5405 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2239,(R Z5845 u124 124),Z2239,Z2239⟩,⟨(R Z3259 u128 128),Z7261,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z581,(R Z4826 u100 100),Z581,Z581⟩,⟨(R Z1600 u79 79),Z5502,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨Z2413,Z6108,Z2413,Z2413⟩,Z3586⟩,⟨⟨Z776,(R (R Z4996 u100 100) u114 114),Z776,Z776⟩,⟨Z1835,(R Z5606 u124 124),Z1835,Z1835⟩,⟨Z2649,Z6424,Z2649,Z2649⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3882,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z811,Z5193,Z811,Z811⟩,⟨(R Z1918 u117 117),(R Z5642 u114 114),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R (R (R Z2713 u100 100) u114 114) u124 124),Z6588,(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R (R Z2713 u100 100) u114 114) u124 124)⟩⟩,⟨⟨(R Z298 u69 69),(R Z4346 u114 114),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u7 Z1141 7),(R Z5310 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2081 u100 100),(R Z5776 u114 114),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z2958 121),Z6866,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z487,(R (R Z4686 u114 114) u124 124),Z487,Z487⟩,⟨(R Z1390 u92 92),Z5430,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2259,Z5867,Z2259,Z2259⟩,⟨Z3373,Z7471,Z3373,Z3373⟩⟩,⟨⟨Z623,(R Z4864 u117 117),Z623,Z623⟩,⟨(R u65 Z1701 65),(R Z5538 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2452 u79 79),Z6184,(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4026 u114 114),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z904 84),(R Z5218 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1963,(R Z5669 u100 100),Z1963,Z1963⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6660,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4414 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u88 (R u84 Z1209 84) 88),Z5345,(R u88 (R u84 Z1209 84) 88),(R u88 (R u84 Z1209 84) 88)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5804 u114 114),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3031 57),Z7024,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z540 u79 79),Z4748,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1447,Z5459,Z1447,Z1447⟩,⟨(R (R Z2318 u46 46) u61 61),Z6000,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3441,Z7670,Z3441,Z3441⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4892 u114 114) u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1773,(R Z5564 u124 124),Z1773,Z1773⟩,⟨Z2491,Z6268,Z2491,Z2491⟩,Z3715⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4118,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u88 (R u84 Z1008 84) 88),(R Z5253 u100 100),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R u7 Z1997 7),(R (R Z5695 u100 100) u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2858,Z6740,Z2858,Z2858⟩⟩,⟨⟨Z387,(R Z4494 u100 100),Z387,Z387⟩,⟨Z1235,(R Z5376 u114 114),Z1235,Z1235⟩,⟨Z2213,Z5829,Z2213,Z2213⟩,⟨(R u126 Z3205 126),Z7195,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u28 Z558 28),Z4805,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1566,(R Z5484 u117 117),Z1566,Z1566⟩,⟨(R u126 Z2386 126),Z6052,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3500,Z7810,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z714 7),(R Z4967 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1823,(R Z5586 u124 124),Z1823,Z1823⟩,⟨(R Z2584 u58 58),Z6348,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3757⟩⟩,⟨⟨⟨Z261,Z4278,Z261,Z261⟩,⟨Z1054,Z5287,Z1054,Z1054⟩,⟨Z2047,(R Z5740 u114 114),Z2047,Z2047⟩,⟨(R u88 Z2923 88),Z6789,(R u88 Z2923 88),(R u88 Z2923 88)⟩⟩,⟨⟨Z456,(R Z4598 u114 114),Z456,Z456⟩,⟨(R u28 Z1302 28),Z5411,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2243,(R Z5850 u124 124),Z2243,Z2243⟩,⟨Z3317,Z7265,Z3317,Z3317⟩⟩,⟨⟨(R Z593 u92 92),(R Z4834 u117 117),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R Z1605 u79 79),(R Z5506 u124 124),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2425,Z6124,Z2425,Z2425⟩,Z3594⟩,⟨⟨Z782,Z5007,Z782,Z782⟩,⟨Z1839,(R Z5613 u117 117),Z1839,Z1839⟩,⟨Z2662,Z6440,Z2662,Z2662⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3886,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z825 1),Z5199,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1922 u69 69) u117 117),(R (R Z5648 u117 117) u124 124),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u54 Z2729 54),Z6604,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4355 u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1148 7),Z5319,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2089 57),(R (R Z5784 u117 117) u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2962 121),Z6877,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z491,Z4707,Z491,Z491⟩,⟨(R u28 Z1395 28),Z5435,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2269,(R (R Z5871 u117 117) u124 124),Z2269,Z2269⟩,⟨Z3384,Z7597,Z3384,Z3384⟩⟩,⟨⟨Z644,(R Z4874 u124 124),Z644,Z644⟩,⟨Z1723,(R Z5547 u117 117),Z1723,Z1723⟩,⟨Z2463,Z6212,Z2463,Z2463⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4046,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z941 u20 20),(R Z5235 u100 100),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1975 u118 118),(R (R Z5678 u100 100) u124 124),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2827,Z6676,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z341 7),Z4434,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u88 Z1217 88),(R Z5353 u100 100),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2177,(R (R Z5812 u117 117) u124 124),Z2177,Z2177⟩,⟨(R u121 Z3056 121),Z7049,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4780 u117 117),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5463,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2325,Z6016,Z2325,Z2325⟩,⟨Z3449,Z7772,Z3449,Z3449⟩⟩,⟨⟨Z680,(R Z4901 u124 124),Z680,Z680⟩,⟨Z1790,(R (R Z5573 u114 114) u117 117),Z1790,Z1790⟩,⟨(R Z2501 u128 128),Z6288,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3721⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4218,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z5262 u114 114),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u71 Z2013 71),(R (R Z5702 u100 100) u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2872 u117 117),Z6749,(R Z2872 u117 117),(R Z2872 u117 117)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4546 u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1253 57),(R Z5391 u114 114),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2222,(R Z5834 u117 117),Z2222,Z2222⟩,⟨(R (R Z3232 u61 61) u64 64),Z7201,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z564,Z4813,Z564,Z564⟩,⟨Z1579,(R Z5492 u124 124),Z1579,Z1579⟩,⟨(R u126 Z2393 126),Z6076,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3519,Z7825,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z722 7),Z4976,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1827,(R (R Z5592 u100 100) u114 114),Z1827,Z1827⟩,⟨Z2620,Z6376,Z2620,Z2620⟩,Z3762⟩⟩,⟨⟨⟨Z268,(R Z4298 u117 117),Z268,Z268⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z5292 u114 114),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨Z2054,(R (R Z5748 u117 117) u124 124),Z2054,Z2054⟩,⟨(R u57 Z2945 57),Z6848,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z462,Z4618,Z462,Z462⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5415 u124 124),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2247,(R (R Z5855 u114 114) u124 124),Z2247,Z2247⟩,⟨Z3322,Z7275,Z3322,Z3322⟩⟩,⟨⟨(R Z597 u92 92),(R Z4842 u100 100),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u88 Z1640 88),Z5513,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨Z2429,Z6142,Z2429,Z2429⟩,Z3610⟩,⟨⟨Z797,(R Z5032 u117 117),Z797,Z797⟩,⟨Z1873,(R Z5619 u114 114),Z1873,Z1873⟩,⟨Z2666,Z6464,Z2666,Z2666⟩,Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34627 ok34627)
