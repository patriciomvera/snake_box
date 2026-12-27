import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s24316 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 9150422830154240180278) (lf 155659) (lf 155659)) (node (lf 96768634470540) (lf 8781397857995132813332) (lf 96768634470540) (lf 96768634470540)) (lf 6376087627) (lf 3457353)) (node (node (lf 11879587985) (lf 131956428636256) (lf 11879587985) (lf 11879587985)) (node (lf 3691307031) (lf 118759067353124) (lf 3691307031) (lf 3691307031)) (lf 55531981545509) (lf 12080021515)) (node (node (lf 85232590831888008332066826) (lf 8855446079352376918102) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14362984647) (lf 1044949475913236548) (lf 14362984647) (lf 14362984647)) (lf 132507192090831) (lf 102265050841116)) (node (node (lf 2885984291) (lf 972891877848776712) (lf 2885984291) (lf 2885984291)) (lf 7583965201) (lf 3219847) (lf 9150539916047970631720))) (node (node (node (lf 1122313) (lf 8043735279319965663286) (lf 1122313) (lf 1122313)) (node (lf 11879702699) (lf 972874286601994262) (lf 11879702699) (lf 11879702699)) (lf 794701) (lf 3514795)) (node (node (lf 12147957909) (lf 8486457149184428113996) (lf 12147957909) (lf 12147957909)) (node (lf 3557105689) (lf 972874287675736102) (lf 3557105689) (lf 3557105689)) (lf 131407277777095) (lf 7822122132363240767512)) (node (node (lf 88521223397517) (lf 5460866824533992112136) (lf 88521223397517) (lf 88521223397517)) (node (lf 129207314784459) (lf 127557846040656) (lf 129207314784459) (lf 129207314784459)) (lf 132507192074449) (lf 8412634117704157593628)) (node (node (lf 127005875314855) (lf 7305577262904345001996) (lf 127005875314855) (lf 127005875314855)) (lf 6107619411) (lf 3162391) (lf 125355869110316))) (node (node (node (lf 13758603405) (lf 117661435084876) (lf 13758603405) (lf 13758603405)) (node (lf 97318524526761) (lf 7674701303260138422298) (lf 97318524526761) (lf 97318524526761)) (lf 123710025162959) (lf 3285391)) (node (node (lf 118209782161559) (lf 8855446073854818779212) (lf 118209782161559) (lf 118209782161559)) (node (lf 104466155389082) (lf 1044931881982099498) (lf 104466155389082) (lf 104466155389082)) (lf 132506789404841) (lf 125354526933016)) (node (node (lf 4228112407) (lf 7010483398720960593928) (lf 4228112407) (lf 4228112407)) (lf 114362968260748) (lf 1859763) (lf 8412724189696705167388)) (node (node (lf 3288670217) (lf 7453205258689818394636) (lf 3288670217) (lf 3288670217)) (lf 12618104419007622332438) (lf 3260711) (lf 100067638165556))) (node (node (node (lf 1695919) (lf 119861129461846) (lf 1695919) (lf 1695919)) (node (lf 12550840499) (lf 8781541979780278698016) (lf 12550840499) (lf 12550840499)) (lf 123710025179297) (lf 3449251)) (node (node (lf 2214797321) (lf 9150566961834990714964) (lf 2214797321) (lf 2214797321)) (node (lf 5033746499) (lf 7305793463174249873470) (lf 5033746499) (lf 5033746499)) (lf 1630361895557480490) (lf 7822176177757792567324)) (node (node (lf 87046200935750735069642768) (lf 7305658325498614562824) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 14966989007) (lf 16577650871) (lf 116559507521576)) (node (node (lf 102816082665643) (lf 7674755338759085572108) (lf 102816082665643) (lf 102816082665643)) (lf 123709622509781) (lf 3359035) (lf 7822338320538517733428)))) (node (node (node (node (lf 548899) (lf 119858981978166) (lf 548899) (lf 548899)) (node (lf 11812577420) (lf 8781587009179482718228) (lf 11812577420) (lf 11812577420)) (lf 122610245066907) (lf 3391829)) (node (node (lf 1543675923) (lf 131956697071716) (lf 1543675923) (lf 1543675923)) (node (lf 855784546461073558) (lf 127556100014116) (lf 855784546461073558) (lf 855784546461073558)) (lf 128108474425541) (lf 14227767303)) (node (node (lf 120409073885339) (lf 8486511200076538052698) (lf 120409073885339) (lf 120409073885339)) (node (lf 126458200178887) (lf 1071975471724216388) (lf 126458200178887) (lf 126458200178887)) (lf 131407411994799) (lf 116558702215196)) (node (node (lf 55528894308389) (lf 127557845450760) (lf 55528894308389) (lf 55528894308389)) (lf 132506252353741) (lf 3178761) (lf 8855446054063609479208))) (node (node (node (lf 92919001391241) (lf 8265123229802647207990) (lf 92919001391241) (lf 92919001391241)) (node (lf 11745452199) (lf 7674728322658879438870) (lf 11745452199) (lf 11745452199)) (lf 630813) (lf 3457381)) (node (node (lf 14295474325) (lf 8043744298613848326220) (lf 14295474325) (lf 14295474325)) (node (lf 1405152774043533336) (lf 7305793449980110340134) (lf 1405152774043533336) (lf 1405152774043533336)) (lf 131407143297191) (lf 7895963151853741735960)) (node (node (lf 87971467575444) (lf 6493884492663606050824) (lf 87971467575444) (lf 87971467575444)) (node (lf 1053962173398221003) (lf 127558248759390) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 16175145169) (lf 9150503880653881835548)) (node (node (lf 1035927981531660455) (lf 8191020978444014092300) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 1744981) (lf 3293463) (lf 8265060173910305767468))) (node (node (node (lf 647185) (lf 126457528238156) (lf 647185) (lf 647185)) (node (lf 132503030833297) (lf 999917874867585050) (lf 132503030833297) (lf 132503030833297)) (lf 1008928926708973774) (lf 3441009)) (node (node (lf 117659959230615) (lf 8855491109851092566092) (lf 117659959230615) (lf 117659959230615)) (node (lf 4228341791) (lf 972891880130478122) (lf 4228341791) (lf 4228341791)) (lf 136904835899561) (lf 136349643374616)) (node (node (lf 10805829783) (lf 972865489569316872) (lf 10805829783) (lf 10805829783)) (lf 5436465227) (lf 8121147495) (lf 6715389554328785485864)) (node (node (lf 128104984289417) (lf 7010528436916257636364) (lf 128104984289417) (lf 128104984289417)) (lf 122610110881943) (lf 3195179) (lf 7822257255745224917044))) (node (node (node (lf 2214731785) (lf 128657222615126) (lf 2214731785) (lf 2214731785)) (node (lf 3557187621) (lf 127557845647392) (lf 3557187621) (lf 3557187621)) (lf 15101272273) (lf 3416479)) (node (node (lf 119307817394327) (lf 8855446078252865290324) (lf 119307817394327) (lf 119307817394327)) (node (lf 6778626117) (lf 7674737351848366751806) (lf 6778626117) (lf 6778626117)) (lf 130857656139946) (lf 6715425576528734748700)) (node (node (lf 88521357631641) (lf 1044926382142177288) (lf 88521357631641) (lf 88521357631641)) (lf 16040714443) (lf 16712016089) (lf 125355600674856)) (node (node (lf 102266259734699) (lf 8191291194421656813580) (lf 102266259734699) (lf 102266259734699)) (lf 136903762043033) (lf 3522875) (lf 8043735278220454035508)))) (node (node (node (node (lf 1220749) (lf 128655075131446) (lf 1220749) (lf 1220749)) (node (lf 4228259887) (lf 1071984264596013076) (lf 4228259887) (lf 4228259887)) (lf 122060489244826) (lf 3424599)) (node (node (lf 29139004497941) (lf 136354877866086) (lf 29139004497941) (lf 29139004497941)) (node (lf 1107989974220062870) (lf 1071965570347876388) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 15571132612) (lf 15033171975)) (node (node (lf 119859250954395) (lf 9150639022727563657306) (lf 119859250954395) (lf 119859250954395)) (node (lf 5436383241) (lf 1044949476047454278) (lf 5436383241) (lf 5436383241)) (lf 1080995317913600174) (lf 125354795368476)) (node (node (lf 56628540153895) (lf 5682263784414951669772) (lf 56628540153895) (lf 56628540153895)) (lf 1080987069898670284) (lf 3178765) (lf 100067101294636))) (node (node (node (lf 352267) (lf 116560715481146) (lf 352267) (lf 352267)) (node (lf 16040452263) (lf 972891878788300822) (lf 16040452263) (lf 16040452263)) (lf 53332690034719) (lf 3408231)) (node (node (lf 1237015) (lf 8265123241897275113548) (lf 1237015) (lf 1237015)) (node (lf 1414164371814629418) (lf 972886382303821862) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 8781695141208057757862) (lf 100065759117336)) (node (node (lf 1302559) (lf 6124994647185017716744) (lf 1302559) (lf 1302559)) (lf 44535388921925) (lf 974947) (lf 8486457122796149047324)) (node (node (lf 2751782949) (lf 5903651734897633214476) (lf 2751782949) (lf 2751782949)) (lf 118761551708356) (lf 3178785) (lf 8634031084182186917932))) (node (node (node (lf 647199) (lf 117661971955796) (lf 647199) (lf 647199)) (node (lf 1080961229026328720) (lf 7010528447911373914144) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 1008928926440472734) (lf 3391859)) (node (node (lf 13745439023113) (lf 8265105231896812109908) (lf 13745439023113) (lf 13745439023113)) (node (lf 860289795624386718) (lf 972881984928333872) (lf 860289795624386718) (lf 860289795624386718)) (lf 1117020816129425576) (lf 8043735262827291246616)) (node (node (lf 12819095707) (lf 792708304429416456) (lf 12819095707) (lf 12819095707)) (lf 5302214727) (lf 974935) (lf 8633850937998068514856)) (node (node (lf 1044931881915957384) (lf 8191120057635816423436) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 118211661586583) (lf 3178801) (lf 117659824472116))) (node (node (node (lf 5436088337) (lf 125358956118106) (lf 5436088337) (lf 5436088337)) (node (lf 1482930) (lf 936839987327189028) (lf 1482930) (lf 1482930)) (lf 1859683) (lf 3441023)) (node (node (lf 119307817394313) (lf 8634112170965712289876) (lf 119307817394313) (lf 119307817394313)) (node (lf 14295867589) (lf 1044949475510583358) (lf 14295867589) (lf 14295867589)) (lf 62129856929895) (lf 8264952078723155656732)) (node (node (lf 123705863938193) (lf 7231979435594699227144) (lf 123705863938193) (lf 123705863938193)) (lf 8781650092566125297862) (lf 210014640652350) (lf 136350717116456)) (node (node (lf 128655344124075) (lf 1044957168736649228) (lf 128655344124075) (lf 128655344124075)) (lf 136904298930329) (lf 3350935) (lf 9150539922645040398388)))) (node (node (node (node (lf 73735) (lf 7896125297933001785398) (lf 73735) (lf 73735)) (node (lf 7449468971) (lf 127553415446550) (lf 7449468971) (lf 7449468971)) (lf 745557) (lf 3277151)) (node (node (lf 10182981046451145187346) (lf 7896161338824648720460) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 8120623157) (lf 130856380121124) (lf 8120623157) (lf 8120623157)) (lf 13208400242012121219110) (lf 16107044875)) (node (node (lf 18143888236557) (lf 9150666047623862812768) (lf 18143888236557) (lf 18143888236557)) (node (lf 99740291179273090748661770) (lf 1044957172628963398) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 62129856716849) (lf 136349911810076)) (node (node (lf 88859811120685952419553286) (lf 6272559594774731063308) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 1080987069898653840) (lf 3260687) (lf 116559775957036))) (node (node (node (lf 95118293082253) (lf 126456320278586) (lf 95118293082253) (lf 95118293082253)) (node (lf 11215841098488869093392) (lf 972870988335497242) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 105784551419033653416149022) (lf 3391851)) (node (node (lf 84023517438318590189256710) (lf 9150566957436944203852) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015911211163) (lf 127557845696550) (lf 105015911211163) (lf 105015911211163)) (lf 132506789404901) (lf 116558433779736)) (node (node (lf 6375612447) (lf 7305586267904576503816) (lf 6375612447) (lf 6375612447)) (lf 114912724082885) (lf 2023651) (lf 8486484144393913319452)) (node (node (lf 2751782921) (lf 7010456379322219577356) (lf 2751782921) (lf 2751782921)) (lf 1761367) (lf 3195173) (lf 8486511174787770613804))) (node (node (node (lf 1433745) (lf 126458065109076) (lf 1433745) (lf 1433745)) (node (lf 3691421747) (lf 7305793446681575456800) (lf 3691421747) (lf 3691421747)) (lf 53332689952801) (lf 3252619)) (node (node (lf 1677910025) (lf 8265123246295321624660) (lf 1677910025) (lf 1677910025)) (node (lf 105015575691422) (lf 8781587024572645507120) (lf 105015575691422) (lf 105015575691422)) (lf 61030076604459) (lf 8265123213309972791320)) (node (node (lf 14966841503) (lf 127552475922440) (lf 14966841503) (lf 14966841503)) (lf 7449731143) (lf 16712130775) (lf 100066832859176)) (node (node (lf 58827831877675) (lf 7453340366678639755276) (lf 58827831877675) (lf 58827831877675)) (lf 9076798002144061571222) (lf 3391797) (lf 126455917625396))) (node (node (node (lf 14026940557) (lf 136354072559706) (lf 14026940557) (lf 14026940557)) (node (lf 1499191) (lf 118758664650788) (lf 1499191) (lf 1499191)) (lf 15504023779) (lf 756688302966505483)) (node (node (lf 972865490711134344) (lf 9150666041026793046100) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1630279) (lf 1071984267414585406) (lf 1630279) (lf 1630279)) (lf 7584210991) (lf 7527091322972686172188)) (node (node (lf 1008894837821505680) (lf 972885280778911752) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 6510223437) (lf 2040033) (lf 7896161319033439420456)) (node (node (lf 24741897609229) (lf 1044923084412551188) (lf 24741897609229) (lf 24741897609229)) (lf 1117015867454570648) (lf 3260743) (lf 8486511179185817124916))))) (node (node (node (node (node (lf 286731) (lf 112162400469046) (lf 286731) (lf 286731)) (node (lf 11812577450) (lf 7010528441314304147476) (lf 11812577450) (lf 11812577450)) (lf 6376087579) (lf 3195211)) (node (node (lf 14027071633) (lf 136354475212896) (lf 14027071633) (lf 14027071633)) (node (lf 34638307581975) (lf 999895880608120868) (lf 34638307581975) (lf 34638307581975)) (lf 195719848542276) (lf 12214255627)) (node (node (lf 85232590957989897410068490) (lf 9150593984532266614870) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15436726471) (lf 8781587035567761784900) (lf 15436726471) (lf 15436726471)) (lf 132507192090799) (lf 7822257242551085383708)) (node (node (lf 2886000675) (lf 1044949471886704648) (lf 2886000675) (lf 2886000675)) (lf 101553901350691461298487312) (lf 3252619) (lf 8265123222106065813544))) (node (node (node (lf 2751668233) (lf 8265096208204882935862) (lf 2751668233) (lf 2751668233)) (node (lf 11879702695) (lf 972881983183503382) (lf 11879702695) (lf 11879702695)) (lf 794653) (lf 3375461)) (node (node (lf 14295441557) (lf 8634031101774372962380) (lf 14295441557) (lf 14295441557)) (node (lf 8120606761) (lf 1044931881713664038) (lf 8120606761) (lf 8120606761)) (lf 131407277777063) (lf 8043483061248158040088)) (node (node (lf 86322065875085) (lf 5682227753418909384712) (lf 86322065875085) (lf 86322065875085)) (node (lf 129207314800843) (lf 1071975472529522768) (lf 129207314800843) (lf 129207314800843)) (lf 16175194321) (lf 8486421093999130017820)) (node (node (lf 100067236446375) (lf 7453151215494289850380) (lf 100067236446375) (lf 100067236446375)) (lf 14430150867) (lf 3211543) (lf 126455380754476))) (node (node (node (lf 13758734477) (lf 119860458373196) (lf 13758734477) (lf 13758734477)) (node (lf 132503030849709) (lf 972881983451938842) (lf 132503030849709) (lf 132503030849709)) (lf 123710025162911) (lf 3342703)) (node (node (lf 118209782210711) (lf 9150593979034708475980) (lf 118209782210711) (lf 118209782210711)) (node (lf 102816283967642) (lf 972881984525680682) (lf 102816283967642) (lf 102816283967642)) (lf 136904835915945) (lf 126454038577176)) (node (node (lf 6375596055) (lf 7231844327605877866504) (lf 6375596055) (lf 6375596055)) (lf 112713499443340) (lf 1728691) (lf 8486511165991677591580)) (node (node (lf 97318121824393) (lf 8781370831999322030092) (lf 97318121824393) (lf 97318121824393)) (lf 12618104422856248573974) (lf 3309863) (lf 7896026217641687826484))) (node (node (node (lf 113261375897744) (lf 123159664394326) (lf 113261375897744) (lf 113261375897744)) (node (lf 12550856883) (lf 972891879459389472) (lf 12550856883) (lf 12550856883)) (lf 15101321425) (lf 3473785)) (node (node (lf 88520954929301) (lf 8412724220483030745172) (lf 88520954929301) (lf 88520954929301)) (node (lf 6644359235) (lf 7674728344649111994430) (lf 6644359235) (lf 6644359235)) (lf 131407411765419) (lf 8043537106642709839900)) (node (node (lf 10625756950164884652056) (lf 7674593206973476683784) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 16040730831) (lf 2039929) (lf 117659019165736)) (node (node (lf 129204361732267) (lf 8191264172823892541452) (lf 129204361732267) (lf 129204361732267)) (lf 136903762043093) (lf 3391803) (lf 8043699249423435006004)))) (node (node (node (node (lf 1155209) (lf 123157516910646) (lf 1155209) (lf 1155209)) (node (lf 1433647) (lf 999917874464931860) (lf 1433647) (lf 1433647)) (lf 122610245001371) (lf 3490133)) (node (node (lf 1812111379) (lf 136354743648356) (lf 1812111379) (lf 1812111379)) (node (lf 1107989974220161190) (lf 118760409694244) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 127558718603460) (lf 14227767307)) (node (node (lf 120409073901723) (lf 8855446081551400173658) (lf 120409073901723) (lf 120409073901723)) (node (lf 5436399685) (lf 1044957172494745668) (lf 5436399685) (lf 5436399685)) (lf 1080995317913796814) (lf 117658213859356)) (node (node (lf 55528894341157) (lf 1071975467697684488) (lf 55528894341157) (lf 55528894341157)) (lf 123709085556881) (lf 3227913) (lf 9150593959243499175976))) (node (node (node (lf 92369178460297) (lf 8412724203990356328502) (lf 92369178460297) (lf 92369178460297)) (node (lf 12819226795) (lf 7674737329858134196246) (lf 12819226795) (lf 12819226795)) (lf 1826911) (lf 3506533)) (node (node (lf 117110136348821) (lf 8265105227498765598796) (lf 117110136348821) (lf 117110136348821)) (node (lf 1405189058061467672) (lf 7674728331454972461094) (lf 1405189058061467672) (lf 1405189058061467672)) (lf 135805189808295) (lf 94568200896536)) (node (node (lf 87971467575436) (lf 972854494452875272) (lf 87971467575436) (lf 87971467575436)) (node (lf 128657491853515) (lf 1071984269562069086) (lf 128657491853515) (lf 128657491853515)) (lf 16175145137) (lf 7896161312436369653788)) (node (node (lf 126456052433063) (lf 1044916486805815308) (lf 126456052433063) (lf 126456052433063)) (lf 5704933445) (lf 3326231) (lf 9150503889449974857772))) (node (node (node (lf 253963) (lf 128656551526476) (lf 253963) (lf 253963)) (node (lf 132503030800529) (lf 8781650062872800903194) (lf 132503030800529) (lf 132503030800529)) (lf 8265145767599913156766) (lf 3457393)) (node (node (lf 117659959279767) (lf 9150639015030982262860) (lf 117659959279767) (lf 117659959279767)) (node (lf 11732412989545260630046) (lf 999917875941326890) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 136905372803241) (lf 7822338305145354944536)) (node (node (lf 12819112095) (lf 1044923083607244808) (lf 12819112095) (lf 12819112095)) (lf 5436465223) (lf 8121147479) (lf 94569274638376)) (node (node (lf 96768366002312) (lf 7305676342096147333132) (lf 96768366002312) (lf 96768366002312)) (lf 135804250415303) (lf 3309867) (lf 8264979113515059462196))) (node (node (node (lf 3288473609) (lf 131955757547606) (lf 3288473609) (lf 3288473609)) (node (lf 3557187605) (lf 1071975469308297248) (lf 3557187605) (lf 3557187605)) (lf 123709622460577) (lf 3359103)) (node (node (lf 119307280507017) (lf 9150593983432754987092) (lf 119307280507017) (lf 119307280507017)) (node (lf 6778691653) (lf 972886383914434622) (lf 6778691653) (lf 6778691653)) (lf 130857655943338) (lf 98966515908636)) (node (node (lf 123705863954589) (lf 6494019600652427411464) (lf 123705863954589) (lf 123705863954589)) (lf 14966972615) (lf 136905708339416) (lf 126455112319016)) (node (node (lf 128654538801323) (lf 8781587004781436207116) (lf 128654538801323) (lf 128654538801323)) (lf 136904298930389) (lf 3162431) (lf 8265096207105371308084)))) (node (node (node (node (lf 1613965) (lf 131953610063926) (lf 1613965) (lf 1613965)) (node (lf 7449485359) (lf 7010483406417541988374) (lf 7449485359) (lf 7449485359)) (lf 122060489179290) (lf 3473751)) (node (node (lf 46731190542357) (lf 131957099724906) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653868811560468630) (lf 118761215098916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1892455) (lf 15033171979)) (node (node (lf 119859250970779) (lf 8634112177562782056544) (lf 119859250970779) (lf 119859250970779)) (node (lf 180324605132808) (lf 999917877820375110) (lf 180324605132808) (lf 180324605132808)) (lf 1080995317645164718) (lf 126454307012636)) (node (node (lf 88858040197222780681601030) (lf 5903624713299868942348) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1008921229322190992) (lf 3162383) (lf 8412535047308448284716))) (node (node (node (lf 614411) (lf 117660227125306) (lf 614411) (lf 614411)) (node (lf 16040583343) (lf 127557845565462) (lf 16040583343) (lf 16040583343)) (lf 6510338135) (lf 3424615)) (node (node (lf 47830836387863) (lf 8486484170782192386124) (lf 47830836387863) (lf 47830836387863)) (node (lf 1414164371814629402) (lf 972891879862042662) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 9076843046387410583718) (lf 8412535036313332006936)) (node (node (lf 2214846491) (lf 6493929528659879837704) (lf 2214846491) (lf 2214846491)) (lf 44535388921869) (lf 811091) (lf 8855392004271011168284)) (node (node (lf 22542605918217) (lf 6125012663782550487052) (lf 22542605918217) (lf 22542605918217)) (lf 118761551708308) (lf 3244321) (lf 8043744281021662281772))) (node (node (node (lf 647215) (lf 119860995244116) (lf 647215) (lf 647215)) (node (lf 1080961229026295952) (lf 972874287273082912) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 1004422578034032798) (lf 3424627)) (node (node (lf 1677910037) (lf 8412679184486756958292) (lf 1677910037) (lf 1677910037)) (node (lf 105015844192430) (lf 972885283463266352) (lf 105015844192430) (lf 105015844192430)) (lf 1117024664621465768) (lf 9150539907251877609496)) (node (node (lf 14966579355) (lf 936823494652755976) (lf 14966579355) (lf 14966579355)) (lf 6375989323) (lf 974903) (lf 9150359772062875484200)) (node (node (lf 127555161366664) (lf 1044928581433901068) (lf 127555161366664) (lf 127555161366664)) (lf 122609976533143) (lf 3211569) (lf 119858847760436))) (node (node (node (lf 5436219409) (lf 126458467762266) (lf 5436219409) (lf 5436219409)) (node (lf 12148162708) (lf 118758396182564) (lf 12148162708) (lf 12148162708)) (lf 6913040483) (lf 3473791)) (node (node (lf 720660063086346376) (lf 8855473099850629562452) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 15369609413) (lf 999917877283504190) (lf 15369609413) (lf 15369609413)) (lf 7584211051) (lf 8486313007608072929308)) (node (node (lf 123705863905425) (lf 7305766411889671651336) (lf 123705863905425) (lf 123705863905425)) (lf 1712209) (lf 210014640521278) (lf 7822338313941447966760)) (node (node (lf 1417261) (lf 7010438369321756573716) (lf 1417261) (lf 1417261)) (lf 1117015867454570708) (lf 3547567) (lf 8043744285419708792884)))) (node (node (node (node (lf 188423) (lf 8043699250522946633782) (lf 188423) (lf 188423)) (node (lf 4228243495) (lf 6494001593950499291158) (lf 4228243495) (lf 4228243495)) (lf 745549) (lf 3318163)) (node (node (lf 10537345173) (lf 8043735291414593568844) (lf 10537345173) (lf 10537345173)) (node (lf 3691323417) (lf 127558247759908) (lf 3691323417) (lf 3691323417)) (lf 13208400238163494748198) (lf 16643981323)) (node (node (lf 15944730714125) (lf 9150639029324633423974) (lf 15944730714125) (lf 15944730714125)) (node (lf 99740291233317385855918090) (lf 1071984267951456326) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 202317723713616) (lf 7822338307344378200092)) (node (node (lf 88859811120685952352403462) (lf 6493920523659648335884) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1728595) (lf 3293455) (lf 117659287601196))) (node (node (node (lf 112710479126669) (lf 136351925076026) (lf 112710479126669) (lf 112710479126669)) (node (lf 11216124826914795126824) (lf 1044928582373425178) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 123710025195735) (lf 3441003)) (node (node (lf 84023517546408279848181766) (lf 8412724216084984234060) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 102816351084699) (lf 1071975469710950438) (lf 102816351084699) (lf 102816351084699)) (lf 136904835916005) (lf 117657945423896)) (node (node (lf 2080595991) (lf 7674521149379438624776) (lf 2080595991) (lf 2080595991)) (lf 114912724082829) (lf 2023635) (lf 8634058096983858167836)) (node (node (lf 3288670245) (lf 7453178237092054122508) (lf 3288670245) (lf 3288670245)) (lf 52232641372183) (lf 3162407) (lf 8855446056262632734764))) (node (node (node (lf 1695889) (lf 128657088397396) (lf 1695889) (lf 1695889)) (node (lf 3959857203) (lf 7674728328156437577760) (lf 3959857203) (lf 3959857203)) (lf 1585320401457250336) (lf 3375481)) (node (node (lf 18143619751945) (lf 8412697198885266473044) (lf 18143619751945) (lf 18143619751945)) (node (lf 860289795624386718) (lf 999917876343980080) (lf 860289795624386718) (lf 860289795624386718)) (lf 1630363545429098570) (lf 8855446045267516456984)) (node (node (lf 1318945) (lf 6494001586253917896712) (lf 1318945) (lf 1318945)) (lf 7449862223) (lf 16712130743) (lf 8412535045109425029160)) (node (node (lf 90067113590792198824411146) (lf 7674701295563557027852) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 9076770979996205891734) (lf 3473717) (lf 128654940913716))) (node (node (node (lf 10805715081) (lf 125359358771296) (lf 10805715081) (lf 10805715081)) (node (lf 3691405335) (lf 127554757672996) (lf 3691405335) (lf 3691405335)) (lf 15772459235) (lf 10200743947)) (node (node (lf 972865490711117960) (lf 8412697199984778100822) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 6912925767) (lf 972886384317087812) (lf 6912925767) (lf 6912925767)) (lf 7449960551) (lf 7822239228152575868956)) (node (node (lf 1008894837821472912) (lf 1044942874816839688) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 7583965261) (lf 1974497) (lf 8043735271623384268840)) (node (node (lf 26941055082509) (lf 999880487445233684) (lf 26941055082509) (lf 26941055082509)) (lf 1117015867454554264) (lf 3293511) (lf 8855446060660679245876))))) (node (node (node (node (node (lf 548875) (lf 116560447045686) (lf 548875) (lf 548875)) (node (lf 96768634470540) (lf 972886381095862292) (lf 96768634470540) (lf 96768634470540)) (lf 6107521051) (lf 3342667)) (node (node (lf 14027202705) (lf 126459138850916) (lf 14027202705) (lf 14027202705)) (node (lf 100617327796375) (lf 127555160375332) (lf 100617327796375) (lf 100617327796375)) (lf 195719848542244) (lf 12482723851)) (node (node (lf 102815008792731) (lf 9150621006130030886998) (lf 102815008792731) (lf 102815008792731)) (node (lf 15436792007) (lf 999917877686157380) (lf 15436792007) (lf 15436792007)) (lf 132507192058031) (lf 8043618171436002656284)) (node (node (lf 29140078370853) (lf 8781587002582412951560) (lf 29140078370853) (lf 29140078370853)) (lf 123709085573325) (lf 3318163) (lf 9150566937645734903848))) (node (node (node (lf 9740061028098951421958) (lf 8265105215404137693238) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 12819243183) (lf 1044939577221431318) (lf 12819243183) (lf 12819243183)) (lf 696397) (lf 3391845)) (node (node (lf 117110136316053) (lf 8855392030659290234956) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120606745) (lf 972881984257245222) (lf 8120606745) (lf 8120606745)) (lf 128108608413863) (lf 9150287705672744402968)) (node (node (lf 88521223348365) (lf 630578717038575624) (lf 88521223348365) (lf 88521223348365)) (node (lf 119860593524939) (lf 1044957173300052048) (lf 119860593524939) (lf 119860593524939)) (lf 16175194289) (lf 8633995046589074866204)) (node (node (lf 126455515512999) (lf 7674512144379207122956) (lf 126455515512999) (lf 126455515512999)) (lf 14698586323) (lf 3227927) (lf 131952938975276))) (node (node (node (lf 112711552966797) (lf 123158993305676) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390276241) (lf 8781559990880253329434) (lf 97318390276241) (lf 97318390276241)) (lf 122610245099727) (lf 3375473)) (node (node (lf 100066162573463) (lf 8634103159368411021388) (lf 100066162573463) (lf 100066162573463)) (node (lf 1564735) (lf 8191210146121038413866) (lf 1564735) (lf 1564735)) (lf 136905372803301) (lf 128653061865496)) (node (node (lf 6375858207) (lf 7305631303900850290696) (lf 6375858207) (lf 6375858207)) (lf 114362968211596) (lf 135255098540210) (lf 8855446047466539712540)) (node (node (lf 128104984289447) (lf 118756651335692) (lf 128104984289447) (lf 128104984289447)) (lf 119311441748167) (lf 3326247) (lf 8412535051706494795828))) (node (node (node (lf 1187857) (lf 125358687682646) (lf 1187857) (lf 1187857)) (node (lf 102266796671155) (lf 1044949473497317408) (lf 102266796671155) (lf 102266796671155)) (lf 123710025113761) (lf 3187075)) (node (node (lf 119307280507029) (lf 8486511196778003169364) (lf 119307280507029) (lf 119307280507029)) (node (lf 1613893) (lf 972885284402790462) (lf 1613893) (lf 1613893)) (lf 129207851638955) (lf 8264898035527627112476)) (node (node (lf 10625756950164884619280) (lf 972868788104249352) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 13893198023) (lf 25233924214) (lf 119858042454056)) (node (node (lf 129205167038635) (lf 8781559983183671934988) (lf 129205167038635) (lf 129205167038635)) (lf 119311441764505) (lf 3440955) (lf 8265060178308352278580)))) (node (node (node (node (lf 1220745) (lf 125356540198966) (lf 1220745) (lf 1220745)) (node (lf 3288719403) (lf 127557845549076) (lf 3288719403) (lf 3288719403)) (lf 120410684874907) (lf 3359063)) (node (node (lf 1812127763) (lf 128658296356966) (lf 1812127763) (lf 1812127763)) (node (lf 1107989974220161174) (lf 118760543928356) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 15571132642) (lf 14362001419)) (node (node (lf 102265185861787) (lf 9150593986731289870426) (lf 102265185861787) (lf 102265185861787)) (node (lf 4765294601) (lf 1071984267817238596) (lf 4765294601) (lf 4765294601)) (lf 1080995317913796782) (lf 119857237147676)) (node (node (lf 10773132750418941878306) (lf 1071984263790706696) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 132505178579089) (lf 3260681) (lf 6715425585324827770924))) (node (node (node (lf 106507) (lf 8855473083357955145782) (lf 106507) (lf 106507)) (node (lf 16040452267) (lf 972886381230080022) (lf 16040452267) (lf 16040452267)) (lf 53332690034775) (lf 3539301)) (node (node (lf 14295670933) (lf 8855401037858544992332) (lf 14295670933) (lf 14295670933)) (node (lf 1531963) (lf 972885282792177702) (lf 1531963) (lf 1531963)) (lf 9076870068535266394310) (lf 98966247473176)) (node (node (lf 86321998758028) (lf 7010429355525432049672) (lf 86321998758028) (lf 86321998758028)) (lf 128657491869899) (lf 132506789224625) (lf 8265096193911231774748)) (node (node (lf 1384489) (lf 8781316788803793485836) (lf 1384489) (lf 1384489)) (lf 5704818709) (lf 3195163) (lf 8043735273822407524396))) (node (node (node (lf 385035) (lf 131955086458956) (lf 385035) (lf 385035)) (node (lf 1080961229026328744) (lf 127554086535200) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 1008928926708973726) (lf 3482023)) (node (node (lf 1253401) (lf 9150666036628746534988) (lf 1253401) (lf 1253401)) (node (lf 105015911309487) (lf 127557845729322) (lf 105015911309487) (lf 105015911309487)) (lf 1117024664621465828) (lf 8265060162915189489688)) (node (node (lf 14966595743) (lf 747672307484622856) (lf 14966595743) (lf 14966595743)) (lf 6376005711) (lf 8121147447) (lf 7822194198753371848744)) (node (node (lf 127555161366694) (lf 7453250294686092181516) (lf 127555161366694) (lf 127555161366694)) (lf 119311441649815) (lf 3391789) (lf 112162266251316))) (node (node (node (lf 5435957257) (lf 136353804124246) (lf 5435957257) (lf 5435957257)) (node (lf 3557072917) (lf 1071984265401319456) (lf 3557072917) (lf 3557072917)) (lf 15101206689) (lf 3383707)) (node (node (lf 88520954912905) (lf 8486529211176512684116) (lf 88520954912905) (lf 88520954912905)) (node (lf 55531042086981) (lf 1044943977952362558) (lf 55531042086981) (lf 55531042086981)) (lf 129207784521898) (lf 7822230220953321111580)) (node (node (lf 88521223381137) (lf 972874285662470152) (lf 88521223381137) (lf 88521223381137)) (lf 16040714439) (lf 7449862207) (lf 128654135607336)) (node (node (lf 1053944579064430763) (lf 999917873928060940) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 123709622493337) (lf 3244351) (lf 8486457135990288580660)))) (node (node (node (node (lf 1613973) (lf 136351656640566) (lf 1613973) (lf 1613973)) (node (lf 3154468903) (lf 972865490508840982) (lf 3154468903) (lf 3154468903)) (lf 120410617757850) (lf 3490135)) (node (node (lf 46732801155093) (lf 136355146301546) (lf 46732801155093) (lf 46732801155093)) (node (lf 3691421737) (lf 122060286967844) (lf 3691421737) (lf 3691421737)) (lf 61029808136231) (lf 15435874315)) (node (node (lf 1286173) (lf 8855473106447699329120) (lf 1286173) (lf 1286173)) (node (lf 1663051) (lf 127557845958726) (lf 1663051) (lf 1663051)) (lf 1076488969238724782) (lf 128653330300956)) (node (node (lf 88859811084653856798556166) (lf 666609713080860684) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1080978823360118928) (lf 3211535) (lf 102266124582956))) (node (node (node (lf 9887652997286160605194) (lf 123157785346106) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1450033) (lf 1071984264730230806) (lf 1450033) (lf 1450033)) (lf 6510338127) (lf 3457383)) (node (node (lf 47832447000599) (lf 8634058123372137234508) (lf 47832447000599) (lf 47832447000599)) (node (lf 1414162721943142426) (lf 1044949473899970598) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 9076870068535266164902) (lf 102264782405656)) (node (node (lf 2214846487) (lf 7010438362724686807048) (lf 2214846487) (lf 2214846487)) (lf 5167996997) (lf 811059) (lf 9150539909450900865052)) (node (node (lf 3288670247) (lf 6272586616372495335436) (lf 3288670247) (lf 3288670247)) (lf 117112082825364) (lf 3277089) (lf 8634040091381441675308))) (node (node (node (lf 81605370723245044590002182) (lf 123159530176596) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1080961228892078224) (lf 1044931881311010848) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 1843297) (lf 3473779)) (node (node (lf 18143619768329) (lf 8634040113371674230868) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015844192414) (lf 972886382974910512) (lf 105015844192414) (lf 105015844192414)) (lf 1117024664621449384) (lf 8043744270026546003992)) (node (node (lf 12819095703) (lf 118756382900232) (lf 12819095703) (lf 12819095703)) (lf 7449731147) (lf 7986798679) (lf 6715425583125804515368)) (node (node (lf 1400875) (lf 972874285930905612) (lf 1400875) (lf 1400875)) (lf 9076798002144061571270) (lf 3244337) (lf 123157382692916))) (node (node (node (lf 10805715085) (lf 128657491050586) (lf 10805715085) (lf 10805715085)) (node (lf 12148162708) (lf 999890383049900068) (lf 12148162708) (lf 12148162708)) (lf 7181475939) (lf 3506559)) (node (node (lf 972865490711134356) (lf 9150621005030519259220) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 15369674949) (lf 127557845893182) (lf 15369674949) (lf 15369674949)) (lf 7584211047) (lf 9150395794262824747036)) (node (node (lf 725166411895472272) (lf 7674701293364533772296) (lf 725166411895472272) (lf 725166411895472272)) (lf 7583965263) (lf 210014103650366) (lf 8265060171711282511912)) (node (node (lf 26941055131685) (lf 1044917586854330388) (lf 26941055131685) (lf 26941055131685)) (lf 1008925627905638552) (lf 3162439) (lf 8265105214304626065460)))) (node (node (node (node (lf 319495) (lf 8265060179407863906358) (lf 319495) (lf 319495)) (node (lf 7449468967) (lf 972868789043773462) (lf 7449468967) (lf 7449468967)) (lf 745501) (lf 3342687)) (node (node (lf 99516339658901) (lf 8265096220299510841420) (lf 99516339658901) (lf 99516339658901)) (node (lf 8120623145) (lf 130857453862948) (lf 8120623145) (lf 8120623145)) (lf 13208400242012120989734) (lf 1080981565829988363)) (node (node (lf 18143888187405) (lf 9150666050922397696102) (lf 18143888187405) (lf 18143888187405)) (node (lf 120410416455883) (lf 8781650089261079969866) (lf 120410416455883) (lf 120410416455883)) (lf 202317723713584) (lf 7896125283639350624284)) (node (node (lf 100617059377319) (lf 7010429357724455305228) (lf 100617059377319) (lf 100617059377319)) (lf 5839167571) (lf 3326223) (lf 119858310889516))) (node (node (node (lf 112711552868493) (lf 8043735281518988918842) (lf 112711552868493) (lf 112711552868493)) (node (lf 91882494582086001678942224) (lf 972874286870429722) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 123710025195727) (lf 3457387)) (node (node (lf 84023517546408279781031942) (lf 8486511192379956658252) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 104466155454634) (lf 1044957170481479718) (lf 104466155454634) (lf 104466155454634)) (lf 128108608659625) (lf 119856968712216)) (node (node (lf 4228112411) (lf 972859992011096072) (lf 4228112411) (lf 4228112411)) (lf 114362968260804) (lf 2023603) (lf 8855419025868775440412)) (node (node (lf 26940786647049) (lf 8191048000041778364428) (lf 26940786647049) (lf 26940786647049)) (lf 12618104422856248672326) (lf 3211559) (lf 9150593961442522431532))) (node (node (node (lf 1433759) (lf 131955623329876) (lf 1433759) (lf 1433759)) (node (lf 3959873587) (lf 972885282389524512) (lf 3959873587) (lf 3959873587)) (lf 123710025179345) (lf 3408249)) (node (node (lf 2214797333) (lf 8486484175180238897236) (lf 2214797333) (lf 2214797333)) (node (lf 4765294659) (lf 127557845778480) (lf 4765294659) (lf 4765294659)) (lf 1630363545429098538) (lf 9150611964845915668504)) (node (node (lf 53328528777241) (lf 7010510420318724866056) (lf 53328528777241) (lf 53328528777241)) (lf 14027448523) (lf 16577781975) (lf 102265856147496)) (node (node (lf 90068884478223274941366282) (lf 972881982512414732) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 9076798002144061472918) (lf 3178809) (lf 131953475846196))) (node (node (node (lf 11879456905) (lf 126458870415456) (lf 11879456905) (lf 11879456905)) (node (lf 4228309031) (lf 1071950177184858148) (lf 4228309031) (lf 4228309031)) (lf 15772475619) (lf 10469212171)) (node (node (lf 1269787) (lf 8412724221582542372950) (lf 1269787) (lf 1269787)) (node (lf 98531217821735768159698950) (lf 1044943978355015748) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 110620845065368920025317422) (lf 8043600157037493141532)) (node (node (lf 1008894837687255184) (lf 972886380290555912) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 62128917192781) (lf 16644964576) (lf 8265096200508301541416)) (node (node (lf 1351106279510458404) (lf 127553281228820) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 1794139) (lf 3342663) (lf 9150611980239078457396))))) (node (node (node (node (node (lf 286739) (lf 117659958689846) (lf 286739) (lf 286739)) (node (lf 11611226252) (lf 972891878654083092) (lf 11611226252) (lf 11611226252)) (lf 52232909840411) (lf 3342673)) (node (node (lf 7674638256168252833928) (lf 128658162139236) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015642742935) (lf 118760006991908) (lf 105015642742935) (lf 105015642742935)) (lf 195719848296484) (lf 13690830859)) (node (node (lf 120407194837147) (lf 8412724223781565628506) (lf 120407194837147) (lf 120407194837147)) (node (lf 126458200178887) (lf 127557845942340) (lf 126458200178887) (lf 126458200178887)) (lf 131407411994831) (lf 112160655638556)) (node (node (lf 55528357437477) (lf 999917873659625480) (lf 55528357437477) (lf 55528357437477)) (lf 132505178595533) (lf 3482023) (lf 8634085125178692206632))) (node (node (node (lf 11342651529) (lf 9150548930943806783542) (lf 11342651529) (lf 11342651529)) (node (lf 16040468655) (lf 7305793441184017317910) (lf 16040468655) (lf 16040468655)) (lf 696349) (lf 3424613)) (node (node (lf 12147990677) (lf 9150539935839179931724) (lf 12147990677) (lf 12147990677)) (node (lf 8120508441) (lf 1044939578295173158) (lf 8120508441) (lf 8120508441)) (lf 127008828350631) (lf 92369177608216)) (node (node (lf 720662262378037388) (lf 6272523563778688778248) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 128656686547147) (lf 1071984268622544976) (lf 128656686547147) (lf 128656686547147)) (lf 132507191877809) (lf 8855355975473992138780)) (node (node (lf 126456052383911) (lf 972858892767887372) (lf 126456052383911) (lf 126456052383911)) (lf 14698602707) (lf 3277079) (lf 136350985551916))) (node (node (node (lf 253969) (lf 125358016593996) (lf 253969) (lf 253969)) (node (lf 132503030833321) (lf 8191291202118238208026) (lf 132503030833321) (lf 132503030833321)) (lf 122610245099679) (lf 3408241)) (node (node (lf 117658348617879) (lf 8855473095452583051340) (lf 117658348617879) (lf 117658348617879)) (node (lf 4228341815) (lf 8781505956480817807402) (lf 4228341815) (lf 4228341815)) (lf 132506789388457) (lf 131951596797976)) (node (node (lf 10805829787) (lf 7674566185375712411656) (lf 10805829787) (lf 10805829787)) (lf 1695823) (lf 991351) (lf 9150593952646429409308)) (node (node (lf 128104447402121) (lf 127552744357900) (lf 128104447402121) (lf 128104447402121)) (lf 122610110881991) (lf 3162411) (lf 102266661453876))) (node (node (node (lf 2214731789) (lf 126458199326806) (lf 2214731789) (lf 2214731789)) (node (lf 1482805) (lf 999917875270238240) (lf 1482805) (lf 1482805)) (lf 15101321377) (lf 3219847)) (node (node (lf 88520954929289) (lf 8634085149367948017748) (lf 88520954929289) (lf 88520954929289)) (node (lf 5704884293) (lf 1044942878440718398) (lf 5704884293) (lf 5704884293)) (lf 130857656139978) (lf 94568469331996)) (node (node (lf 10625756950164750401552) (lf 8191102041038283653128) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 14966972619) (lf 16712130777) (lf 123156577386536)) (node (node (lf 129205167055019) (lf 972891878117212172) (lf 129205167055019) (lf 129205167055019)) (lf 123709622509721) (lf 3473723) (lf 8486421107193269551156)))) (node (node (node (node (lf 1613961) (lf 126456051843126) (lf 1613961) (lf 1613961)) (node (lf 3288719399) (lf 1071975468502990868) (lf 3288719399) (lf 3288719399)) (lf 122060489244874) (lf 3408215)) (node (node (lf 1220629) (lf 131956831289446) (lf 1220629) (lf 1220629)) (node (lf 1107986125593821334) (lf 127556636950564) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 15369781444) (lf 14630469643)) (node (node (lf 119857371906203) (lf 8486529214475047567450) (lf 119857371906203) (lf 119857371906203)) (node (lf 5436399625) (lf 972891882009526342) (lf 5436399625) (lf 5436399625)) (lf 8855513644349823500462) (lf 123155772080156)) (node (node (lf 1368103) (lf 5534689831825006821388) (lf 1368103) (lf 1368103)) (lf 132506252353681) (lf 3293449) (lf 98967589650476))) (node (node (node (lf 221195) (lf 112162668904506) (lf 221195) (lf 221195)) (node (lf 12819226791) (lf 1044943975268007958) (lf 12819226791) (lf 12819226791)) (lf 6510338139) (lf 3359079)) (node (node (lf 954862087519273109) (lf 9150548943038434689100) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 34638576050203) (lf 7674737338654227218470) (lf 34638576050203) (lf 34638576050203)) (lf 9076870068535266394278) (lf 9150395792063801491480)) (node (node (lf 87971467526284) (lf 1044916486537379848) (lf 87971467526284) (lf 87971467526284)) (lf 1679437) (lf 16174948529) (lf 8412670146501176623132)) (node (node (lf 26940786663461) (lf 6272568601973985820684) (lf 26940786663461) (lf 26940786663461)) (lf 1531270608053633044) (lf 3244315) (lf 8265096202707324796972))) (node (node (node (lf 385055) (lf 136353133035596) (lf 385055) (lf 385055)) (node (lf 8855234388183685070992) (lf 1044926383752790048) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1008928926708908190) (lf 3359091)) (node (node (lf 18143619768341) (lf 8043744303011894837332) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015911309471) (lf 7674701315354766327856) (lf 105015911309471) (lf 105015911309471)) (lf 1080992019110461608) (lf 8855355973274968883224)) (node (node (lf 10671579287) (lf 765686706262540296) (lf 10671579287) (lf 10671579287)) (lf 7449747535) (lf 974951) (lf 8264916056523206393896)) (node (node (lf 127554691580040) (lf 972870987395973132) (lf 127554691580040) (lf 127554691580040)) (lf 122609976631447) (lf 3522861) (lf 116560312827956))) (node (node (node (lf 3288604689) (lf 123159932829786) (lf 3288604689) (lf 3288604689)) (node (lf 1387137825643986964) (lf 792724797103849508) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1013431976446263456) (lf 3408255)) (node (node (lf 119307280490633) (lf 8855464092651374805076) (lf 119307280490633) (lf 119307280490633)) (node (lf 125908377247941) (lf 972891881472655422) (lf 125908377247941) (lf 125908377247941)) (lf 1957999) (lf 8043591149838238384156)) (node (node (lf 123705863938201) (lf 1044931879700398088) (lf 123705863938201) (lf 123705863938201)) (lf 16040845519) (lf 210014640652382) (lf 131952670539816)) (node (node (lf 128655344107691) (lf 1071975467966119948) (lf 128655344107691) (lf 128655344107691)) (lf 136903762026649) (lf 3309887) (lf 8855392017465150701620)))) (node (node (node (node (lf 107762072780936) (lf 7822338321638029361206) (lf 107762072780936) (lf 107762072780936)) (node (lf 4228243499) (lf 1044923084546768918) (lf 4228243499) (lf 4228243499)) (lf 794715) (lf 3162463)) (node (node (lf 46732801187861) (lf 136355548954736) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691421721) (lf 15571025956) (lf 3691421721) (lf 3691421721)) (lf 13208400242012121219142) (lf 16107044871)) (node (node (lf 18143888236565) (lf 8855491120846208843872) (lf 18143888236565) (lf 18143888236565)) (node (lf 99739700883462732043010058) (lf 1071975471858434118) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1974385) (lf 131951865233436)) (node (node (lf 88859811120682653817520134) (lf 6124985642184786214924) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1080987069898670224) (lf 3244303) (lf 112161729380396))) (node (node (node (lf 13758505101) (lf 125356808634426) (lf 13758505101) (lf 13758505101)) (node (lf 62125695672361) (lf 1044926383350136858) (lf 62125695672361) (lf 62125695672361)) (lf 6376087639) (lf 3359083)) (node (node (lf 84022336846697872777953286) (lf 8855419052257054507084) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015911276715) (lf 999917875672891430) (lf 105015911276715) (lf 105015911276715)) (lf 9076870067985174806694) (lf 112160387203096)) (node (node (lf 4228128799) (lf 7231799291609604079624) (lf 4228128799) (lf 4228128799)) (lf 5436448837) (lf 1666396739890462770) (lf 8412697168098940895260)) (node (node (lf 26940786663433) (lf 6493947545257412608012) (lf 26940786663433) (lf 26940786663433)) (lf 118761551593620) (lf 3293473) (lf 8265123224305089069100))) (node (node (node (lf 1302673) (lf 125358553464916) (lf 1302673) (lf 1302673)) (node (lf 1466419) (lf 972881983854592032) (lf 1466419) (lf 1466419)) (lf 6510338081) (lf 3506547)) (node (node (lf 2214797335) (lf 9150548947436481200212) (lf 2214797335) (lf 2214797335)) (node (lf 105015844126878) (lf 972891880533131312) (lf 105015844126878) (lf 105015844126878)) (lf 1925227) (lf 8265105198911463276568)) (node (node (lf 14966579351) (lf 999873890375467016) (lf 14966579351) (lf 14966579351)) (lf 6375989319) (lf 16712130791) (lf 98967321215016)) (node (node (lf 58827026571307) (lf 1044931879968833548) (lf 58827026571307) (lf 58827026571307)) (lf 8191327264458147414166) (lf 3309873) (lf 125356405981236))) (node (node (node (lf 11879456909) (lf 131956025983066) (lf 11879456909) (lf 11879456909)) (node (lf 1482900) (lf 127554489204772) (lf 1482900) (lf 1482900)) (lf 7181492323) (lf 3539327)) (node (node (lf 972861642219094152) (lf 8855491114249139077204) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 125358554316997) (lf 1071975471321563198) (lf 125358554316997) (lf 125358554316997)) (lf 7584211023) (lf 100066027552796)) (node (node (lf 1008894837821505688) (lf 972881982243979272) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 62128917192783) (lf 2040049) (lf 9150503887250951602216)) (node (node (lf 26941055131661) (lf 972865490374623252) (lf 26941055131661) (lf 26941055131661)) (lf 1117012018962530456) (lf 3227975) (lf 8265123228703135580212)))) (node (node (node (node (lf 581639) (lf 8412634131997808754742) (lf 581639) (lf 581639)) (node (lf 7449600047) (lf 1044926383081701398) (lf 7449600047) (lf 7449600047)) (lf 794709) (lf 3490145)) (node (node (lf 117108525703317) (lf 8412670172889455689804) (lf 117108525703317) (lf 117108525703317)) (node (lf 8120623129) (lf 7010555472807673069606) (lf 8120623129) (lf 8120623129)) (lf 128108608643239) (lf 85772107743256)) (node (node (lf 88521223397525) (lf 9150666053121420951658) (lf 88521223397525) (lf 88521223397525)) (node (lf 129206509478091) (lf 999917878491463760) (lf 129206509478091) (lf 129206509478091)) (lf 202317723467824) (lf 8265060165114212745244)) (node (node (lf 127005338443943) (lf 7231790286609372577804) (lf 127005338443943) (lf 127005338443943)) (lf 6107603027) (lf 3227925) (lf 123156845821996))) (node (node (node (lf 11611119757) (lf 116561923440716) (lf 11611119757) (lf 11611119757)) (node (lf 11216124826914795094032) (lf 8191147086930162090010) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 123710025195679) (lf 3162479)) (node (node (lf 100615985504407) (lf 8634085144969901506636) (lf 100615985504407) (lf 100615985504407)) (node (lf 104466155454618) (lf 972874287944171562) (lf 104466155454618) (lf 104466155454618)) (lf 136905372803303) (lf 123155503644696)) (node (node (lf 6375596059) (lf 1044917586049024008) (lf 6375596059) (lf 6375596059)) (lf 936861435992506508) (lf 1859795) (lf 9150566931048665137180)) (node (node (lf 2751766537) (lf 8781343810401557757964) (lf 2751766537) (lf 2751766537)) (lf 12618104422856248672278) (lf 3227943) (lf 8634112148975479734316))) (node (node (node (lf 1695903) (lf 136353669906516) (lf 1695903) (lf 1695903)) (node (lf 12282405043) (lf 972886381901168672) (lf 12282405043) (lf 12282405043)) (lf 15101321433) (lf 3424633)) (node (node (lf 1677893641) (lf 8855419056655101018196) (lf 1677893641) (lf 1677893641)) (node (lf 5033730115) (lf 1071975470382039088) (lf 5033730115) (lf 5033730115)) (lf 1630363545428901930) (lf 92369446043676)) (node (node (lf 10625473221738958618640) (lf 7231871349203642138632) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 14027448519) (lf 16577781943) (lf 112161460944936)) (node (node (lf 90068884532267569981440010) (lf 972886380558991372) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 9076798001593970114710) (lf 3227961) (lf 136351522422836))) (node (node (node (lf 14026940553) (lf 128657893703776) (lf 14026940553) (lf 14026940553)) (node (lf 4228309015) (lf 936845484885409828) (lf 4228309015) (lf 4228309015)) (lf 1876069) (lf 11274616843)) (node (node (lf 50031738740763) (lf 8486511197877514797142) (lf 50031738740763) (lf 50031738740763)) (node (lf 127008023109831) (lf 972891881875308612) (lf 127008023109831) (lf 127008023109831)) (lf 132507192090855) (lf 8264961085922410414108)) (node (node (lf 2617548835) (lf 1044943974328483848) (lf 2617548835) (lf 2617548835)) (lf 7584096337) (lf 3187075) (lf 8855392010868080934952)) (node (node (lf 1351104630041640972) (lf 1044926382947483668) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 6376087635) (lf 3424585) (lf 8855473082258443518004))))))
set_option maxRecDepth 524288 in
private def p24316 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ac13b465f8cbe18ea60dc361071e018a60cc47509c10b6e11582b905b5305e00e85fb0bee2e242cb80030329193601983550b25164603a8062823b18d432a40358036019c01a864d0b42164201ac11d0069305623e84e6982708442cd85ef059530462228c0f874e103a606c27f016d302e1d3843b081d302606280cb079203ea08fc147023e043211ec1f5030208f2603c22504a130161d183b09807052c16b45bb82fe2f3c2dd819298030db4181425f84be09c25e8c08517a12ffe0aa806297fb055c0624bfb850202da5fcc51709f92d260ac8b4897ef14040314be98b0e19525ebc36f17092d261198b4897470d842284161976205825cbc28117292e4e12d82b085a309e41684b8f878e0c025c2c2330a2519b628c823e847b083411e81dc8c2b08cc16b45378c2a14da2e3c03103ea06042e34669804a2e445ca466784660b62332c0e1178915fe5d98b82852303545ca4289851214f4148413f827e15fa2e3c20d0b8d198600e8b848cb300745cb4657826a2e3a1ebc3d707b1076e01881da8ca7084411f464f86a62e8a326c13517d1190e09a8bd68c7f04d45c94025803200920c9c01d0325077601881dc820300bc0804103805e040a01ac02d00690c66019831885fb007c17e4197803a065a0cdc01d0335065600e8194833300740cc40bd803602f205cc01b017102ee00d80ba816f006c05b431780660c5a18dc0330635077e01881de8c67198432946278cc218ca308c6610c2117fe33085fe8c43198431345cd8cd217322efc6590bbd167e32c859e8b2719942c945f38cca18fa2f4c5f30bd1173e2f985ce8c3f188430f46158c421852305c6210c1518f6326863c8c6b193431a46018c9a1802314c64d0c511906336864e8c6f19b431b462f8cda18ba2f8c5f10c8518762f8861c8c0f17c430346198c8218622dac6410b6916e633385b88a6f195c29b46558caa14da327c64f0a6d2f16034801917890abe157813d042e0b2a5c1c01d17052e56046801b17292ee61af8bb8967301fc59c4b4581062d125e2cbc50049038e0a480e301892fd60b7857c97e7052407380c497e308445f7c06f0471171e2e381dc978704f400e828317852fb6235839697a706dc5e94beb889e114430dc3a7082917be30d85ee97a701ac5e945ed8276170e14085c28b7f16fc32c85ec8f6710cc3d946058be218125f4c089019e02da2ccc14900c501562cc805497cf02145f2c35f00c52f8e0428be186c2018a5ddcbbb02c92e5e5cb8054970708545c146038cce180a5efc22100c52f761248062973301545cc80b897b7088c0314bd980b6094a2cec59d00a92f5e00c80d501712f560fa82388b27164c02a4b85970a06525e9c0d90b85194633486510a6d2f462968252979f00640d98024979b162c2ea4b9381aa01a40db820f0b8700642c7861b0b86064c0038b928b1f00642c78024972f2e5c0cc458180aa16040b245cb8c36172a5e5c061072d2f260ab8bc78792031a2fec5f10bf92f165d8815e9787023405b41db855e076a5e0c22505ad2efe0a3812e977b19bc2f1c6690bc52eee2d285b2977312941834b578446068a32fc6610cbd166e2cd80548ceb185431086748c1319a430445c78b8e2d5c11c4bb78aa210cc2b942db82a20b6a5bac25d058e0aca335c66d0cd62dd25dac36300c52ece32c85be976316cc2c5c6590b15178606a815e8ba7006c02a8b990179172633685e0847b17242e9823c975f2dfc11e4bad965e188a5d5c485171b14dc5c686229753199c2e44b97972e16fa5d2c01d1749165e2cb80548bef19642fb4ba78b86186c2fd4ba5830606525d1c2e107760bf25d0c01b00d607045cfc0d916f9174e33385d2973b0d740314b9b973201522ebc5d700a9169632c85a4973316945cbc6590b2d175e2cc8b53016d16162c285d68b4319942d0457f803615fa5c7c01b00d203545bec02500aa2df42c445bb971e16ea5cac13b016d17d633285ba8b5b199c2d645958cca17d22c1c15f00aa16065be85b08aff023402a85930b2a165c2bf85810b0616c42d685a502c2040421680b88b4f169c32085c0972702dc0128b918b422e3e3328588971b19b43274b8b80de2e025c4c5850b852e1e33786398cd218e25c2c5c300aa16142cd4b838306064a5c0c23916ff01542e88b7d8cca164a325c6730a3a161e2c3864a96f7151c2b88b319662159216ac37306790b4e16a805d05a52de6060828e96ef15242b24b758a8e15ca2ecc6690bb12dce04e8b6e96e3155417d83bc96df097c1394b6d80c211425b5c5530ae52da6130827296cf0e8c1f28b65813e0eca329c6530a6d1836336860c96c707ac1604b61845607a25afc22903d52d76177833c96b70c8419e43998ade146c335866d0c890e461c8805b07312d661b2832c96af19942e845eb8cca17aa5aac5f916a719042d34b5184c209c21ebc55d07ae2d3e1b28302969b0d941804b4b86ce0cb25a4c36f00c52d1e29c853f07b1112e0a6844a8c2f155c2b5438386920e0a0bec6650c2d05de0be805702ed2d162328b4386c20e5a5a0c05d02f12cfe0408250967b0d9419243dd87ba14ec1eb4b3b86c20e5c02b844e889b0d7c1814449889a017c2244b3986be0e5a59bc33906ba0c9259ac35f060107b611681ec96671974312c6690c492cc632d8b2f8cda19aa596c2290355) (q (ReplayFast.packedGroup 6 0xbc46174d4f940e00f41788d4f0689370e030832c9b8308ac6dfc15105ad36f62bc87de9b77158c2be4db985461d926dbc5770fbd36d615286b89b670a644024db1854a1af26d7c299101136b615286c49b5715ec43d4da9811e31aa6d3c6370c8936960b480629b472e646d0c35d0659367e2ac83d49b3b08b40f84d9b8a7e14e41ea4d9989ea2dea6cbc083072d36561b485109b2712ec23c8d829b2313242484d8f897634226c6c6391b17191c28d4d8986fe146a6c0c54f09ea15ba47bcd8111ed361e04282529b0b0b3c1464d838aae12b26c0c4f511e135fe3b78295102535f627984fb122923ce27984fb11e5350e2798d429af7025c04a869e9af3122c6bbc529068935d606580f89ae701740bd4d71808a042409584110a86355c66782be9adf0bec24b4d6d89e60c5a6b5c301096d35a605883be9acf13cc5bd4d658ce62eda6b1c2f3091d355e01e8d569ac318cc31d4d5f89ea324a6aec14700c5356e11a82089ab30bcc1a24d57849208225cdc01b1735355632f8b769aa722546a8c2a30ed9353e04282089a9b07c411082089a9705743604d499116351e14c880c9a8b08a40f84a0783c2042c03149f793ee281c22c8a0a9a8713ec3ff4d418532204269fc22d0a21058603481609813055c60445ed837217b2683c54f1a0d170e0dc85c2994301cc3364c99803a32625e9c3e51941046e1078bd281330dcc08d408b81160262682cd05162932461128c90981b050460641db842e076a329c06f0ca5193e00f864e85bf0d2416f4d1581e23452688c1531a21320e1188c828813054c2044ced893e33b269ec22903d134ee26083029a7307ac03083269a6f04242094d35821234ce2088543058534c61b7822d00c534be1b58b8e9a5b04245984d2b84c60a2a694c1890909349e11181a89a4b0a043684d238a860a3a690c261057d1b460bf81b103251a86368841d0d41347e042808108dd046e187811a9a3b01f41294d039312340c58a4d1b890e32fc28e4d1982fe086c0c94b31874a1042198c15302190c5e2a38b310add0b7e16f8331062d345e2508c00881b10340894d1580f600aa689c0e100d20092688c3670816113a286c15505b1142e28580610a1931962398c6709ea3192676c1c519d7088c0d24ce580fa33b25aac49519c92bf60bf8cea8b5f2d5417e40b9877602e208dcafd06222c4204cc11b0131167e2cf85ae9a1f122c686c53f0769251e1d183b4928b250c4a3830b128924ee185893a9a170a0c31f416181aa05840124d0988f2122a683c4f5092d34161868b069a070c3c5904d01830619825d2c215174916ee0d985ba994315846504ceb835e33aa52dc10919d1296652c830f14b517e62fc85f716a6165c00080b899ff11e42464cfd8a7e14e41ed4cfb89aa134c23c848e896b11cc24144b1896a14e42584cf98b4202da622c3a3188933de2a3856e99eb0c842734b99808a0d1209dc13b173133ce0c5848685270b1414940bd8336169c05e4b2b957a2c6424a8b2a99e304240944cef989e09c229bc5550a6e2dc2676c1c9005533ae10786608b8703642e14ce984c60afa673c17f19cb08740ca4ce38a0e11f4256451580b6016428a4583826e160a080c08b02360402204c4090225023609d808d0179338618e8c1099bf0bd42474cdd81fa0c542094cdb874615842a24cd985d6335e23a848299ab03042b08cd3874e103c5a783de99a30ba42414ccf829631fa666c3210685332e1a28469076133262798c5388ea314c26d4cc789e211dc26d4cc5808a0812661c3ed1899330611a851c997f18843244cbd8c1a0efa65dc187090d32e61bd851a996f130c0d54cb5965e15c2659c0a504ed32c62a38564995f150413845db8c52176a656c3e1187d32ae23a848499530e9420a42b583b20ad426e85e78c7a179a4eeca4314ae04644ee4ca784520692652cb91016d328e29885330779328606083a307b20f6c64fc36b060532761aa82e1092a0bf25ccc08d1731326e01983530b25326610d81450b2d325e0508276992b054415c810c9927153c2b84c918102052c0314c8f810205340314c8d86da0c1a4b7cc8d12de06e45514c8d836a07044b4466b8cd6196a645c3a718650cce1998331133d322628e8c878b0e198a642c08300ea2692500c20f04262802641c4a90355320602c817a98ff08ac0314c7d811202344c84b9980362e6263dc05b00b2144263cc20d030207d40ee4c7780c2069263ac14f019531ce1e38c7186d60c1a5cdc135173602ea637c2b916c131b626e8255858a075415e424d84aa01641264ac783b213cc5634c6b808a04ba634c5790fa9287613f8a1c98cf11cc2424c658932318e3178622975711cc5d54be997d21472630c09d04e5317e1d3841098bb13cc2b84c5b8a7e122a62cc22b05b1315e1d283b098ab0dbc2894c538906188431d4c51808a0822627c541091d31361d283b298970c846054c49874a0ed2620c54708f60c842078c4109cd311e277856e988b0bbc1da4c438ac20a32620c4ef085615ba61fc3a3076530f60848c3b8642105261cc2ef091d30de27984de986b0c842074c3382121042618c22b05ad30be05483b4985b0e942074c2b806600c426f4bdd84862f720b8c17102d6018a614c0ab04e9309e0f284e8984b11ec2464c2383ca0af2610c2610579307e12d82b4983b) (ReplayFast.packedGroup 6 0x240e2ad83ef0ad510165ae834300f22c741b9891909e610140918c4518b629142a88902963b0d8c1cb4a45988a39141cc4405880a2c742018a44880b10042028a4a923324647108d8f1202142c6be8915086e38942028a4b0246316e1db83b50ad2316a733cc931b753956279865d0cb618e45978c37080233da725c43719ed38861d183e30761387627a851a9927043c6498de49b3f220c14c880a9b2712cc257836d0601324e1778b6396ba14a4248410f821e0d9c688844f065301740ac8b62821f099c7338d2d16b2387418a8c931b3e043c19483691b26105c21088a91c9622ca087c2ef021e122c2b48d2b9ca20ec2649c1eb1c3a399c6498d2d0842105c6958e211c9134ae1778e54992734b42be8d2b058a0b346ca841716b2364c18a8c9310e5399e70e81eb1ccd20a6414841b1039043e29f810e9ccf34b45ac83150afa367c4378de510c60bbc21b8d8f1c4a21f2732c2ef1ca70fbc7294e6389e6136c29885709cc30b143964e5f87d2397626186169cb3396443f4e5b899215aa70ec87f1c3a396620f885a9a7334d46fd8d389a57098c2ad8d2a9caf0bec6834e4f86fe153c27a8433073138767278e1c8c53319c314866316ed367e1d18d9e9cab39440878c389ca314fc247410f8a823754196805f1b8a043a0f5c57b03d6394470e4e53813e0eda728c57b0e3e07ac727cd2d1c9b21fc211871483d715dc0f54dc7885e371a6cfc3e31b3d392e2198e2483d715ec0f54e499c92106c20b88c29c93243421088b89c1b14d413746f3813e0fe20f5c1eb0de63832695cd2b0579391e16c8b629c8b10dc21789029b433684486841d0e8d368620b84230e7d07ae379832b0e3e1bcc0f58da11c83010417883449bab37541614e3d80820d120f5c1eb0de615ec71e86f1083a1fda71ec41708461bba707c299054a1ac20f5c57b0de607ac6f2cdcb108a106c4374dcb882e370e210884283d707ac38f86f31b9615ec23a8e41082e37943ce4da3831612141ffc6290cc615920f5c57b1c7a1bcc38f81eb1aaa0ffc6abc871082e21ea6aac70d082e1c3a1ffc2ef1b4507ae18a81eb082e21c46ee8d5510e507ae18a887b10de37740f5854710fa11dc6ab8e25192618ec1ff8e0e83d7370c0f54e3d8de615ec71648fd886e23f271bc541057938b620e842310dd37f61d28e3c8de71c7c3798d2d1c6d36ae71a888297bb131c24846f397ba1c7c1d28d2d1c5a0bbc1da86f30af60a946d5842301461a7a6d5c0a30d7d1bce1778d4f1a5a0c542bd8dab084635543794dab8ff236ac6fe865c9c6715ec7174dab96ee1fe26a7c4790972122a5eec71f1a5a2f7438c8bdd0846353a5eecbdd0e3e34b47198dab0e221b9c721c4751bc936ae2bd8bdd1c66108c6d58e4188ea1e7c6f2c18b1bca121271fc2a50d8138ce38f8d2d1c6538f61d88015189938ee14f87c09c730b9404783b49c6f353c71ac4230e31353e2bd888297bb38b418e871f074a10440858d4f17b938ce2bd86eb08461f52718ce310e5210843a34e318852108c4614e2d9c621c7a390ce2d0842108c3904e318af634b4717ce2f108a10a43874e2f8842108c3834e2d917610a43a04c9389f6355c5c38c929c57098c2ad85448f5b1eb420b87ae9c2b0784662471f9c2a1c7c2bd8e2990a6105c42a4e27848e08226aacd551aad38966ab8b871c35388e0c581890e9509ee13d83be9c430a6440d4e1f895a12dc26081a29c3b21d420b887e9c2b15ec70a4e1b89f6153c2b7472d83421cb2707c2c51c1e18ca70cc41f10dd385e02282069c2b1c7c709c41f1c2310644374e0f84ae0af2706c8831c17105c43c4e098832109420f88b09c0f0eec4d44e0583aa3062700c2990f21359620f86fe9a67198c31a84968e3f34cc38f8e011aca37ec3844d658af60c5438f8e0110b61c240848c8b1a6a10440ea854310ae21544288c19057e18f41628d649c0315ec7004e0388ee13ec6b74e018e3e108c42a4dff85e612426fec6391aad35c62138d709bf70424208853f1ac537d61318df38abe0a3a6f7c27f077d37b602e81749baf107c441471f8af6109c38f8d71021234d420885431bab0afc11581ea9ae3107c3874d618ac203041ec46218c423362695cb5f1a5534ce6998d611a6a37d26b0cd351be5355e23b84fb09b534ce38f8d388e5b157c695471f8e3e34cc084857b0e5a281e50388548e5b107c2138dec8e3f375418e8d710e3e1cb4503c4230e111cb638f872d0aee37ba396c71f1baa355c2bd81e103aa0c7418a87eb11ce151c0318a071bae1044167839b0a7e208c6b1825911c611d46b08c188e3f109c20f8dd5063a35c46f6471b8e3e37ec38d84210e5937ee211842911391c7e212841f084e1c7a6eacdd51bf337cc6fa4df78e6a10a44534df5907e10a43844df3884a109c3834df190be36ce6d987ce9bdf15ec4754ded8af61c3a6f5c2a30ecd354e6a987da9bd313ec3ec4de7890637965998cb09bc7091c1014de1853a1d5a6efc2a30ebd377623c84b90919376e1ae83269bb30d941934dd78822150c15f4dd582120c9c2bd805b00be00fc096812b013605ea5eecbdd040526fe0218204937326e44df856d1379374e1ae83969ba30a9435f4d439a862dea6e7cd55198d3736196835d0689352e6a587109b970bc4021832d070e0d126e4c05f05b1371e21988fa9b8b))) (q (q (ReplayFast.packedGroup 6 0x391a222c329088a0984751427b9d6e0ca413082631c8e18b43f987c308ea095c6d787d10f820e84328827b0c1e37bc5b54eb79c8e0ca41318e431c01391e7238eb916ce0ca413188ff1b9a3ada75cc8ff082e21e4316c3290a8618b275bc32904c23b2a194c32910fe0ca43cf8eb91c863ada75dc53f1b253ae61948eb88527183459783a1086e0efc2b980b105253ade13883290fa919d633a83be9d43075431c85ce9c77061c5994da39c761ab269cc0b105110ca620b83288c2308440398b8084f719bc33886510c2209ea194cec716a20ca47508d391baa042475d879d0a8e336c2388da29a731c7c69c4ea19d423adc3ce8ecf03163a8475b8ec70a8e2ccc43a4ea19d9e3b1c75085470316107c599885a997b32f432d4ecf96a23aee3e9871f82123752194cec716a21c7c7638b511d9e0ca238fcdaf02123aec64543299d8e2d446d788ff0212316419484130e3e15f2767ceb71b5d3b366e687de9d8f105c7634ecb91fe1f7a763c8ff1baa042443c4ebb888e3162723ce471d7323fc441463384b2154c3194e47883e3b1a222c1090a86098c3168c33082a11142238e4700b23aec75c4ec98ac22de25c3c4f31d1a2e1c26e4ec791fe217a6d7cdaf0fa532d60fa85ce990300541a24b338aca2ccc65548ff9902043c47f887a985332d432248ff91fe320443f48ff985223fc6f24dfb80aa186421c4c29985223fc6408dfb1d8b0e8c6e24ec385361d9a614cc81185223fc2bb879f10de218c3ea88810316154421b84f31d6615ba760c437115530a61308c2911fe32046fd4ebf87ea15aa75ec041025d3aee1938ea982123aa275cc17b1d313ade1d2862c9d6b0f8c61f4eb3975a32aa753c3e90ad536262bb88769903320447f85771d4e3acc47f841710ea13cc69c8e2105ca362465f8cd69d673acc640c10f19013ace47f8eb3082e1e72759c8ff0aee2464753841f082e214c43a8eb30cde189462d87d3031632aa759c86110ea1544279856e9d63107c3d647b3885e1eca757c09f1d5b0fbc1d94c8191fe3202755c1cb196e074a36ac42f08661b52753c41710ed246621789189903105c43845cf88ea13720ffc18b03fe173c65548ff8212320447f8c8b074e1114193841491ff042447f862c990304247538c8b088e375413180411c8e3aa4640812a9d4f042447f8ea68c5b04246198415065230ba2e7c5cf0c593aa604d804102593a9e084841518660c7419484509d4b107c20b88da9d47107c20b87e89d43107c3cc4e9f997e147a74ec18b18cd32a60848ca89d370f641ed836b089d3a66094801102553a5e11881a29d2b016c2284cc7862a331a747c05f07253a2e14e86b09d0708dc3b042d5862a0b52740c2370ec9398e11b851c9c570c54172833c8aeb191428d410f8aea2d443ea8b510aea043c708c41f0f9d37ee70888549aef029c13a4c6d802604b22bacc6d0aea04247414d39883e214a636cc6d1d2a3a2c636cd77098a15d40848dfb008235645a2812a98b30b0c62c82be8aeb15d4087841f1d1d2b7e08482631ba923fe2a18dd48c9718bc32245758aea398c6bb887f0aee192c74148c18aee22023d4c4251181192e0878d77099212ec2858d7d11fe226c69c842b084a1ea446088bd16be192c70d48ff872209343d7889d11d22d7c1bd8ad88aeb35dc731887f18da38446fd842b1d06384447f85770aea13246bf8adf16be1e7a56fc57715bd2d7e11b876691ff15dc6be84bb1d0515d674082630ab638ac16182bf1d060e6c1d381d516be0b1425d828f1afa02c42ba866f0ce218e430884dd0a6211dc1df88fe9cc704247088c6c95bf132425d8569049a142c56f4c6d821e215261bc6470c8a18e4597856f0aea14c463642558c8e191431c8b2f186e095473147e18842107c3f04e8d89e6154c2b74d779aee3a3474ac1091a7237542a18e93882a3a461b383269a73042469c84129c1338746438b769137382444d48d9882e1f4a44dc8d90842105c44d48d9913a106c46c4e8f882e214a746cd771d17382408788531d13106c41f4e87897a12326f0cde10f8135660208d589d0b01041798dc29d071234740c5411ba9243620f8419121939fe29c848c9cfb39e473dc815052a1dc273cc2a305321d626bbc57d05e635da73bc2a30d4d35de24880411aed19ae3358cb09ceb0a8c3b04c2f86ce11425b1c12918ea03d2087cc5b185e043c1d28d2d021210541b38b62821f043c61782ef0fc71f8c3ea4e7388ee13c426e47c38a9a152c3e146f387621bcc1da4e6f896612b40cf851098b709846144c2f98b630ba3f9c433085e1fca62dc0a918b530be73783a3185d01d603a82bf1ce3052c0944e6f9cde0fe46954e6f813e394672883b48fc7108420b87e29cdb116456b4e6b94ae2bbc22c8af29cd339a414b82a10eb139a635882950d4d399e4098811198e203a6e6ce0f1b9a205203ac129025a01d40bd481b8842105c40d4dcd852e1b226e1cdcd0685313e40582970d7d043e08783a502121054696836716c6313c6ea4b6385de0c9a5aec4f319ed101617a8e20821f10140878de505de2d745b18b3a880b370c1778dcb0809370e73384051b86043c02083429ccf105c2024e45897615aa649c53f187131162af81a108f212f42574a4589ea0e6248cc43310c11016437840505de3792202c87f1cce324c08784051bc9) (ReplayFast.packedGroup 6 0x74c0e782230356092c246847b0a820054009810f177e3c0c29783050a82043c68183fb1e060fca785c2f517b93c262a0853905193c1e0a3817a9d6f3adc44148af8a8e22ba782c15905ad3c0e0608c43180603ca5dfcbbf1c8604ba5dfc063177e04b2780c55f09653bfe618814b02a204aa6b9c0591ae53a2e0a381129af3098c7644d4f840e082412181f082d33a2c77c8e8b02d23bfc1778d4f05de14fc6bc4eff8af63bfc75b8a289dff3b6c2bd8a289db710846ef4e8b9d1615ec76e4e8b9db6097c76d8e7b054f0a9c3ac829f0d4d0a9e1538e8a98b3052c62c4edb8af63b6a6efcddf0f9936e66dc87d29dfb3b645144efb8876317a744c4191d11330e04f8cc29df302ac17a8e509de313fc274490d9a7a3bc2461c90d10bd229e46188eb0842229a461c41f084a230a77bc09b002d2c165828ae4957f005413b4a7982b20afa4e7c9c5157e27540fc8a80938b27140fa81fb139d27164e281f714f13bd654a89ed03f62b6a779c799083e1e7a584c61b1746104a582cb050ada2c22778c4b107d62d32777c221044e13a2776c22103d13a3e02b8e8e9dd7053c0634e6d9cda294a774c14f018939e611581f083bb13640ee4169802605a473c8ee781560ed4139c54304e53b8e147828b02aa031a73cc1690026123c29f8d4f876a027c565416982d2004c01f857b1232043a0b4c57b02d122be2a888ae82d3004c677801302d2246623d848e82d3241401f80131a9e123c29f854103de2b2c6a88169123135460608ec9188632d611781a4959739e465a86ad054e1d5a0b4ca29001605a248cca2907e6112448c8d5115961e9c771889482d30fcc0b48e79196a354421987d082d33b1c20881691dcb30bc20a4ee383b220ea2f6c0d90bd93b862238edf820e10426a8ccb1062e196c6f48b2f1aa20a8c70d876a9dbb375c42f4ecb9d961d6276dca291db2107c42f4ed9883e39d276bc7d11dab0a8c3b14e759cea1f3a769cad1150e07d45614ed180b2015c16b4caf995e12320b4c1691d9f055c07c4ecb858e1d72763c121024603ea75cc83b058e205275bc421109d37a66f487da9d672464514ca290fa904a6083816902512dc61d0843716e13aa6060830307b93a8e02283409d4303041444e7b813a09da36cc54305151b5e0b7846e8dab1b5436c84370dad39e63ef877105421b2273bc8150ee20a6c3644e5590620b1c4024e479cd21d5a413c547104d390e02d805f02f538fe0a684509b4b05b46d24e0f909e37ae212885e9bc305340a9812a996b0a9473b4c5b85461dba514cdeb11050b9e1bc82e6944f38fc3e949378f820b1c3e349058f6a2412173c2e715fd241673d87de9197079470b47bf83ca13a4276836906491ed673c8de08ea313cc1cc462d96960d021f5c55d095d0a4e5148937061e289a12ac25507d60a4c2a182630c5a0ecc04f8cb487ab0f6c5fe83d48c5b095408783ed0526098c1f58c5b1c1e043c13188ca8527043c2bd83eb04aa18b44828e470e3e390c61f83b3076e14ec1728cb10cba196c3128cd70906121c67987b510ea11cc0c487bf0ea206841494e4384aa0fac7238e4304aa027c7238dad07d5390e04f82a51c861aaa482ce470c5a0fac12a810f1c1e2d9c04f816f120a31d40944e478c5a0fac62d82550fb611d472383a307620b946f3462d84aa043c1f683e107d639543168dac9cab095408783e107d6316c3ed8e478e3e1f4c7508e3f886e1f4265acc5b11ff383c6d1462d8e3e0a9465a86c70d7618b435548cb87da368a307c10908290fae47f83eb1196098c38f860e87d709541f589118152233617883b69197095462d83eb11fe232c5b38ecc9197232c4668c751d9a241604f80f4919b38fc09448cb821e05bc76643eb821e15ec1f548af8a9e241222fc05900ae0b621f5cc5b08be095408783eb04c6391a22fc255021e0fac1f0846908be34b472088cb10f2106c3d588af0c5a2332465c9110836232a723c3ed1d991d4e0c581890ea538fe04f8ecc9bdf11d426d4c5b98b60952149c5510525183e427841b10f10956307825504c2098c6a0810f0af6391c12a826304c2150c30785631caa30cc2158ea11bde38fa750cd6d0fb9395620c8dae9c8f183c12a826104c636ca700c22505b135066a087da84ab09542bd810e84ab1c7c3078cb50832216c12a879891bf237c20d88a4996b21d443b84f316f632c4162865d1d420af21cfc39f073a2182644c4f3191232c212ac85310ba09542a384f319622ccc28e81f51ca9183e65a88ff1c02183c71fc10f0a8604246198415087a0c9a700c2610fbe217c61b8def84c63aa46e64d6f89e235ba645c43b1915362e3128d8a9a8f0bac68d4cb591fe217c38f8c37883221e2413c5510aa6209a47fc579021d09562798c3708020952316c4f30aa210dc2b78c370cde3acc28e86391969184e31a86128c1f183c20c841b114d183e470842511710ca61758cba84f70e2c1c28062821f043c13d887b065209ec087860f0c591f0e71f87d68c5b09ec08784170e3e21c2307c26304c211166a387d6865309ec47f810f111509ee222827b0652098c47f8d9e888b09ec19482610fa909ee194827b088a391c1318d40888b0ca413d82610fb509ee13d8e470652098c47f844516ce373413182610f822d9c130829f0d5911161948e4704c6111470084451c86)) (q (ReplayFast.packedGroup 6 0x84c4ce84fd050e12544cb4457837e2652099c15b004203ec02d813313420f34180413382b60084043899b038203ec00c8033019a01941a882e11fc616242c685950bea16d417e83b91fca26745008c7513223ec409989a908ae0592500c279050e3f744cb8a0103313f9609b82110b253f8e4cd80cd00ca3f6a28ac4e30a29085e01882170b2d3f8626b85c69f5f3ebc4d3434986960d241a789a1134626b47dd86609f5f0d1c0608faf134a0d2c7efc30113413ebe1a380c1017e0c044d083571f5e26a27eec287132e02fc06680e901d6264c49081b900d20d8c119827900c602144cd820f1f12124c4d585210a253f6e7b0899488c303c4230814d1e913f660dd8994978f04c409a898f01d62f1a7ebc287132d3f560ab80c69fa73f444d04f638416083c1098997135a071c7b14fd186163f127e7cfc719093f36065898e9f97071c2fd444b9f92266c22580f1134d3f260e485fb9a2a269a225c07b001e267c2258995035e265c0e3802a835f06bc7d384950bf62e246734fb799ca266a225c3b91f920eec22589a7135203c4672836113363edc4d24e078772381c2258fc9931e05247e4444b87720eec4d389a901e2003c230844b18920fd27e4c0e7018d381e1dc805f06de26a41dd89a7131e03c4063459980f61664031898f029a381a7dbc9ab1f6e34527e3c30f061624847e2c00f133d3ede7db830f12413f0e0e18b569a0300c4680415f81c23c442da815f022a3e2413e899d1f8600c40178999192a26427e1c5930b12344a7e0c031006626644d1835d18fd3e260cc85f51f113efe0d789949bb70ce46ed4fbd8672267a205c40b16b104f60a2813d1352102c4c84fbb894226aa08dc11b131d3ee60de89949f6f084c28c81ad00e6071c4cb8995092a339c5d985d5047d3ed61e489a69f6703ac4d34fb182aa0c3c4d389a507920d847d7c45d08a13eb60d889949f5715b44ce4fa9879a269a7d3c49505ba0d6417e4fa587a63e8e2b689a8807300e40974fa19f4225e41878afe9f430c2c1868980942b1adc3e682a5109d0f2e40682c7106d0f161e583c50a891e563c882c70f2925264a480d914293e7e239849a8bc301a42f04f9d81aa02ea2ebc00d01e9022604485d69f370d6c2c94f3189fe3cc253bca77037e25a27ccc2c302a20af27cbc41f08461b827cac7571c461da24bdc30f061625ea7c9c57704a125ae29e8541095924a60d081d0924f156c2b54925924e25ac49281f5125125ae0fb81f912a1253e0d084b30a820a2a493c927129e07ec4b54e2d8342091c26081cc9a1b0bbc6868c389a53152c1ff483d8dd634a436f43ff87fe335a3a3c735083e1d1a382c423083e1cba381c705083a106438147058e0a109c41e4cc9868a0d041728315199135567168d549f230c7421e840e9f1f12dc5a684e69f1b08cc2744f8b885630d276aced510d92e365c684829f1316240124f878356072a37ac735012a1bd27c2c077025d2dfe0398b7e9f0711f42744f81848a082278cc2351e313dfe1e38b4c99b70a2c147815519b6031a198c4150662103a7bec2ef07613a7e74f84869ef70c8469b4a7982a629e25e6cf61037a2f3233ac56101820f6a2b9c5510cea15ca7bcc3ff19b13dde65683e11eeb00541d84f73858e09741584f71818203da778c47d1de13dbe27a854f07310e261c4833c9edb13fc60a4083845a020a36cc53b0db128ee018802f14753dae41c82c7101d3da611781a295470d7c18347c58f8a06c40dd8aa28f8b2a140da8a768f2706840e6478d8f1a1f140c287928f1b06240c3878c9ecf08cc2884f6581ae038449e4f63894606925e6cbcd04713d860de80249ebf02141ca4f5d80ae017c1ca4f5b862a103a7acc031005e26d25bfc21316fe32822e3c99b132a171c4cc4bbb826a2eec05b4b81806208340fa8b809eaf01fc0154f5580fe0e5c005839106ba0d0a7a9c2950fa93d4623c84bb09193d3e11481a29e9b01f47a5c22304a53d2603d817a8cc30d941844009800a00243304f478d7605743854f4599da123a743c4791d0d3d0e00581ca886b13dc21a856e835308c40d44f4190060a643e64f3f818203e279ec54109193cee2a484fb0add3a4e29f8e9308213ce62a1853d07b13cde2798d8b19553cd61bd82e9197f146c65f84829e670ffc243411d823a125a798c47d095d18461a681450c213cbe162818f0515373e31a867285ab0b546e74f2d86f63872795cd5f175a319a794cb2d03993c6631e8f189b1b363426d4f2783ce07840874f25894a0c0a5f0c07f02b22f82791c22900c53c8623d84e8984f11f461343bd873a0ef278fc30d16013c76215866a81a30344067894a9e37150429c828e9e33173c0ea82029e2f309c0f28e3698cb153c6324ca18426328208dc28102353c5602283429b3b138c6ce45d78036175a609c137182504fe017813e8bf3006c2fc4f1384fa34625d3c495193a2e9c0cc4f118b1a009209dc02f02753c3e12381d28107020c5da4f0d87da0eca785c4e91a7a12da781c0451c4d341668289889d9b0a943ec4c43818235842a18c429b673b746d9841f1b3d092e1798bdc82d305a4263824b048e1244744c0130411092e0b48f0b0495364e2af81a11b2537362638c24849737741254da39d12210c21288529b3f367c3ea4bbf9d9a37346d1424b8af605a42638bdd001e) (ReplayFast.packedGroup 6 0x265c1418d191329149e29383968863052c0aa899301aa263a061cbcf132902e623e84e3095d023604680b91326020c0a48ceb124102e606180b901c20236061808d0861166602f8057072d0236046846180de01ac199c99301062482046c0c3011a17542c58b9501730ccc490408d846a166406184610c0e02344d0899503a612945968999041a2f52046c607194a168423080b9133a084411c8921046a32942f58599018604c44ca81d305be07d413f8999131e2cb40ab84a3011a26a205cc13102aa05440ac898f18fa02e44d44ca58b122e54303892097df08340fa8bee972b030c4d581c5133601ac7ed4599818626542cc84308d5307144d546198292051c4c78b9513211666303892104f21184098806b004a16242f585a10b320b7c4ce4599829605540a889930b32263a16fc06b04222f3416581f303ea0b7a303c33301850b7e4cc82ad1a79030e16f80c31242181c05f80570055030e16f81491326038416f8149132601a4230805d004a16342da81a305be05244c981571352118409880c3017e1aa4219816485bf186465289ab0c0e381c4d6898f1f8a0b7c4d04fc580ba3f0e25281a4994b263c04180d713251866652898f0c32269a652c993029626740a689a91c0e023230cc6191c0e26b230cc92117160354230861900d204c47e18025000232927e1cd150032118409880690c3219a45be8991043e05444ce4fb781ea00aa789c05f060111862e98995037626ac230899a88033edc4d542df86b2003c4cf8279061626944ca840105be2672703c05d1fba069268ac0e113260524675c0d9131d31de4c7814917c303844c94b8b86b20d6c1aa89a113523dfc4d149478b121684606461984f2181e02e81a28bf709fc4ce45d388ae24822d7c5f9173600c4002899905fa124c6534599852226420adc15b01622674079827f0d61163e10c89ad041a266c7ee8fec88c3118417189a488c3003c4cf8461094a0c2c4d04461838633aa225c30f134110c64d581c5133510061178083132604d40078be1133e26a416e81a50776124c2d780ba832709fc0bf81b10436064c1c1c5c117662d4c2cb8001016d0b7e7e2827f0106264c162813501620b9416f8b6f1e1226ac0e382e313360844247899b03761d5c33f801f1f2a1da40c582011716329c1ac84a313590b8e0e3822317a10b7e7e1899b03760ccc3ac40e788ca1142046c56d1359020e4d580e713420234041899c81cf039c4cb819b838e2802073c0e71a2e26b2073c5fb033626740e4899b04fa039c4c782df134d039e0cd899d0292039c7d280c681073f2c4cb89a701063452046c44b135a0b8c4cb808d06c608ea171c2e30667071c4d542e3845e06944d584a50946268422589ac8337066c04642df8282084416f892100d6170c06c81c1132e163c2f78585059608e411f82ad03e6145c69e899900622e841a384f7135a08c4254851285bf08d403d80f108c200ac4d482df00be15b418189ad094212a40e642df846a15b44d6836d1802345c031819f039902f63688994810726540d68f13176617542e285fd0b8218645a985bd175207244cd827d0436112c4d680bd133208b4041805f028e05242cc8fd71321020e041823b9fa2269205ec44b135a01ec4ca81f518f208ec11c84d70a2e011c02480731c0e26941b18397168a142c28d84551352124c323843905fa18e420082e309b5023603d814b011a268422589ad0466018a046c07b199e26644ca85fb0392266c10a817f035a063c05e81930b7a2ea463c84d70b82186468b89ad09b2268c5a78b4d09863fec0078b4d16b20e9c1fe83b9169e124c7d48947131e02344c8840b13520f5c0a180f107f6115421c419b8336265c0e384a518ed066e1b2835f06d60d1c68b89ad03363f244cd419b843a26540bf818f003a268c01989a9134a06d40398519001e267c19980bd032616f42e28bb30c06181c2cb82df08620e0a05ec279132e0a045f9898e800f26b42b68ff88007050400d82830006165c2e98bb3000e066a001c001000602f27fec03115fa2652046c19b0b4e02327fdc9ad06b20d6c4d08ff993523fde1e389a69feb145c28c839713493fce09a81370367263c143899c8303060410a81b303293fb6032807d124202044c98fed132e035409a805b00b23fc44d081a5035606b413c80250b12168405d83b906113fc603e8921010a3fbe18789a49fdb04d410a85c29fd708340fa8bcc9f9b0ee41dd8fcc9fd316847f38279050e263c06c80ba9fcf2cb47eec4a313553f5e046898e9f63170c4cb4d25877208747d88d2513293ec62e08b53050202ea5d8c007032928062528c77060517ce03e8062871f0c3c4d2845d134d04ce06680651352269c074899302720c3c09989a508aa02144cd899502ca2ec47b04327855a05f608a810c826705f44d380e9132617d47d7801900ca0c3418782fb133e26944d58085133604cc0e089a314020ce44ce83911fca19fc260869482fb26a47d7801900ca05f418789a5190a02144c98327133604e44d1803319363f941078fd7133905f64d4817d08aa05cc4c9813908720ff40b9899302720064032805b061a0c3c4cf89a5010a2cdc1c7899b134600cc64d81331fca084c249899d170a26b2193c5f31f5e016c186830f133e26944d5808506720e44290899b064e145c4d684d70ada)))) (q (q (ReplayFast.packedGroup 6 0x11640b285b70b6216142c98ca1006200040da89991776265c13c8f4e811b020c4c9801f134a01b40d7898f026a006c04689ad069e035c4ca813b134228044cb8281043a0e0c368413b803e08ea046c01f134a05fc7e9401f8276057c4d681af131e020c4c9807f01ae007c4d4835b132a04d400d804d08c23d8c16e808d038e265c14086d103262ecc4ce8fc10b2d02360af89ad035e263c041899301ae2cd4500808c85bb3d8c230815f135a06bc4c780831326035c00f89a906b604d44d083bb001e17e44cf8fa705ba265c17e81c7092616bc13c81a6835f170c1dc85ef134a057c4ca89ad134e03ac1e68ce51eae003c4d0899b038e267c0d7899682cb11840b245ef8b863ea47e945c3809a3ecc063413b8276266a2ddcfa9018d16b609c89928367050c0a281b28b5726ac0e28fc28b4731cc4d3457f80b226ac0e281a48a433fac4cc408d811a265a10bcb4f09cd057e2d1899b135614841b18373042e321403f8993124215fc4cb89a702be083c070846104f216a62dd899482bf266c4c98921132e16a44c7820f03820064230804d018a302406589a907d231dc09c815f0926072c26945a9850218fa2bfc0590a1d085e10b89a68a1f128c28942178a420d8c1cb899b08c2013422e846b1352264c63b81390a1e265c00e81b500c608cc116899d133209f42bf82168237046c490450f93361184026823109460694791850f035a3f822d1c9ab0a420d8c042839708d2269a2c6c2871f550abe02683b902b7031c07489a68263044c4c84103810a04c2024c04d0092089c5f14049932624844cd85a7068e01342d58997009226740ad810308ba306c2e18512820709e44c989210b4e01441a3804d08a2113c2c683b907fa31f44c88f9d0b4616a42d685ef0b0a040c15782ad133207a40f981c117e1056e49080d502b516361a3804d0b1a1142024c993124216ac4cb8347009a169c2f984510092163668889a306a23fdc4d04049809a0d1c22883b901aa012463e864316a616347ed45f3809a117460d8bd70b87128c50645ab8092014402985c28b4f08c411989971a1626722c0c4951f7e0022255c1430b85002660b800905f9129e25289aa8873267463f899888630a044cb44079e4a26aa199c333060510067e789928667129c255854485c7264c09a8c0d016e267413c845e83bb05042c5801b00da085c4cc85890002164c10d8211132e266c0ee892105c61aa465342e38952112a0eec1c31fba329a0cbc30f134226ac4d38ced094a0f14182417f86da013411385f2827702140e4802b019a007c4d4804d026226b4007899f132a0b8c4cb817f027626845f382251f5504ee066801f13523eb45aa89a70b8a03ac2fe898f07763e9a098c2271769030e10c81dc803f01544d0808313260d8403f89a7178e11741cb89ab0a5a26544cd81bb0106264c296899b00de14844d6821306b2265428b807f003e013406189971e46266401881f5175d030e296899b0a4226b4109899500fe020c4c9817f00de01345aa85c1176616d42ea8bef047e26647fa8c7f08aa267409b816480ab0dac02a408d8106264c4c781351a49013602689a90186268402f8055971e269a026c13b124201544d2806d0186268404689970262017c1a68197019a26541818493009a2bf4200419780aa269409d89210106264c22c834d00da02344cb801d0262065c4c78155029e26744c8821b005e16020cbc055134a0d3409d89210106264c03680c3134202344cb805f032e05444ce821b05060ccc2498307169e0ee44d180331735065e0468997027624844ca817f132201544d28083132611641a680c3134204c402f8281172e06c42d485ab171218740cb8493060e2d3c1dc89a3080e10e209dc055134a01b406189a1011a265c02f89a713560c0c1808d2f092612841dc83cd135226b44c78c771a2a0874001813b133a05444c84333811a265c02a89a500da086c06189a100060ee4789404d80aa269403680c3134202344cb805f005e01344c8814f02a2263c4ce800307720c02036c06d00e20cca061c055017b3f1c4d240559356030c4908083132602344cb80bd1336083c0378054817b01740e48bd080ab030c49089950106264c046899700aa035c4c78155029e055c30c899d132226a45d9802f18ee326202ac08d132e169c4d48c7700aa00bc0008991029e05444c7899d08620a0c05e45a78b4e055c4c745a782a626440ac899d011a265c1418bc3017b169c04680bd132d01564ca808d132e007409880550b362d4c5c486190c0e263a30cc08d132e05544ce827d0da1181e4ca808d132e0074098843118fa05440c9899c886302344cb813117f5030e04689970c0e26740aa81510862263c4c880c316a62e5a061c607133a10c40a5899300d202344cb858d0185181e4d5808d132e04c402f80570436181c4c7814f02ae05244c889a9132600bc0348619172a266c2968ca50b62059422a8396994b02344cb801d0262164c63bc35b06ae26b45eacd1713412e5630c8607131e05244c98069029e26440178157135226ac04689970262017c02b81b7172a059422a8397011a265c10d801d0262145c2908653135a3e6c2e84b958c32181c4c78149132601a42da8f108c3331dc303cd15011a265c141821b0262181c30c899300d2170a303c08d132e16a45c481b9011a) (q (ReplayFast.packedGroup 6 0x31c066801f134201a44cd806d132e0a1c4ce8fdb0b1217ac0998995019a09e4001805b0036248402682df1fe6264c0b9845080db007c4d0801b12420d6c034899b041e006c49081b7009a032c0638279000606642fa85891fc501a600f89a11fe2000a00fc00300b60c02001c04d00da2684001806906d626a409c81431326263c00f815a80d3007c0368fde803f000c03689a1003e263c0a18ff8803f01b4003cfa91341000e041899900da2684026800318fe018c180899d045a001a001c01b1242006400f846100d2265c107806d13420d944d181b706d626a464d85d1000626941b6866d1359020e00189a5016601b44d0801f00d2265c107801b124206dc2308019006234042498c010105000e0af806d13420d7c11d8003134626b403689a106be013404680bd18fe266426c8069132e060c059801f041e006c49081b7174a16f42e28ba90c0617c40ef84fd055a145c1ca832f06360ff407f8130811b000c4d1803300da26841af80b3003e01a44cb820f003624840db8461009a030c680808d0871030e03689a106be08ea046c0b3003e01a44cb820f003624840db84610032013432c827905062df4046898e817b26741af804d0282051409b898f1352264c1e980e6800701b44d08b4f092626b405e899d00da26845a680b3003e11840348997041e0ee40018fa5131d02f603689a106be02cc00f8069132e11840268c7f13322cd45a784931ffa269c1e68f7f131e050c4d440b3934e02cc4c7834700da268400f801b124201345c589ad017a26a41a68353134a268c5ce8b4f0b4e14145f68992817b2e2c4d6806d13420f1c7dd8c8c816701b44d0804d0b7601b44d0804d1f5e3ea4065406d809a01b402880bd01860ee40638faf019501b602689a7027a01b413c80b3131e032c06283c901d216b44d440b380da01a4218406d827a3f1c4d2801b1242007c0348997041e06dc09d815f135a0c344cf81990b8a17c40b2806d174e268c1ae8ddb05ba135c5fc406d819a01341dc80b300d9059603489971f8e269409d801b1242007c0db820f033217d42c48461004904f603489971f8e269409d801f041e006c49081b708c2013405e80c30772032c0638279019a3e2209dc4950235030e09d835106ae268c06189a882773f1c4d2801f00d2265c10784610b02046e0af89ac81873f1c4d2836100362484186838f1f7a0e4a05ec01f00d2265c00d811a80db031c4c740698036248403689a5089601a4030840680db26ac0348229133208c44d6801f00da26842528b4f1346136405e406d80d208a44cc8031045e267411889ad0416007c230801b124200641ac806d0186268c6ed8b3709ae04f42cd89950b9631e2061c0690452266411889ad09b2007c05ec461046a3f642e3406d80360ddc4904069803e006c490804d00d226945ce89a3017a26840e0806c817b01a44d2804d17c901b603489a5003e013403689a906c23c8c4cc815f135a136405e8361003624841c78396817b26642308517047a2652036c069134a007c026815f134e26b403681b30272050c4c9898f01d20312036c21305c20d4401984610036248400c804d0b2e17dc036864f05fa263c2c68fcc80db084c23080330036248400c859d0c0a19342e88589132a3d845f0821308d608fc28b84f107220cbc18c40699356059400f84610036248400c804d094a168c4ca89a9037a0d3403489ad042606ac0d989a7169e268c0198ba1035e2df2034c04d06da018a00fc99b00d2007c09d8996803f006c49081b9132a02f44d2899b00d205fc00d8921009a007c2c485f50302339c4cc89ad06da2f7a00fc01b124201b40268bcf019a036400f89a6817b266c034817f1356006c490804d02be14b41af89ad17be0e5c4cc8219017a265c0c180c3035a06542fa85891a2611b44c940c3809a26ac034835f017a265c5ef8999030614b40af89ad02fe094c126822503e626740c985bd1752030c0ed89a313222d3c4d68f8308163e8a0c9c01b055e248205ec1c504463f0a034c9ab017a14b40348997038a3d2a034c9ab017a14b40c989a10036248403489a305ba0dde186899e85bb0ce41ca4069817a26ac29681930036248416e806913260e5c23589a685bb00cc05e815f135a08744d08359135614b40c9817f003624840268fad072e269c1c7846b1352264c09c8659001209e47e640bd817a2682157c1b91749093e7a78206832726840bf824f00c2064c4d5424f80c226ac00d8921009a06b40e28995132e093c4d68ce70b8a17d42fe85891a26264c18789a517c60d744d489a30c9e3274157898e849f006c16e892082ff006c490817f132e093c4d0835b892a26b416ec15f1fdd093e249824f089a2692127c01b124205fc4cb849300da08ec1b5836d135226b410e8305134e0f34255898e8477124c18141af819a007e00f898e832714ac129417f892626ac0e28223194e05fc4d2852d040e093a0bfc13b02cb3f1c4d0413b844616aa046c0cd0189006e00d89aa81072dfc4d6401f879a031a00dc083132606bc4c7801b026a007c4d2806d011a06b40e481c71336265c4ca80d71ec60a0436885c117662e245a985b50baa02dc0b2823f00020ddc2cd408d811a26b409d8bd4811b023409d89a0811b007c4d2834f011a266c7b1806d0106264c0d7898f026a006c06b80551352) (ReplayFast.packedGroup 6 0x12142ed820a850b1f744098299112d0a0e141891d09f6247a141c4f309ea246a137c3630a4d08fe23b84fb093108f623e81f0847700540088ccc845f11cc6c08dcf1a0d08a62798d8b19ad087e27684e7045a144a10ccc290a35085627a80bc84270e947bb417b810205ea108c5591d4d082e12d826e83f70a3465a828e83f30b9471041f7858a10ac62141df831618942ec8e0d09090776027853f1875076e0ec8c1e837b0b9469441b38122025438441af874a0c8419841a9894606a20ccc5551946126a088c10d0222054c207416180b237b209ac13502c1065e5d68cd6832b13cc2e7407b80f6333a0c9c1d91ce50606220846f06be0f720bfc2fb1a662dda0bec0a504e60eca0b2c4dd0bce0ac20afc55d03422de475080c11af2150c1ec83db1da20dac0ac8063044a056e01381ca828729dc0dc81b112b1050621f8ede827b0794103413b814e2da209cc3a31b2504ce05f82631b0904c62818bf682370bc41da40098012275c4e381f513a503fe29d8543051903ce17d849c81cf261c4c5856d12ed030e7d0831112f902f62398cbe817702145a140b79eca2522059c2e507fd02361d18f7c81070f9461f406d89e2146a02ac26300a901a617283151e2901967c1820309de330202acc330c1e29e4617405382b21142028c1e509d9013e19084ec809b1d1c213842311d5012602082f10685007e2a085390515006e35882c70d6900260048ac103f22a12004c1fb03ee29ea002c50b0a260da42764003863e3052000c005131e013c2fd8049132e007c002898f00362484004899301aa000400180650b1e00944cc85890b42013463e82e2809f006c00480010006013c4cd80870426046a027c049132e0004002898f0006013c2c78998809f013c4ce801f000a263c00d89210012264c06a800300ca01343348990809f000c04289a5003e00144c7801b124200244c980d50002014c0278065043e26b4012858903ba33e2026cc95007231ba024c0090002086c10a899d133201244c8812f19290126002898f0502000c00f801b124200244c980d500ca19a200fc01b0ba500260018c8500362484040899b08960004108899d041a266410989ad041e265c0278005131e000c032805b00362484254830901b20ee47ed8fe90b110006002898f0006019400d892100020144034800900923212004c0010036015400180870012268c4c9801f134200144c78921009a265c03685890b4217d45a68b4f0772124c5d88642801300144c7801b06aa0d4c004406d932600144c7801b124203540018065004901364ca8005131e006c49080d500aa266c00180650a420134000801f1342129c596406980aa3f644cd405580020144002898f0006019400d8921010a2694024c0491f6101360008279009a265c02a834d1352007c4d08ff706910156002898f0006006c49089a5190a02144c9863f1335013613c801f13420144002898f0006019400d8921132a01244d28c85010a264c4cd80d51ec216242d080bb07722ee44d54049803e26841a6834f135226b425485a2803f00144c7800300360d2c1ac8357134a3214004c9ad009226a2000c01b1242115c002898f0036248406c801f0012000400180650036248400cc01916f90006002898f0006019402c801b12420134018802f009600044cc8991004a0ae42c485a105a202da00fc003000a263c09a8993190a050c4d48fc700aa2682004c005131e000c032801b1242267400f899b0102264c06a8009132e0a0c2d44009800a263c00d89210006007c4cd808113260354004899d00ca01a432b80250002251a034c1ad16ad007e00d89211f7200144c7899d0282006c4908019000601945cf8995133a006c4908005131e036400d8921000200144c781410006019413f8082801300144c7899d0282000c032801b124209e40048997003e00044ca8069134a321404289931336035404140698006265400d837300da021c001805b1f9e01a2041c0b717223d82036c005131e000c00d8921010215fc4c981a101aa03cc0df8678803f09e4002898f0282000c032801b124200642c985970b62169400f8005131e050400180650036248400c804d134a3214042899313360a446098991064e178200fc005131e050400d8921003e2e844cd4069880e268200fc00300ca006c4908019000a263c0a085970b4a09e402680811326035414881971322098c0be858280130014003c18f051100160018005010a269400f801b1242269c1e6844a800b007c003899b000a265c00f83b900123ed44d44009841e006c49081b700060d5c0048139080100260018065003624841ad8008800b266c00180650036248403689a1000a16247ed80e10801001603689a1133601a44d5804d018a0a1c4ce8211050a007c2b083b90106124c24f80050a8a0f3c4d440838036248402680c503820a1c4ce82110006019400c8995134e2f244d4835703662e0464d8999134615b428a89ac80db013403480c5050a007c001805b07a20cca034c01f000e03344cd800300ca006c49080690b123f6a034c01f018203344cd83b900d226a40368213041a26b47f3899880db006c490899b000601940028493165a14844ca400586ae165400180650036248400c82fd061e001464285ad0b2501a6001801b1f9e302200fc00300ca006c490804d0196))) (q (q (ReplayFast.packedGroup 6 0x207c210882a815b02b408d499590a2109c38548b5884e216a0cfc19f04a11dce20e842911691b4e369877d08421dca47ec7f9083e1fb23f3c7e7084a1fb2474c41911f91d160528cac8e8735d40aa80f88e631cc420f84270e851cc647284230e611cce3a28733084623a23a2c41f084e1d12288c3630a211d1e6e38746932700fc713410b8216264c209854314f1264e0858414904721ec387c41f10ad195e32b870f11751f9640782990fb11f863f087eb084a1f9240ec993103a109441149938842107c40b49918a860f524c7c0a704ed262e35f8983883e1ae237cc6f9084610a440e429f92960a7c34f84270d71252e37b84271009238e4a5882308461bea37fc4290dd51be637c84210dfd1c1642384290e21193e382864f11c51b963728f970ef9123624685411aed242620d8421121122de01f82088e7b091c7948de28e4f22dc393841b0e7922de214841d116d25fe056827692f7151c2b8496b88560dcc36b46e5884e107c372494f85321baa4a5c4271ac9252614f86c0928f0a643eb49438faa10843e647b7801604ba3d6c05b04a10d261a487ad08321eda0d2cca703491bce6d2812e87bb0f7437684230fd507ee2a081fa85a30b4437944df83b2076c66e84de914b1b6420747f18fe222f421288e48f531ea4474842111491ea620f87a8925b10ac7ad48fd884a22da3c4c48b0a7215040fd80c700ba055447e41a5834a088c101477f8f12107c3bf492198f62c7248fcdb50f9d24760518f0c9237107421488b2922f27b4524811914cd23f60d2801e91bb02fc1678288919b3a440f548b1801e03da450c00f0921168605185a0913f0f9404647f780b6017c0bc47f59d9a1b0a3f9c417083e23723f8c41f084222823baceeb05111d1e47e89068e1f10944714701874e3b8237ac1e909d51bc607a800d01f112b678484ac8da7107c21287748d6b015c74a46af802604ba354c00d076d0a3e074828e8d4b028c466467988a2054c20a428d84c60a3415f466d9eea0eca334c2470399197e5e081cc87bb109c1ee42df82de0b7a2b9c43707420a2c14782c5016215ca32cc42708321cda32bc421083e227a327c705084e1d020bec3ed02f919361f08c048c8710ec26c463f808a04aa30ec1f503290e36279838c8c33141c284806286cb141c67183651829183e0528b6e8c0f090412280628c0b01645a0417580b6017c0ba45db989a0edc2d380130bb5180e1908ca8864f0c9c5cc45fd80ee094a2fdc00f039d04e629f813882a30544738428d9dd60a322fcc10d082517de23e8f0a871b161c78c851c806f30ec61a8321057213ac5a4838d006e0d022f9c1e51c6e01422f8ceef00ee0942148c29116b517ae2f582b9187517be1b78bea8bd70c8402784eb08fa2f5a2f3cc351ef614fc190804f192a104a2f0cc5f1dd2334a2edce8b025d145628a81e500a213ac2a08f99020509260228c5104860924635812d1aba0e1c751831f06ce353c5b481ea8ba7020411082528b9f15946438cb88b970c3455545c788ee35ba2e2c93f01c2285a2e1c0d901ae252a2e0c4731bcd059e1628f1c82c706fc0dc8a74808f059c02381628b6f07042db45bb88e60bec2418c631a0d16de0da89628b6b070455045b1836a25422d7c0d7128516b613f827d143d137626e8aa68b5733d429f8c348b5313a4087458d8b1a288a2d3c01518d90aee2a282bb03d1026604c89831e3e2c422d2c5410a7a12cc74b896a845b139c276822d03d1026604c897b12fd168e1c3838d00c516861778d0e8b3f0bec58d459d87d2156472d45038fe6140c3fb459b8ada2bba2cbc877110210b44354595805a00cc4dd459384fe2bb22c7cb0f0a322b522c6caf307762baa2c4c80710da0a743b14585901a222c14e87688b071b7c37b829d0e3116060a581788aff361c03084aa8abb11ec04b821e8a6f0054247452d8af21c3c296841f0e1114b62bc852b074a3552295c3ef01460eca043c02902e6021a293c8970a431b1c15287dc81a70364069892c81bf27cc06f89348a2b079410242fd8a7e0bf46cd45059afa245a281c4370fe913f65bb865f1ce510062008b4689bb0a0451244d9874e0f6226bcdf7084e109439444ab810a0e5a254c031005a272a253c1e51e41127e29e8541095d11ae1a08013067911862398cd088af0c8460a444b99263df2220c3a1085a14da21cc2951009020e05180828863003c7aa440b9b621f4a203c1e309d5100664f8cfc812f142460a40938e020b1c37b4091812e1bd404980910fe1025e36986a5012e1aba1eec41f0de10f6e4fc80d1142d0f4e6b88a0687a31bac34f82a50e310f3e3b787dd05421b1a1e4c47b099212321e3c1c51a8a08021c7cf41109d0e0e3eb86c105421da21bbc7c311150dae03f81ca86d30b1c5db435b858e2daa1acc37f06f622c211fc54f047d0d5e2a48f9e86ab0fa47b8426f810a09ba0e1c1c31e990d4e0168f5886a30e8c7bb414f829e044a1a5c4c9195d0d2622a8eb0820336bc43c408b8202167c04543338a76348a061cfa101862bea198c4ef18890cbe1d286f2864f08d418dc3730a3d0c6615d89be861313d410c42fd9bb2103a07fc39b1ad203fa171cb4306c2015c22842e18ab215aa16fc09f01f50b7665e856485a30fb45b242af860a2c52156c55f129d030e0618b0e85230bdc0098340850f) (ReplayFast.packedGroup 6 0xc4457240d587b6036c06a89f48db722fc36d830d06222ba245fcae312e20c3c57048bd80be031245ac03b072d22ce5838b2106222622068c0d1127d17de27f85f68db725cc18589748d9f0dec45946cd861e277a1bcc3790db60dec36645af928a16bc06b893b12710de61bc837f0d9d22ce2cb835906fe3b02137c59904de2e7460a48a38362259a002c00509d1207e4cd881e8bab2554549830f1519172e4b28aad06222aca2dac5b5036a06e44b645b58b6a25922e2c5c5050209f451145c5943a2a922e1c5c30b89162e2e588a284732c1c4c48d0506222a8c590402580d6083c11c85d50b1600921afc35f095522a60e081bf037229ba451c96312be0c2c4b045cb8b960c441878aa88b97172c557429381b2228c14945af8b5e0a4a451c311061a28aa44fc30f164d210e27982189057003413b4829884e106439f481b85d60e745c64819957e33ba321c56107ce030432147e991d2237a397c2f50152312238ec8a9083a1c72391c9091166105c45e470792361c8a377c1711d311bb659b8843083a1c1a371c6e30dde106437646e3884e10743f446e18dc6106437047098e12107442946598c4a18e466b8e2b1bdd10ee04f8a48837b196446d841d0e5d05f66288e17044207c2059c5490a96219a056c54b14e9029e0598811016605f44a589a71cf602b405381bd016610ec0be8563120a37c420c85471b5e1594605865d062a3a1c31c8e66887715ec05640a7814e06f405680b30ac62414403854b0aca198c2bd8635050a171c74387e482fb02b44d3817d134e02b40de821307da02cc2b1844b0dee10a41c7421396ce28920dec9a7016602b40de817d12962aac0dec445015a02cc4d3856308ea06f41f382131be210642138daf0dee10ec605857b0dae0c54142837309e63632109cb670dee107410941bd815a02cc4d38563100e152c53383ed037a26fc37b46f98a8e3de20dec3ed16ce027c40381bd076d02b605989a70ac61be405687cb11c639ec6d947cb81463432056c0b3015a1f2c20f880a815b206437c89a7014a02b240cc0b3134e158c6d98d9f088a108c20b86f71b5e2d9c04f8807037a31223e5c0b310091be605987cb103a1be477c8aa08f9702cc4d3881d0df22d9c04f88190a961f2c62482e507fe20aa3e5c81b105115364518425083e22fa059c0b30f96227c2a689a70e2a22d446cc3ed0d49227e059854d1c991f2e2a680b30e2a10a4425454d934e39ec6a080b3814e02ca1d1c0a104eb1f2c13a42fd884e2362059c2fd0166269c2a683a305321bac213841d0f9e084e1098dae87470e8c44f83d28a9b251c059854d134e158c4b589a701662d9c4d1496b87ce0a144b58564807305b401c4ac187ca30124a3c2fd0166269c4a3889f15812d062b1816887470e8c4d149478af6268c4d380b307470f941d183b105ca15341ff8946958315ec4d1c5631b651d1614e875e85fb0bf43a289a3134d0bf63a28df916821d1405989a715820f9c6d18c0b08761b5c17e8ddb091d25ae32d8b2f0cc6161c2798e8d12d6146a5a0c563071e15344a382e907fd1d1656080b3134e2d9c3a2856304260e3c59bc42908361c3257ecafd107e108442a4b1d907e10644214afd883e10944224afb82d215f2560ce2f15422aae73d89a69543158c6cf84211e81241e13887cb8a82358a3a0c907083a1d0227ec1d509f91f263e4841f0f9529ee1728c4894f3109c3b040b38166325c4d348d988321c32059c0b30f6920962798cb8841b08340fa8824816702cc46c8e870a9a158c14c82850fca1f442788a7588ee05fa059c0a7016523662bd88d8816715342b180b3128e299e7bc8df08167251c14c87d101661bac46c89a707da26fe69482e518ae10746d748d981660f4c46c8cb3134d236605985630532367c21186ea8167269c73d8299134e23642a68563120a02cc4a3857b0aca198c31a89be8167158c7bc8df1013e0fb405983b6949305bc01f812e944b05bc04f83ed16c523664d388d914ce28945244a67934e158c73d8d9e9493158c20f82771be1289604e82991c2123664d3809f0ac6236413b8d9e91b30a644d3854d013e159432e88d91df234344a148d98c4a0a644d3809f144a0b946248ee711b1289666b80a7128d26fe74389be943f33ec2484a1787f60f52506cc510ba6385a503cd4d040d07ae5a581ea836735ec0d986b8940302a468641879c463e540c3878e864f0c9c62849f98dee10a440149f388461bda4f6c80b11cf107c402461189e632246b38b5d0c22146a451c8a30842239a4e9c79910ba21640c988308d570dfc03642a58d560a943c748bb86fe22ea4e5c247040608245968f42937f1f443ec85c70fb926ee2398e56935b352c43d49ab88f2100216fc3ed05bd26a61128b3e8b2b00bc2ca42b7856e39e2037c06f1fc920960358bcc8b8f15542e348199032108441249a7814e23fa0aec15d1015269625e8d08814f325c05349a39cf637e240bc03d1f011b2e2348344816b0bac17488170d9602d444c43c7802200341e381ca9343010c3b9c209040e09040f847258ee61c9214fc2410399029e12f897f04ee029c14f499f85d60ba4365499d875a216a056c2730159266e17588169333010400b4997874619b2410c8810e6f107c42e46fd882e108c39b46fb8df6109c20c86fc8df7208420e86fa9057)) (q (ReplayFast.packedGroup 6 0x106c2e7873909e21cea2fcc32119ea014410f836f00be17e23a7c15d05f63daa39fc5630e06241405387031b9a3a1c39f4741814e309438185630e8212f44824741814e30943a084c70e061ed23a6c0fb029203da3a0c0a708f61c0c3a0874d0e9e1eb61908cf5043e0d8c235474f8e061cfa3a6c5631be2106408047418e06029c23d8c390e7f158c65886630b0e1f941428f2d1e811c0e12f8aab0e051cd65fa812e8e07097c2b187028e530a744fc45f7969a17da381c7030132160c384c4270df91c0e32c80a68dfb1d8414e88048df71d3c20f874c8dab1b543b842dd8a960b72370c23715011b7623e8f8e8db70a9c73b46d5912e08dc3d346b38d661cfc20d87288d6710a420e88b88d4702640d346a18a7e139a32cc2f51231172e370841d084e1dea2e1c6fd0e8116be6df8c030255144e119846e8a1f0dec45d45058822055c46d449781ca030a1abc2fb06ad121609884e888df36fc782841085ab3cac7978c648133097c04c406d85aa01b2226c4730931111e1b7821e87f7274c42d43db8a360f5e1b9865887ab20d420f883083bb075407e81dc87970e9c7c5438b864e0b9425a435f885613bc2d5434b88ea2e1a1a1c2bd1f320b6206ac3b3187e14ec75d40d181aa0344497433f87b624aa0a4c14901950c467778250861b3b3c6ba4303862a314a06fcdd30685035e06b8a6c81a7034c06f40d781ae28d217ec0611b9102664c78098852711cc24b8c63090909be11d841f0a0a35f4351423b91e623da113c53d18c1085e2618d8282eb016402d851282e7002c078812e82c3089c128415d900e0b1c4194135805205cc07c410d8126109c72a40e79052238420e873481770bf43844099992e20ac5a882d3013225fc19f80bb04e209dc36a88190a862afc2bc801101ce043406c821715ca25dc186844715d6267c0ba8b34821b006c05b8df908da0d12073c011157e0b4c7748311019203145fe8efb00ae017c2378395040e0d0c6e184e301ce0c0c28740e785a6006c049891701ce15b40708a6a817709dc19f82d301760d2c55f8bdd134a2464053850b1d720a0c57b40bb813200542bc8099017611b404c857b05a60cfc0ae80b7003602ec04c845502c20e2c00881ad15ca295c5118977026a0c344ee8aeb047604320bac46307ae0d0a0b0c33f12fe057405d80991eba043413884630a86104414940bb867e22cc06180bb02ea0c4469d801102c22cfc13740bb867e0b4c04c857b02ba02dc05d433f92fe09dc55f8099002211a41a28df886230524062429385a60a4c2c586a085271bec163870281b3288c06c897684df0b4c0e981cb099a34f425286db00361e5414989248177006c10b4099817625fc13882610132268438d40bb96a225fc04c80bb04ee0034053826f0aee0132181c97701c2295a137c2d3014e05dc0ae80b70036013472e8271157e150c29e831107aa030c1818599021a236a0aec2710192031429e899100ae08ea05dc277001a25fc35983fb02ba0fd42ac8271157e150c008871b068a02ec1ef844d06be22f205dc0bb1686074c0e58059196d08ee02e819f117a238a0aec0c500ba015c0cf81d30986238a05ac0610f59026605a827104ee150c29e854104c220ac36a897f157e206400882070412078c122809902ba05dc05b801b05a614f42a1826f06220f542d7830304760e42188c305193e3ce2137c26f042d05761698177018a166445981c50b96085c00d815d0125085e188897682bb0f2c13e815d1caa0bac52e409982ee0fd404c82170b860cfc5a1844d07bd0cfe19f8b4f0b5d170e1378344842f0fec1c885af0b86130c68b82168b870e4416985c300360de4578458b8b16038406b89348b17284c06c8940813303142cc8345018a16641fa83cd05a605dc04c8b2d11be0b4c36d858b0796024c13e815d128a2964174881e813303142cc83f5079a0fec26180988dab272c2608f0e8d6715dc1fd45af85a61b6c2d7801a8a1f277434f44ff89823bc423e8f6d09fe2432223c6dd12921aca0cfc05d00ae094205ac17704ee09c45a885430a7a1504169897f157e003405a822d0aee0fec0cf80c9169a02dc00d83d995ca25dc1868aea833f15dc0068a1707b222f47768ef0816b25fc55f891904ee00345a882d302ee067c06483f5016e006c5728a57144626b4181823b01690c0e22486d515e5067e4bf8abf04ee00345a882d304e2150429e854302ee067c02c805700b607a4062844704760e44287830311be0e442d7450f87222d4416981770a1e006c48d84c3039e13a464186da8a1f02dc1fd84c3039e13a464185ae888f3a6c22784e907f60f7c2898c830986073a0cfc2d302ee143c11d839111d2111c484801b1236067c471806106061b6a48dc39107f60de45774909872202dc1fd819f11c6018418185ae91c709447c3419f8c32130c1f5819f03a5111e02e805f088e094447183de91d33ba45fe8c5e8a1f143c0628e9b07f623a403082511d5523a6227806307be3bbc471c8bd0605143e02e805f03d2094427481d30a1e072a46fc01b0db51a8e27a89128d431a8421384190d450c262a7830891b73b9420848bf85d20bac44e45af852616ba45ec1d3094a072a44fcb1b113e2632366c6cd037e06e453843d987f6327c18188bd07b1026600a80988d9b254c0d8896287b71b344f3431195de) (ReplayFast.packedGroup 6 0x15ec23f8563099a0544043809902be1484412854706a2247c7bc8cb11062198c625858701760c9c03284ed02d6078c1c2817087af0b141eb48258132158c0af8a15084a173e1a8891e82bf0f9c0af45c191920c6e20f891e82a305446dd824700a1054657e86ed010e02642b18b671192108450a40878b82021c78181510132246c2e080870a42314411a8cb11912198c4188587063605aa2e0c1510132158c50a809902a20ba42e784c10b821fd22e7c0990ac60544174847f099a14842af81a106f6151c11485cf104a20c20a8c56302a2021c46e890d82de172a46ecf030af916be02e88dd017e16bc14447e9808a027c124873482a3021c04c890d0abe13040d0891b087632c432e86250c12054448e84870906335c29987e9048a1fb449247e98342157c304862501321fa40e580290fda24742418cd70a6624963ed826d075e216a3f4c91d090d054621d8cb10cc6161c02e88dd017e3d74144833302a2056423786d701de072c11a87e90a3e0dec58e491d85d60ba441f491b8ac62434260857c922f027c05f8151051100e604f8038921b021c23f856313261332320ccb10c82196a3f6c6190db9021e04c8563010e0f443f684c1034214843768cb10cba198c2c383db10622434213891e87b713cc1ed490d8abe158c1e8847d0dba336c2778543062e10ac61a8a27083a36c23f6c56308fe13342bd8099010e056e2b183d108462322043c7ed122e068448686ed007b00f412081a102b500f605d8087007a09ec18e846a810f017446e80bf05120ccc23780ba807b09ec0318607007a021a48bc56308fe13342bd890c8b231644104490d87a61fb63f684c10dda242646c8dba91ff01841198d6a91ef028c08d47ef98ae03bc62447ed8dda11fc2b184cd0fda071c00b47ed848e056a00bc04301460bc400b46418c1a2cbc059887f10d222345db843305f60b1469c83c2871702cc2b2865d0cc618942c3838b11fa1fb425a841f05ca0c9c3fd438b8cba189432d838b083e21f4431847318ce0e7413486408717198c2c3865d0c4a21641c5885c8fdb1fbc1c587ec8c5318a442c48f39de23db42e58f27063e3692273c0151d7905ae5cc8ea3063e13b40b584e689db005463544e782e2181c0f18cc480770d0427384ed007634c2148c3210521111e22384e691c701145068e1718a231ac0f18d871901238607780f118d5160e61e853f0b050f5e2798c5d10860f5c33746f580c20c7c37a86e9863e0d8c19e46e386ba365a2f7c0a91d79172e04d8ebc8b070c8467a8f7b0212042c2f74525864233d42928619043d14961908107082504362b1810d0a4a02642c185cb053a10743b245cb821a2382292c10d1b5e149414c841d0dd5149608685251b5d06be37182a30b950436376810d0dd202640d788ff0f6b028c18c46e996a21ed20d7c0990ac637c4053810d0dda00dc658865d084e253c3748790821b1bb405381af014e1bb4086835e8dd3189421386e919e61c261d681de854f160c1538cb30e110d7e5bd835f0cd523864048525883a1bda203caed092a2a9a18cc3a50235054e0f28f1718460b04292831882630c841d38ce10c3630d40a98523068200f40318131080d148e29184070b45237e1788b5a8be70c5470240518086082201bc32100a217cc29f803686870794613850906851d163a28802918f0dcc79b47298132097c2c246ff884a215a376c6ff1bf21bb42b18729142a231c71747298e5238ba464cdd10fa91ca639486ff84be1bfa463c3a512391ca66fc85630dda10a41d2891d07a11bfe39486ff0ebe1bfc2b184290b051bfe37f829913f11bfe2b180990dfe0e3a456c7d10532201a414ce1d0616341a242c05d04561212412c4ef0db91e2630c84e8896f0be425b45eb89ea05fa1cac07f07290b465b382d08bcf0bbc3c442d19d5e0b4201bc0370bd6179a2aec0610ab91e4e6ef884e82ff152c0bf43fb87f61c0c7438ddf0e063a1c23c8cdf0e7f109473a470788f2337a32cc7030e7e0fec383807d1bbe37742b186591aa6158c5658cb10cc6106c2108587145220941f6887705ea315a383c73f07f601f438185499cea10946ef407d9bba12f43c981a1188a073c03e816087f71c1c381856307f628543fa854902d220a448c85210b9e13c4418cdad0fb50fee1fd8707013e20a462488c71bc920a617a83fa8f2f3b6c51443fb8e06158c46488e10e0e1cfc2b183fb02d215f448c88df02de20a21fdcafd11c6238439f883111c2246447980b30aca198c31a865d0c721e5c21283fa8f2f02cc3cb88ac91e71c1c47089190e7e2b7c6d148e18e061c1c57e88e111d305bc35748e396821c1a470c5631193247c425c425142920be01f8ef68f2f212c417879703262122463c09f07da0bd41db48ad915a232470188c68d5f026c35748df943e22f601f8772905300fc74c820704120ae441447078e0e1c0c2b188bb87a210a450a47078ac638cc383857c91731dac15187d88e0f38cc45c8df906a202cc1f68dfd0e0d22e632c8df891670bd4248483398b61f72418c7e5091d1c9e151878e803f123c0d2801e8e0f1c1c3934829891e12447a2801e8f2712f43c9417381de05ca40fc8a103a5206606088b08fcb03041f389aa8e77030407a473982ae2cc2392c37b1c111c760548e508e0f1ce439287070e3a13c405647398852))))) (q (q (q (ReplayFast.packedGroup 6 0x35606a81831dae00dc73a854b0aca1974312815b053d01de2b2865d0c4a182403b418381aa00dc0c180b30aca19743128609031b063414787d8831b063417580768307060c06a8029034200dc658865d0c12151c15487d10f9e0e747bc82eb0832109c3ed83af0fa61bac23e808f02de0872154c03719621974304862500ee0bac2a38cb10cb62cbc2af80370f3221440c58b3310b61b742778e4b19ee25ec429842b058a0c84452407780ee121a10ec32119e208b20c1c0d503060872147c7cf05d612d210ec0370166159432e821d04a338443ea421d8c4a06341758cf31de5072e2c18254831b216474e87988307158c1f981ad0abe06846dd84c115723cc4658865d0c4a158c1f9803704f20f4c12a81ef159a060c5c185bd0b7206342a38ef307aa040c0ef81d9133906363ed87c903b2063465541038aca197431283ff19e61f6a03bc0770905035601488d901aa00a43da8d5481ab00a401b856308fe03542bd81031dae152c0ad8b331aa6063c45c84d1060a0bec547418f8abe23cc2fb8f6c820700a406a857b013e033401b8279035a061c05985650cba18940818c67090e21f41728c4902ff105c43941038166159433186350cba189408187d90fa20aa423982fb02fe177424d821d0bea1b42081c18b0f4611cc25a8a7b0205061e26081391b8905ce2248eb31535056e23f81868207062c13487a30f361e7c220879c81ab2424014c15b01aa37e406a80370052247405985650cba18943048641096a120c3f380778a6605ca014c0d5123a11fc17b8549006e2bf4658865d0cc618943048601090e335c24184710a6605cc3ed81a10052073c26081a1039605bc081819f0e5a37d4603805b00ee04bc09580e50212114c68f40298342157c010800b00520c4c2d78619096d040e0d0855f02de073c0e5819f17820a240cf86dd0be204bc2508103092d05ce0c5826d075e1e620adcb730dd9035606a86ed02a305bc04f87b705bd0356307815101aa02cc01b86ed013e15940ad82e51892379206ac6ed1236027c26081a1039e05cc06a415b8cba189425a8487109210843dc818b0ff1054601b856302a21bb43cb855f0342009c0e5815b031e1abc07489a90511063e04f8b6501f626a436c415b813e0b441db85430db20a3c7c28c0682a3158c01b847f099a1bb43cb809f004e046e0e781d3033a094459f8f84806f097c01b4087878600f60c78d38806f021c2b18037159600f408d815103420d4448f85fb039e0bac0058b070d9620920a8c2b70237158c01b8acb010e23240ad81a1039e003420f891f0272046c0ad8563006e2b2c04388c903420544290837f142a0e4417485fb1601056e01b85630fea23245bb865d0c4a118450a86630b0e2b2c0ad804505f23c0c29042f986fe356c28f415b806e056a16ec42307a100f62b180371596021c01e81a105ba247c1fb82eb0bf62c1a16ec037010e158c565803d034204e42fd81cf001a0ed201ec03d056f15ec01b87f508e614845bb865d0cc6189431a8587105212d201ec563006e2b2c043803d034215f40a8c5630cd22b2a01ec037010e17042b188c90fea2ddc32e862508e6334450a83f90cc6161c5658305162a0bec01e8521048e31440bb8f4714d100f6239837f0906147c17282350d52074a01bc087007a00dc060815107ce0d4473a82eb160e0abe00a88b082a300f42b18a29006e03fe0418ed8806f05442bd803d0ac600dc0438ed70a9628a42198565062e19ac32d84ef058a183407f82af1cea23dc48d42af8a96159432d860d0abe0e741de82dd05f202c42564151807a3b5c2a585631b76159432e860902a2236473a8f7905d60e746a983af084e3ccc13688e30dd505462b18793084a39d421d86ec822310843c9403d806e021c0d086691b7600f40b785cb007a11fc6dd843b05ee009c417403d9b7600dc0d086ed007a23643764037806e15ec15781110ac60d5c5b382b702a1044601b82af01820f9c09a808706ae05bc0c08ea9088604440314357806e0abc321835101750abe01b857b006e0abc0b785cb006e0abc21d891d1962197431284b507150abe0598037010e0d5c76b85650cba189445c847305f620f415784271ce90abe1f682ae86af1bb405980171962197433186250c6a161c1ab862909020bac42c882910b918a61ff8483096a11c405d85f911190d5e314829f85d6121a01bc563006e0a7c5b389251df90ade4718e1706ae069415b8ec8924b0a7c6dd8f03006e0a7c5b38afc8fdf009c0e7429f806e0a7c5e983dc86af0694750429f810e36ec123802703a504460ce829e806f00dc39f8563006e28a476b80b30aca196c3068b2f12362edc2198924806f04441ab824718a200dc043856308fe0fcc17b891d160d1906633838b9092109442c4357822200dc1c58afc82230f4c01bc037132636ea01bc0871b76091c658865d0c4a00dc0888cd705ca074c3f78d54822332c433186350c8221a40c78357111900de3768d55074a30ec19080370221005e0138016925710943c94087810e24ac23f857b0ac61352495c25f010e158c565808712561cfc06083e51582028c458492b810e1cfc043856312363b5c514854b0aca10cc32d866b0c1a249616280ff11ed246e2b18793084228a239fc5631df90f7637282a307b90c9e16286d882a31cfc3c9408782a2) (q (ReplayFast.packedGroup 6 0x217a028c125056600dc0c0817504720ca417583e905ca026414980510476142c19588e5066a0dcc185833d169e2c5a195c3e906920caa149c3570fd623943d7818b0a9e13d419a830b05250d5e42c834986fe0cd627a854f1ede07dc10c423983020494159803704720ca4175885505ca0cac239841708460dfc727872b119e011478a8ccd062a235411d8d8c86571cc43f9837f008a3c54666831511e208ec23a8d8c86530494175803710b908e609282eb006e04940c0823901320ca43f588e50f5e234417d818b0aaa13d4149432984720b7642c8e4f10a10b5616a86aa85a3333437a88b516b509ae219822e84730bac42e41758302049401b802902ea08e4175802911d623d41bf8f6f08563354461423982ea11fc26682e505d60fcc47588d711ea0bec1bf8239162a2ce45904181834206042be417585d623e2092c0370afa0acc0ba82e905a209ac0288125083e0ca425a8623165e0b72194c73112260114188c22906e63322092c733008a04943b9426b8afa05d4174826b083e21f417cc5bb10c509ae2be817505d2026420f8901122a1fec1ce855508e612d41358b8c85a3026417c83e905a2107c1888623165e21f416ecd8105ba060a168c41f08321eec48a87fb121633cc66a83a70a9e188c21582d1165e09bc2b742f981320be420f83110c4618bc20f831908e6341c18dc2fb10c50c6620f887c862312d424388fd03161ee217cc099083e1eec48089150ff60e742aa84b503162eac135c62b04d6182c1d742e98342060626187ee82eb00dc0ba818080a303041f4892705a20ccc0e2805085a303042008d610cea2d3c223422d89ce2e620c0c85d10aa060442c4175806e215401b82b30afa08b40d084c31cba0b441e984c31cba068402288e10b5e05d4494422d90ba397c066802904f20ba404c81ad0f9e08b4311862b0c4a2cbc30f864705561a2c42886890bba0dfc2198551086a2edc28f806f08b50ba62618e5d03420b42116c22d19e60d22116ccf319ae120c3d88471064208b216fc4b10c2a0ab216ec42b19a90ace01b891d05650b5632585c6824b0fa46bc8927038a071c1048f71024a3cfa168cdf5056f03ac0e742b3856600dc16887a90fe20adc10a42d189860e4423f82f70f522c0415bc37f06f62112159c0370052229a154c2eb05d222fc727889882eb2f0414480e501d204ba0b0c17502c100de01b88d9005200dc2bc829f82a20fb46fe86b2851f0dfc79b41f5804e03ea01bc1f50aee00a401b8daa83eb00dc6aa80a3189a0fbc2be419587de3972099c3a511b500de01b8133031a1fa2099c0370072027c5b3819507de3abc72e85770ab631342ed83050a7e0e4422487bf02660cac01f850b0412081c1b88bde832b00dc4c9857c806f00dc04f802705e226620c6c3ef0d49040e1bf8f6e80ef027c18c4037813e2d9c04c8029006e01dc3d383ef1ca63abc72e85770ab60b941cd8543020506061bf8214820711243f1872308e6153c5c6826904d60b542cb89fa80ef027c62683ef0f7a10843d54037805200dc2bb8eb6806f027c5b38099006e112403b83ef1ca63abc72e853f060a0e4463686af004e004c0b68e8b021e0c4477a85030316175203bce49006f027c62683ef1d6d00a612f8029030201dc01b80b18ac60f4421385ce806f00a42b1807707a2060401b8429084e107450a891f0816151c1d282a50aca197431c81df0d5a02c44188b330af6148430e8c8881630e9461a8c3b0632237c775845d08ca003405b4077805202c448f80770302158c2128419142a102c62586f9106102c60c0835100ef060401480b1123e10642058563084a285401b82a50a8e32c432e8077051e18e401b82a50f8e0634418810308ea076417284e1032a0c541c48520831b18243128037064206340b3c47d045901de3848076816300dc01482a50302158c5658cb10cba196c5978167142a07d405882550af6180c2908a271b0219ac73087f4816300a401b82a5196219740fa87d10ac6196c3068b2f0a8e2b2c14f840b144e0e84725866b077e13bc16280b11e120a240d08d3d09d237a214fc0290ac6059c06a8a1483eb18942b18acb0316077c633853b0a861fd40d08ee282cf00a420d840b03ea296c0b38d2c83eb00dc01482a51962197420d840b074a077c31c85470f8e07d4418810308ea076419a84e083eb00dc01482a51962197420583a503be1f1c0c081410cc6161c2f186250a8e158c565803705d23ccc66884610a6a1fd40d084ff018e1484144837b058a147c0fa82b083bf18940ef8e3919e50a3e12a8a5b058a0d7a0cec57b0a41060601488c90ac60b7401488c9063600a446485630842105c50a840b01ab0e946e2402984be03540c080290c86020c73a84191b710606014808301aa1cfa09ac7270e9503560148083026a035432180ba826b00a423f856301aa018e06083e702be04d40b7857b03021334754844300c606747508d790cbd0356014808301a9060e7098e2881ab00dc77980c11962197432d86250bc61824597818d03423a846bc8ec91e360b145b083d504ae19ac4bd82b3056210ac27780fd0806076462f84e910e900a601480d50306151c5b98099043a159432e8625006e02ec147842706521b9a147c5650cba189401b87991c7632ec42d82e5199a00445b7421d8ec2109c36f41838c1e) (ReplayFast.packedGroup 6 0x15401b82d682fb231c66440558aee0152034c2570ec9015620f8421001200dc02a885d07a60dfc41f885d11c6216c23a84f3045201a46c64055806e002402a84230a5a05c604f81ca80ab107c2118421006e015411c823b02fa24440b842578fa60a8435e423b8ebe24443b0417d928603c615086b680ab107c01b80550ec21f3c150898a80ab00dc1e7841708420f8c02a80f10fa21f4c3e6816704ae1f6a02ac037084608e420b842100121d941d280550ebe059c0be4239859a1b7a0e5c3ef0aee0edc009800f0412081c2e980fa82e33844150898281e30a8415940ef8d860a843ec40358ec2107c3b3400984be08e411d82ff0aee00dc23f855b04f2002406083e90ad6133c077824d0da61bec3bf80350efa2d7c20c8d470f0613bc27984570f0d00d620b841f0ef63a0c26c837f14fe2d14378400988fe00242b584cf006a03be0778170806b00d43b34009849a03c43b3800902e321540c18ef311020bac21282371a36211427784f308ae21fa078c03501df107c210818307a63bcc42e883f046e0a3c0e5837f10b605c41684035849a1bec20f877f0ef23a0c1bf843314fe0b8c541400988fe133c3e28ca7150a07044ac800b01d603bc07889c7001228644fe803514990bfe11c8083047200dc2bb80a304760bfc224824d0ece22043cf886310de08dc21b8a8285ff08e41f780370aee028c11d8417089209345408a950b2e3a043d940a387de028c626423984be15dc11c403d858a00f211cc03704720bfc19483cf05ae0dfc18c898a86530b5c20f876085ff08e40c082ff006e0f3c16b837f05660c661e7824d0542008c3c7823714fe3d5c4a842b38566105c21086bd02ce1ada17fc037079e0b5c14784170eda10843b281670ebd0b7e14982d78ece1f5415086be85270a4c21182cd8d3e0a84375429388461b7a11dc03702b508e601b825f02b5037e06f839082ff13bc22b417185ca3a7a09cc16312ad049609288a90b622532092c1bb036206fc4ad40d58242081204bc0a90b4e0ed201bc09701aa00dc0928579077215dc0c0826f03060e9c410818305ae216442d8293026711cc7b7892d1b1904962bc85770342397426183e3024a060c1e982ff0e020f3416f412583421cb46fa82cd079a12c44908f671b2a3044235889a81af189c2e34037812e15e404b80d7006e05fc26181391bca37146aa40d7812e035c01b405183420bfc77585050ab6014201bc577006e0fd472e823b0471035e04b812501aa00dc09983290aee0c646fe817101ae21f4431887f137618c4313864907b50ca626182fe81af00dc2bb831902660e942b482ff0a1605c419484f301ae37140bb4329911a393c43441339dd61ce40994319874a22042108423109a371438b42ff83420be66fa8df305120ccc289849e824b025c2bb803701aa0494159c6c50d7e1aec12bc43306fe15443a84125806e1b1a06ac0970aee03542bc83b9024a0604159825705af0bac20c831908e612d43118b2f0c5e107c2a784f5042a357c6c0849906ea0e043498691028a086c6fd42b390b2217427a84731e6a215441f837f1ede0f2c0c1429386fe2152092c09701aa15e42ad81a11cba130c23e83e31e0212bc17f83c5079a14241318289024a060a0c0c3e3132d035604b85790302025c2bb80d504770c6412b841f0475095e20f888084770bac17c4181812e15e404b80d50aee08e40c0817f8aee05fc12b886f110208ec4314257882e2184727887682ff05fc43e423990b221744288e4f10a9060604b80d50aee059c0b8c1710302108423086250c8e3cb44404181908a2134727884082e321f4210884882cf0e9461a86b51686237a06ac4c308fa364a04bc02901aa060442f80970af600a444b8167112a13cc0148895186e11d4605831509b6188431d41678052026401b8c371896212a04bc0d50af6025a092ced117fe0ccc23740978052026404b88970302224442f886d073a0bac4dd87df024a18c204bc029112e06040d08097112a00a401b885f10da33643118419165e21e42a8816718b9025e159809682cf0b1436c8238812f11f40148099006e060442f80d5084a106450a842710f20c8467a83d1012e059c283817109da3c520c0c18106a203520c0c0d50af60604159802910da0a4c014889704ae2242159c03703421cb46fa82cf018d065e27981970ae10606014886d01aa060444882b30af60a4e0148895112221b444b850b052600a404c8037112e224427d886d01aa11fc1d282d7142a3e4426683070b3d0b5e27d84731e690ace01482570af6225a12bc02904ae0a4e43c823b886e08ea12bc037013213d423982571e6a285212bc3a5186a10ac11dc2fb045d06062bd8029013200dc0c0889508ea157c0d0886d0aa2225c2798f35142a08ec43c8437074215bc337865104ae15ca11dc0370052225444b81a110da15441d283d704730a247758fd5082106062af81a1013211f466d8543047221e420e841b030108e60d0855f08fa336c2a1823900ba10fc2378775082108e623e81a10abe031c14488ff05ad03560148edd013200dc01488830842285421183d1082e035443c4181942a37141e840518a863b8a01bc051006e00a42bc885f084a109c427890d0e3104963128609090e09b41d7405180a215dc09280291bad05d62918ea2824b00dc02885770052))) (q (q (ReplayFast.packedGroup 6 0x106443c8c8b18963bec41d81ef0a16225407e847703b20ad43ef826914f9011e1f0808c800f063c0c4807d012a001c02481890af2225c2bc88910af221b42bc8e0f0af211540a0816f060a045406681ad04f2217c15582fb0bbe13d42d98419008e21e453080c70a15050642f80f3884e1c62063c47b0642013c223855d1a6e07a204ac0951b7a012204ac049031215e4003886d112e217c44884f5083221e41fb82fb10960c1406380950d91031e58b8a050a1611ec190821f002a1ba2003c0490af6062403e80490af2062400383ed08960a7a003c0490af222440c4889709ea21b42a881991402213c20d837b1e5a21e41848649074a0504162862701e6031c00341999122225c2a883d1083a10a443c8a1502ce2254701820b0c6210ac31c8cc71859063e2bd80488313002402480ff8af2222a048c3f7012202bc07f416788f61eb207fc2830a16283a03bc23f1ce601dc2df8b8280db1594331858700d901de0c98e7303ae0b2a024c07701fe012451440ff8092059c03b8881001221ec0b483d3009207f4004807710f6059c4408169098e23242d08e2e80ef062403b81fd009203fc56541898312063c0248169049638ba0c4c07703fa107c0c44087883221c203bc1fd031e01dc11c8ddd0a8e1594331865b0c6a2cbc3068ed711722edc17d8433058a021c0cc423980ee07f400481878ed20a8c3eb4077831e012403b816907a601240c7807703fa131c32c85a107f2112a03bc0090e1e063c03b8009084610843888187108d01de004870f001204e400481fd04721f0c21180770e2108e60fe85470aca196c3068009110a21945b888708417154411c41fd8092082c0fe81691b5508ee2d183408473386c6e78e028453123c29b88b08417059c024889683ff0c1c58941fd8092076e004888a839732c432e86390bc635b4279842b09bd063e024857c831300243e1808310ad05f625e84791b25059e02485170af901a623d8cf48093059c4608167009215dc39b404982ce01a4024800907de15dc4448f511bfa2f4c2cb84490ede1f743d281851529059e03480490012059c43d8f5102fa215401a87d510fa3bcc1e98183046e06142a784f51cc6191c32486450b9a17642ff8627165e07f46c081d5085634d466a883510c6082c17d80f3075a06e4189417d801221ec02483ef1bfa35547328de482cf059c034804902fa107c28b824d006a3bcc3e78237030a06241f48a8083133d4416e417d80920fbc6fe8d551cca372a0b3c0490012105c43880a3104501a6024857700d216742648f5102ce0c14440887d10c613d417d8b1b184a142a0b3c04900d213244818f510b3a15dc39b841f05b901a6004887b009201a472f8bd30aee0024752841f19aa23bc476842b020501a6004804900d221ec2bb80091d4a107c46988ef0aa210cc0b3837f02e729144764167898639740d082b705f101a6004887b0092065400480a3082e0fbc22488fb121e1d1c17d83051625014602a82d68093014416b804900ab107c02a876080930024028838305ae15dc02484170e5e01a208dc4890e3901462bb804900a2132408d41638722142c137889e8237124400a800f0235023e0248051011e156c2648ebe811f0bd438e40518012023c72e805107c6208a028c4c3001201446ab408f8012208c0c0808e82731084423408f8012208c0048577111221ec047888510ca0b54443408f801221ec2108d5702ce211a024c0491ea201240bb813905ae21f42648927110213d404783e3015e0f242858a6d1422037435f408f82720b5c02484c9124e0fd4440887d09ea0b5c264808f08f60c14285831b163504e614980490992058c09c892682c70124264892707ea012426488b282730f8c1e9408f89920bd42454049801221ec2118710806f00dc3678596806f04e40b188a280530dec366400984be00a400487df009215ec024817d02e600dc0048029011e10ec42f892b005200dc004817d02e60124047843b10be225c022841910f2190c4718ed51aa615441ce8475071a332432a837304d23cda0b9c02900121c640b98175884e217a0b9c04902fa002401b88d9025310a43c9408f8ea611fc12686d503950126004802900921f7a045c677176d01260248037001228a411c817d005208ec0458d53011e098c0b9863702523b547058109058617cc30d41738c4632ac66b818905ca105c1148785013e3122094c00900522cbc5db82c514b6382a047c037001228a40148d5308ea1dc441d8189050e108404782490f25022e11d800900523b7401b80091452012411c817d0052027c21084170f2621e4190812902e9012600480290fbe002411d802901160124087408b806e00240be8a29047600a43d38753019a05cc6a9841f082e022c76a8b671db9022e65586230b922cbc23a8bb71076076414381db0592022c0ff4173801200a4024cedd047200dc004817d145208ec014875308fe2d9c2108793031e13440b98321009108ee0148037001238d45144239801215f2114c78b083e1e020e5c4d5150905f601b8acb001315e400440558f9e0a8435c400984be15dc02a8009006e072c11c8855084a0f4c422804511022154471817d0fb633241758373045105f60c4817d10fd08e601b86e50efe1b4c022877d11c60bac18887868397072c05181cb001200dc0b88d548397) (ReplayFast.packedGroup 6 0x13d46cc81f7062d011e00b806900ea03f4023808f00d1011e03a801700d215e402380fd02ea0f4203ac07d00d3005c03480750b3a15f203ac007002e01a4057857d0ac213246c883c91e7a15ac1f18015103e004c12287730e3604bc7838074815f15f403484c91bfd02460a3817a80d315f400b81810012208a01cc81701bd005e00b857b0072005c034806d84960fea034c039002e15dc00380090f8621ec20f84210846215c42387e90e2100e60038017048e00e4031ce8917b900e600b801d8aee076a00bc1ad000e07cc00b8e87012202cc05785650cba198c32d86390c6a161c597803900d221a443384f1047e30ac00e86108073018c00b803901220fec3e5885d084e243438b406980c600e400b8e87012202cc1fd87cb0aca198c31a80af00d22164213890d031d01a60368068815f005c04880ad07f5024601c8579002e3a1c04880af10da15e4141850b0af22244457830505f62a443ef889510be09a423b839d023902be0488063007215e400b8919015a23a426b40ad88f6358a048c0630072005c1f682f51a5501a62e3885a807315f400b8e8700c613241e48903060a37fc0138162802f00e400b800910ae109442340398072018c0038017087600243824039802e002432b80091112005c0038063015a0e4401c80690012219443d850f0122157c0d089170fda00242a884330ea2108446240ad8012005c390409190ca133444282fb162219846388c2d164a10b44384069802e018c1f780091bfa0e4444484490e8e143c58f401780d2018c486801680fb002407f4069801201a403e871080db0e7401e406980c6236400bc0091112001c00b88dd00122194004887b00c6063417484330aa200241bf841f02e5005e004864f000e005c031c06300d23a1c2bc806d07f6024403b8527142a21b445784f506f60e6421b8879084a1cbc42f409180da018c047c579117501b603180690af2001c74380770a4e01b41828c51046a13d450083f7011e142c58b82fb10da3224418408f82d6246423684ec80db018c0348579000e01b405783f71d0e01dc29384f5011e02442858831015a283c0d987d0811f3a1c23d85f901ce102c20c891e80db018c2bc8527000e3a1c03b82ef1a1a30e448c84910a8214e403682c5011d01b6146806c811f357c6cc867110da035c44a40778fea2242036c28b038a0f1a034c063001215e41bb4063811e15f2024c2f507e9001e0048049000e01b403483e70182018c0c387e50451018e024806900da020c32180070ac6002407e8063037901a6024857b000e01dc09a88331dae152c03680490aca198c2c380691bbe0dec212851f1cea08dc0a884290dbd01a6003807700da012405d81511dae39d41ce88330a96158c2b2865b165e198c2c3865d0c72178c09a8009030e00f445c84191b7201a46a984f31ada3174731842b058a1d5c26f8a5b0eb901a60348c248177001c03b88331dae152c2b18565026a00240c3806d0f9639d40d780bb08f2031c27784f319ea354a063c6630b0e398c10e4069988201a41af84a3064d01de024857b00ee001c32c8007009201b403b816702a232c40be8189033a031c07787db0cc618d432e86390166350c1628a5b032621ac70187fe83271f1c3ec81930f1d03be003807702fa01b40b3804902a206240ce80c71962198c31a80b301de21ac4478e03112503be0e580ef1c11072e3d1888d1ace072c1628a5b1071067620c8877073e21cc01e886082cf001c376807700da001c024817d0252062405dccb10cc618d421380bb02ce1c5c0c7c713132a171c38a418990ba216442885eb0a6600f2094c3ed089501de0368049001222240948077108e054437f4077800e01dc004886510ae0e7420c803d110a157c0d088710312098c39682c506be1c7a0c4c87110ca152c2b286630b0e1e840c487d7106e072c44341898dba13bc28d8373052221c201ec54b0aca196c30686630c6a0bec6cc84f5078200f424e412980121c440948429108d04a6004871100ee01f6213885680ef01b446c804880db001c2b180090f8601b40b480070a42001c2b18acb00121f0c03e87f500ee1c9450a4077800e158c658865b165e198c31a865d0c72012400487c30252011c48f82a5159606b413c8d991b02051403b883118960622094c06d000e158c00487c302d2001c2b18129142a32c433185870a4200243e1856315963cb465c83310fe904a6036800700121f0c2b18169000e158c00487c3159605f409441898832102a094c0070a4200243e18cb10cc6161c03687f51c3a03be1b98d5880db001c2b188bb000e01240ce800700121f0c024856307a2151c56580b1083a109c205891f05de0e9448c8f9110620c046b3806d058a1fd425e82ac800f04a4003804901de15e40c481511bd61e4a0c4c007009215e40c4812902d2063a077c00701de0122078c75f01e21f320ebcddd031f0bcc50f4129831e06246ee8007009215e438c8129000e01240c485790e32287c1778174833315841f380c103f608a20c7c0070092062407785790e3215ec094871909a616840ba40ef8af22b2a046c0ef0ed5001e0c4807d031e01240c48007011a03f63f280fc828305bc0138f3e81fb0f9c01385371ee1023602481890af2001c0468a15012b37ac17a864c811b225c44884f50f4e011c42f842707a2)) (q (ReplayFast.packedGroup 6 0x1442bb818307a62bf401c804511c6281a028c109141a18fa01cc03900a21ea2027c2c707a900e61e98045009e00e2028c04f07a60144022803980ca03442cc8ba30072011419c8d370ee503465cc8ea3063a139c70b8c51102e169c0a38bde80cb0f4c3808ce10c0e3142028c051009e142c137800701320f4c2a6881d0fc21fc41c8855304b211dc0328701074e034432b80ef026610ac1bf8c0f117e0c0a068c3910992364445b859d164e003c00a817b018a03441bc40658fe20c1403284c91b22003c44f40658cae0bdc1548f3516060dfc44e881b115501462618e870aae013c00383d300a201946a280e9047a090445b40e9895e12cc1b68d3e80cb0f4c084806518663a642a1801c80cb07541e9842b00ca153432b87a906962072032c1090c7e053407440518986155c027800707a601940848d350582014417e805302b239bc303861b198a3762032c3d3009e22f2028c53f1d2618fc20a8cc5029a0c74303404f800e0f4c1e480f10aae130c23e836500a210ac079804f09d21ea440e84ef0aa615bc339858700c903ce04c81e303ca00fc13282090a8a323c204812a80a303c423e809907a622dc12280f30c0e14941cd8543020e195c40e87e10686104c169803f0b4e081c0ea84e301fa01442408a9d151215b454d40fd8c6617947b983d481e302641e980f1116e02641e98235048a03cc1cd853f01fa0c842d5852506c63a8a07ec6570f5220743f087f10aa6096427a847317d103ce2078edf0646181a078c3d3085603bc0228321199a3a8c1b08d9709cd03be32b87a9103a1f843f8855304b211cc7b78d810cde189432884b507560cdc41f40e998a2205c5ef831d16123a8a073c553058e15c433785e31ee607745ba40ad9c2e02b47428c510442039c31f80ad021207c2073c0e901ce027413a40e781ce001c074816f140236ca074c06301d2026450640e981d215e402a40e980c615f4073c0631bfe132450640d7800e0bf2063c1e10409030e0038584800b142c1188b2d0009030604c8074817f001c6f840bb800e1112059c007115a21b2058c5ad09b902be1fe8448814713d42a98b2f0c5e357c13e844c812b02941398eac8123155c722408f87d21cea043c00705a5020e1dd8a3280fb15dc03bc007120901d600386da80db056c7ca87d7030a1e82034c4f315f1018e2bb816880ab001c5df405196162b9c2b68b0c808f160c01dc321187a3dec085853f08c600ea021c2090a5e12aa01ec05d00ae094a01bc06117b1007e09780910259005e0bd805d002d007662c82be802f0204129400994ca29b428c8a54800f097c003801d0af2005c01b8009007a021c486892a8013005c00385790012007c01b816909a6018c6ff892b010d00de01b8009000e15e400b801f08f200f404384251ac61e4a01ec009000e15e400b8707003d00de0048007003a15e400b801f033200dc2bd8006806f005c0038579006e021c03e804700ee0e7401e80f2806f00240038579002e007c2bd8062803f061c445401d802e2b2c2bc80078086007457d8017000e007c2b0856b07d2014416b4007803e010c003801d002e12ec01b809b00e90146021840500a901261b3844e806f010c00f8405002e014200fc043003e33fc01b8043003e12e42be403780863d4400fc043003a007c2488afb0092005c2bb801d006e01a40414037806e010c00f855b1e7a0a2a01bc007002e069200fc043003a005c01b801f0092001c00e80170aee15a40368083044a094c6c38d1d00b60c1c0614083800e22dc00e406d916e01a6112825302da1aba00fc043003a005c00f803782d2134a00fc0070086005c00f80430aee0124003801d002e069400786d905120bcc01b8569009b026c07d4037817e03a40b683911d5e069436985b50d9a094c2e98061040e11440908411006d012602180171596156c0268d8f00923912026c01705ae2b2c2ad8043009a15ac21080f10bce0fd2026c01700860074028811b19bd010e00e8017000e00240c3887b0706222c0b8870e803b005c0218577003a01a2023ced710d9007600e80430aee005c51481110f962b2a021c01d0086157c0368017008e03040268e45145202541c880830f260abc04740958abe39140eb404d808e01b41f4809507ca00741fd804c812b007402184791ac5023e17380879cea217a023c017003a010c2af80871c8a011c0344087808e00740218f5107e5011e00e804700d901f645c889080eb3544131835507d2002c40c807480ef20cc44b40759232281a021c06d003a011c38d8007002e00741798043003e08241a282251b0d011e023852b0af901b600b82de80d30f74026406385ea287a023c53f19bd007600b8009030e076c004801707060074051864e803b00242e14017808e15ec00e804700da002443d81390012011c2bb801d000e005c1bb8e2d110a2ddc32d8b2f018215845e98857010e04c4669842b1e76221a00ec007008e091c031801d008f005c0038069008e01d403e8e8700ee0fec29087f5015a385c27e883080fb01f403ac069008e005c2bc807700ea149a03bc3e7028101d603480170af201dc50a809500e901de0348579000e01d4743804700ee13d40568c511c2e225411a81d50a3a369c739404780d2005c023808f01fa02c2047c04700fb005c03480090f8622241f3815f110a) (ReplayFast.packedGroup 6 0xbc01681031dfe26e42bb8057023a051c097801501bd012608e8de102b2000408e804902261652000c159023a040c2bb80d1027a0124000413d8aee0344017802d0062017c08289b503ca0cb200fc0071c01000608e8159020615dc0688175173204ec00a800f18a204f400f8b59000e00041f4802d067d000601680010e9a15a44f8850304da271a0bac57701a20ce40bd8c5081a300cc0168031068227342ca851503c2034428889d913ca2cec2b689e282b3047401c83a51d5e082400f80ab00da19ea08ec693008a03e2081c69301f31084343408b8bd2022a071c14f167a15641ef832500be1032060c039000e043460e8007021a158c09980c1084237140ac40c18ac60e9420b8100817b3c9c2d1406d81f215dc05e806d052e1f7408e80f9000e033408187d7083e1f3c1bf855301c61f6472e855709860f8c3e884330181040e74387d91c9e040c3e8842b085e15642f087d281c713d40518574817b01b414b8c6901f101b6066806d01f2038c04e8007027e130c407406d81f215e4003880b019a027407c811d09961324249800710262034036837f1c9e02f440381f90071047600380cd0239050605d81410ff9037e02280df173102a6054817482f7021406f41759d6a2d9c035417380b22f2a0b8c3051a0503fe13e80fe82db24f44c383bb12f9056e04c815a82d71b1c14d881282d305a40da81b9126505a649881c11435059e003843882cb0bec587411b823623320b1c0071c8d01d6003807482bf001c3a2415b800e16220acc0071e8105360038c4e8283001c6a4413f800e39a209cc0071cf9000e2838002826b02643b14101800e0402012c1b70049008e01188a112d104ce0038d9e82631d9c0038f531015031e12180c6806f00dc7af411f876200e208ece691c8e0a6c3e0411b814a07aa060c0c107321f6c277847d06ca0c0410b411989ea26ec325851a8223001c1c740a5821604442bb8c49014a04446248577002200341a285290a5e074c03b40a5814a01aa088c2f1021715ec01c4107898a01da07fc78d0eaa1d240c5875a81fb001c40a40f9819a01aa077c07b000e313c03d87d500f61afc04c809d00f63b0a04ec07b000e027440540e3800e1f02070c0071009027603d80070842108c01c809d0dee001c5008802813b01ac070807b0072027420b8421000e200c404880708661544071857710260dfc060839902fe2042071c807101e0bec135857710250386003880c81830dfc3a8409d87c60b82046c0070d6101ee2bc806b81820152033c0070509005e5a8806701e601ec7658aa5001a25dc04e80e300d603645688017011902765a8807b1d96019c006897714ae0384046809d0d4d023603d86df0d4e029453c40758ac603f2035c06b041e038c08f8a230bda290a00bc09d00ea15dc2bc801680f703cc006807b12ca06fc539407b836206e44aa406785a62d44033406d902613d4407406780ee15dc03d80ef00ee0bf40368091170a019c72385d7001a1434085822b1e41019e17e807700da02445c2807b01de0b4c22f80f3023a044427a84f709f213cc046811b019a129c7908c0701f2002c0f38c7f05b608dc4ea850d02b228f456d8a531442019c08c813e80db03bc006807b01de042c08380ef00f603fc079806d022103fe22f82330a1a3eda036c11d00f603bc16984ef09ea01b4734829501ea203c2868c270456089400580fe80db047427a84ef05a6117c3ec8c27180e03e403686e082170bf40798f670216044408d84f3023b35fc3ee411b8fb60a544084111957606c454c410b80f603bc083ce4701ea1434115810680f703bc17e807b02960b64083c2250016080407fc9cf01f31d2c3c782950f2103be03b82d301e603bc1158233044a16d472380f90af2181407f874b021e13a42a089cf1d8e0b0a07fc03f040903e607780f3044a16d4723822b01f6004408d40ef85b214340a580f901dd03ce7b4810b01fe03cc7a7811118423b2c0834111821603fc0798f4f0222002c08dc203139e1d2a088c10b01fe3d3c0d181a700b201842bb8617012212942bc8203072e01b42ea410b920a03cc7a780f118423b2c5ab81079da6080c3a540f396ae3d3c079890501e2308408381bb00ea2414543810b1d721c0c2c2410b9cf62a1c0868eb8820f3d3c48280f1184201d45688eb91cf60a9a07ec10d0b0903ce07f80fd01e503fe11185770bfa093c12640f381fe041c0dd8add03362b540d384bf0af210c456b830b001e03ca083cf4f152e06a454c81a715022a5c25f800b0af208244e28431152614643d240ff92da06ec4aa40fd804207040df8a811a4e088c54b84a517a21752079c0f312f206fc54540f3951606ec5838ad31a4e12fc0e140f196a20b4a077c0b71cd21ab2074cab5164e125458840d1857239e2037c65300de1742028c6790891013e27181ec807300e402880d104f2029c2bb8edc80730f4c01c81f300a2043c1ea882101a209741e9803903e601440878e59009e0192028cafd007207cc1e980e900a2060a074c18301a22bf41ea80e786420b1c07384ef0b5613ac21581d516d62ef47b940d1800e27b2032c1d909e60ac40b285e90a6219dc62e403980ca00e476e406580ca107c01c80071be2026437e406580720f4c003898f1b3d00e601c8ef280a3160c0874039830615dc1e9803915fa)))) (q (q (ReplayFast.packedGroup 6 0x2142bc8100811321bc211870c810f0404042c09900fb00343b2407998c201aa03ac0990ee101be04f86f280d30afc15e8e41020a02f202bc00d02c5014e2c68867080e2be2025c14b1c01010e003803d00fa3a1c39e403d807a241c02140498c0a1fdc6ae8179003a0b3c15f4043898e041a01ec3fb098e13140068770806f10bc7b7402f87e200e2015c00d0ec2026405f80218af200e2000c00100dd006e00080888033000400c400d805e0a74015801b00920034118800700421a8c0d68f4f01e2308401b8f83040600f2015c00d035a001c0d1401b800e003401086a3035a3d3c0788c21009200bc14d80590462010c0b5801b04e2012c2d2802b157e15a41ec404b894a3e0c03486c48087325c010403d912e3ae441d87a7158e225201bc00d035a001c5ab4021835a01dc017804305361ab401083ef001a001c0d680f28043010c017829d0fbe15e4025400d801a001c078802f053a0a6c02186ad0fbe00842bc804b07de00a600786a88043010c01780490fba0a743ef800d000e15e43ea837f05fa117c1cb86cc801b0084024802f053a0a6c0d6800d0d9201dc44b84d500a600f41d1884f006e00a2029c1ad00ee012426a800f19dd012e0218250801b0084006802f0ad2171201ec00d005e05a4140827f00e90036029800d035a0124017829b000e012c0b58ee9018a348401e857900361afc02b8049035a00ac2cc837f0b6e2b3a025c04b01ca003400381ad002d01d64ae81c1153d014e006804b005e0a7414d80a10d91012e13b800d809206b4021802f05361ab402587d5053a001c3ef87dd06fe107c3e783ef001a032c3e881570b3210cc58f400d805e0a7402187df0faa01243ee837f035a3ad400681250afe1b32025c57900ed0086017802104fa06c402481ad0f8a050c54482251a390086025802114ed012e017829b008606b4003896900961ab403b82110af21f443ea8433157a013c05880eb1571013e17e8052809700bc003804b009e25a4017829d000e00347748c7516d208441698eb9154d013e4b4802f053a0a6c0038a37009e2fcc0068a4f16d227fc1698117154e006c75c809301d6089c2b5404f805e001c025c0f1016101262bb8049021600bc14e829b19661b22024c02f00860a746db402f805e15e402481ad00ed01260d6804900d603f473d870300e901262bc802f805e01240d680770e0603f2024c1ad005e030c06080fc805f001c4058049005e001c027808d00da107c0708423183a1bda017c02f0095013e003880a8097001c04a87c08093001c4734043808600be024804b082e00ba025c049052a001c0d6813f083e059c1f783a516ca27ca024c267035a15e40984043835a04e2019c08b172500c654a826d141500be0038809052a1f4c14e8879005e1af42bc886f083e0254429402f800e0a6c4044023832209e40d38022805b02045ef40118022332a000c001000e00b43418681053a026433f402d8002001c14c86828027026403640018002004c211867c80271a6c2bc86928013330c03540018d3615e40008009021e1a4c009868f008e03e2009c4170d2500260038009005e1a143498683058e2dd42f48677082e2dac1b4868f0856303c3464009805e002421580070d0a1a0c5ba8bbd06b5002634280130012001c01882d30d060b1c56240138026010c0168085024600240908031000e0b4c5288a0305a600c406e867b07d22b0a016c009005a00c400980871391004e00980070d05004e1638684801300040f780df0d2600240098e3d01f1002600480df0aee1a4c01689e906fe1a62004c001008600242bb859909ca013c1c88cf5022500262bb8009009600040218eed1b8200b401980490d3214642b489d6809300b4019807913a900ce016856d13b5002602584e50002013c0218123024200cc2bb86930be2023c0908d3d017215a40688009009102e653180791cd9023e272804f0aee17c469e8459011e012406d8eeb017227dc51880cf0cf502e62b48567017213d434a40db81b615a42b380b9169a03a434a40db81ea001c63a408f88b2036c1f4808f05a6166a06dc45901a227dc33d80db00162602068c56900160fac4b781d10d2a13d43b7404b89ca00040278d3d00860454025869301c6048c09080330aee17c4068845914122b6400589850b6e03745e240d181a21a62071c043010a1564000869309ca013c01680df13d611644f789c307d2051c6b9840d0575037e000835d0aee0e5c02c81e881a300242b48a6a809310cc34e40438002010c0278001008601240f740858d2610cc346404980860004017802d09ca01244de8a4b0066291c2bb85f1147e01e628c86988093010c0008d3d009201e411080851f2501e608a802f005a01e401989b3136e26c4093804b005e00b40068923036a1992019c35d006501e62bb86e280930124017800705a61a0c34282c71481012602184e50aee1a4c34c837d0d0e10bc67a868e808700bc0188a390ad228ea019c33b00f20e4a000c04302b2000408e80d10b2a0124019802d13c6044c7458e8f1382278422c86928087037c068811d00860d0206fc15900020474068859500be044a068c0490002056408e80d11c2e00c40168353029e26bc4e88b3d01c612a41dd868c81a300040ac8d9d01a230c40898049023a00bc01689b881a301240008d9d023a) (q (ReplayFast.packedGroup 6 0x2340154051801200cc0098057008e130c361801f010e0bec0288041161d01460048569008f00cc0098043000701ec077809d0aa6108420b80390d6e007c04384330ea23dbc36280030d85011600480130066015c264807b01de108401c84230d6e280434f403580be016c03083610069010600f8304807f01b41bc403b8a9e15444334035973a035a019c06d0027001c005801101e2004a00bc5770011004e009803304ee039400b40338192004a011c00d00161d9a009c0090016026400680130d4e025401a40139056004c00580cd01b2034c2c5817701560fd200ac0210011004e5a880070132008a008c01f0071002e2bc80098076002c05c800900260bbc03e8013003e02f401f8010801710a40498421002601ac0a881328013002405c800b002a0042004c0110012263c0594015810a004a004c009002a004c00f8087017a00cc05080410112004c5db84170cde022c0ef4033817a00540608013003e021c022800701a200cc035813903aa027c39a8247198900fe20b80e08007000c00f808b0186014406180d6807b01745b640138022001c009803d04ce02fc085803d007e0304068805504ce02ec05380a100ca011c0584055807a015421280b880ab02b4004810b0af9010600380d0807b00ec059401f830202a400840138026007c20c80dc803f005403180850af9005600f803d002a037420c8012802b3b1400f857d0026005408780af00ce0c1402a8015003e043c2be89111b8a0fe429f8543008201a402c806e80cf007c00a810f0006019c48883f91b4a17ba01ec039011e00f200fc079003d00f6041808b012d004e041803d0136004c2a182bf058608ac377401381ce004a04dc0150136004c0638543014a375201ec015021e033c01e80a5018e03141b786a0819f3c9c16182c10a823e3201ece991b4a01aa00ac015007a033c130801e819f00f400a8271003f00240594015819e00f404480e901620054041857d003e0b0467482bf03aa07842a1853d0a82031400983151bb210ac7128c1901be18f40538e1f0ce6154c62340e9802a020c0f282c1003e15f200ac57d002a023a067c0150af900f601e80ad083602e201ec03d0106033c2be80e788ce3a62067c083002614fc2d3848e818f020c0674015827615dc00f815302360114063823b1e2a041400a812c81c7117c17e839681b7022c1d940d781160132009c4110025033e2098012818b105400940c38642004a052c3230025026e21e80128107042400940178132005a03bc00701e5016602c8484808701b436340118022024c21481110022024c2148042802301dc06d8093083a004c17880111891010e04c804280ef00ac213809280eb020c58a403f84b6096404d401f803e00ee0068074803f007c6f18076803f15ec01d80c30572007c01f812a811f0ff40674043801a023a01dc57b0572007c31f80a4803f052c00f803a807b00f42468042807715ec06286050fee00ea062c0c50456080a062c06b01ae3692052c0a50189038619780128017108405e40098012002a03ac00900e9037e004889081bb002442f40db801236aa068c0091d71033e0048e48818b00246d040c3801238c2060c009107502f600488828177002444b40b98012213a059c0090fbd02c60048894814f002440a40a180121e9a04dc0091001024e0048718811f00243bb408b874a004a033c47d00b201740f387888013001c0044055863e14041c38370809b103c009403b829632442c8400b8076099c02a800b087602fa005c267007601540b7800b011e11a4116400b8076002c09c826700aa05bc026863f11960114082810900ce0e1413d86071c29019e31686d6809b099c2bd806711160444176804d02220ea417b837b15fd0136133888b02220bb42bd800700aa0ea4026839505ee0bf41b08363160901360b7804c808f1064212801301ce044201dc00b04ce0154445804707da095405f84250832044401d8012808f099c09c804702de07d2023c09f017e022c009842504aa011c088408b813e106405f400b84ce0154445857b00ce022c04d800a811f1094088400b82de1cd400580fa8117001c75c826707da0f9c05f8827084a0bac088819708322054009883b01ce2252008c3a5002a0042044c0c301320502043c0890af2218c04384170025021e43180870d76022420f802b07de0e945b284230e1502260ad80b2810f003409a806c80131d04004407d825201aa004c07d018204342b18087001201f40608087021a029c2b1802b05d60034035816f084a32c432e86250c120224023835f1d96026449b8c4b02ba33cc1ce87951b520eba044c563022202640af40878026021c20c802a810f01f4060810d0ac602160a8806a80fb158c39480ba804700347654013810e022435e807d0ad2004c047887301121af404580071012008c3b2407d810e022c2bb8877011e21cc042886f1c9e21842ac856b099201f2047c0871ea2022a044c087011215e443740898112107c0154089810e022c2bb8877000e02245b383ef1ca6084c43082ef1ea20c141c8835902ca21ca045c087011615e4437837f1b11022e047808b10ed023e04786bd002601f2047c871011e21cc03e8087032a15e470c802a811f021c08c808d042a21841728e21005502361758214811715dc043407984c201e2044c089010b) (ReplayFast.packedGroup 5 0x3c3a1400180022c5c0048b1308b221f443d8881101612d40518622801300f462a400195aa0dcc1a7858f11021a5c22c80011626013c5754005801600e40058007008a002417e8015000a390c00d80f7038e171200dce43013e1fda00ac0150052007200ac007002a016c00f8017061e021c17d801b10590076003804500b6010400f8017003a00ac5a2816d010d0076003801500b6007c00b803f105a0dfc005887c8037001c004802b006a007c02d880f010e10dc7b7401580b601040048017000e0bf4575801500562d141b18b130ada2c5a00ac00500b601040038009008a0bf4575801300da007c1a380150016390c04f80f701b607240e380af0035005600587f68013002c02d80150082007c0038009002e004c6cb8e3f00560074589802d011619b200ec0450082007c187803f010e00740b680ed01b610dc0184045803e052201fc2fb010d009e17d8433162500763ea837f0ffd002600a8009002e0074005802b0026244401f401d801605da004c0170016365a002c045004e002c02e853d000a00740048049009602bc21b8b288097011429d805d0012016c0258af50e9e2c52025cb4d18e20132024c009010d009e005805d008a14f4002801d00b60afc15e8147165a073c0138f48805b10dc043401d85a6117c17e8ccf0096007406a8048800b011429c805d0016001401682d308be0bf466785a90b0100b600280450a7a017402d801700a60af415f8b2d028e073405a802c800b011429c805d00b6005c0b080050399014e02e80090016016c00b806b033e02d40408bdb1c7e032c183805280d701ac022853b0016074c07683b3007101ae02e800b00b6005c6b98b3f0356073200dc5c516262ac45168ad5140a051410d80730035011e0238e7f0089014e169805280c70034031406995d62bbc1858ae480cb0034032405380a63dac0ae80751655019e03680430d5a0dfc0a640658ede0dfc3b340638ede0dfc0984061872e12ac1b5400985c2002202fc09100110176493800880b73974004405987e2002202ac4cb001101462618008808f132400440458ad60022017c3ef001100ae004802b008a0fbc01740458012005c0068007008a39743ac876f00ee154c559827d050208645778843146213bc22f82fd0eda055463f8f82808b001c00a801f0082021c58782fb101e011c55980451641011e00f800704fa0a045778a3102aa032a022c045000e00cc59681c7038a2b244c08a93041a2b5a010c009003e0082022c017001a001c3b587590ede01dc27a8ab316460a0413e8a3115de0554333402b801215dc004801300ae011c26180430066011436086c300a2))) (q (q (ReplayFast.packedGroup 4 0x4009801700be001c00581310b32038c0438433174601dc5798ab701fe2a52008c0110055006e006876a803309f43ac40058002004c00b800b000a002c00b801903e60084000801300da021c0118063086600ac2cc84311746261c55b802515b500660008019000e3d3c1018223002e17f200cc0070002093a008c00b002e000403240058afe018c0154001800e0084000802b000a016c00b8013010e002c07185991746004443e880f08662ca4579806d04fa1b0c55b81c71ae90046000802b002e002c2cc808700b62a8c00882fb09ea007400d8018803b005c000802b00161664065401b80fe0e5c1b18b168033021c0088001000a011c02d8d75016e1b0c08c86c08023002c00b805b111e000401585991102004455180871746009a000c0210001003e03686c28013004c0214001800e0014023805b002e00040058009001e220401f8019010e10dc01c808b023d0066117887a801f002401d837306fe021c17d8433002a003c409888904fa09fc239849b0c260f0a00ac2fd009e07fa007c06918e239aa000c05b002e002c000803f0013223c1bf887c8003004c00b8373008e0014005806700b6001c172830500da06b452f8071000200245758137001e05c44be830d038a2c4c558834d04360062004c017000e0014005801300ce) (ReplayFast.packedGroup 2 0x2401a81ab00c10026356814d006e1b0a001c00d00a2005c0058011007200040178009002601b40014009800200bc00440118002004c01c802f00cd003600580010026015c002c02f0071000600880050042001c00080130016021c00d82fb001a2a8c098843300ee005457580191561001600880050042)) (q (ReplayFast.packedGroup 1 0xbc01986ad003e000c006800b029a002402a800f013a021c21982fb060a2c64517804f0b250026000802f0066004c0058003001a019c021802b02e6) (ReplayFast.packedGroup 0 0x1c01080010006016400240038192002c01c80130002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24316 : (runProg 6 (evenMask 217) (s24316,get4 s24316 0) p24316).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h44 h46 h52 h63 h64 h66 h82 h94 h96 h100 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s24316 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z5429,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1123 u82 82) u94 94),Z7106,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,(R u46 Z2297 46),Z3656⟩,⟨⟨(R u71 Z368 71),(R (R Z5635 u32 32) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u28 Z1349 28),(R (R Z7518 u44 44) u82 82),(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2570,(R (R Z4263 u32 32) u96 96)⟩,⟨⟨Z621,Z5799,Z621,Z621⟩,⟨(R (R (R Z1813 u67 67) u97 97) u100 100),(R Z7810 u52 52),(R (R (R Z1813 u67 67) u97 97) u100 100),(R (R (R Z1813 u67 67) u97 97) u100 100)⟩,Z2854,(R (R Z4966 u32 32) u96 96)⟩,⟨⟨(R u1 Z817 1),(R Z6874 u44 44),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u36 Z2049 36),Z3320,Z5155⟩⟩,⟨⟨⟨Z141,Z5465,Z141,Z141⟩,⟨(R u71 Z1158 71),(R Z7244 u44 44),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u62 (R u46 Z2362 46) 62),Z3763⟩,⟨⟨(R u66 Z480 66),Z5712,(R u66 Z480 66),(R u66 Z480 66)⟩,⟨(R u28 Z1408 28),(R Z7584 u44 44),(R u28 Z1408 28),(R u28 Z1408 28)⟩,Z2645,Z4741⟩,⟨⟨Z680,Z6713,Z680,Z680⟩,⟨Z1905,(R (R Z7844 u44 44) u52 52),Z1905,Z1905⟩,Z2910,Z5006⟩,⟨⟨Z952,Z6894,Z952,Z952⟩,(R u57 Z2095 57),Z3422,(R (R Z5241 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u66 Z291 66),(R (R Z5599 u32 32) u96 96),(R u66 Z291 66),(R u66 Z291 66)⟩,⟨Z1209,Z7365,Z1209,Z1209⟩,Z2432,Z3823⟩,⟨⟨Z529,Z5735,Z529,Z529⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z7641 u52 52),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2699,(R (R Z4832 u32 32) u96 96)⟩,⟨⟨(R u7 Z722 7),Z6784,(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R Z1974 u110 110) u118 118),(R u121 Z2962 121),Z5036⟩,⟨⟨(R u28 Z987 28),Z6940,(R u28 Z987 28),(R u28 Z987 28)⟩,(R Z2213 u44 44),Z3503,(R (R Z5314 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5617 u32 32) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1268 121),Z7473,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2487,Z3861⟩,⟨⟨(R u28 Z563 28),Z5766,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u1 Z1672 1),Z7769,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2744 u54 54) u61 61),Z4911⟩,⟨⟨Z780,Z6811,Z780,Z780⟩,(R u71 Z2012 71),(R u121 Z3060 121),(R (R Z5117 u32 32) u96 96)⟩,⟨⟨Z1051,Z7022,Z1051,Z1051⟩,Z2269,Z3589,Z5363⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5435 u32 32) u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),Z7166,(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,Z2334,Z3708⟩,⟨⟨(R u1 Z389 1),(R (R Z5640 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1388 u92 92),(R (R Z7537 u52 52) u82 82),(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2589,(R (R Z4429 u32 32) u96 96)⟩,⟨⟨Z635,Z5818,Z635,Z635⟩,⟨(R (R Z1817 u67 67) u97 97),(R Z7814 u44 44),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,Z2864,(R (R Z4981 u32 32) u96 96)⟩,⟨⟨Z879,(R (R Z6879 u44 44) u52 52),Z879,Z879⟩,Z2070,Z3351,Z5175⟩⟩,⟨⟨⟨Z184,Z5481,Z184,Z184⟩,⟨(R u71 Z1167 71),Z7267,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u62 (R u46 Z2368 46) 62),Z3780⟩,⟨⟨(R u66 Z484 66),Z5717,(R u66 Z484 66),(R u66 Z484 66)⟩,⟨(R (R u28 Z1415 28) u32 32),Z7605,(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,Z2658,Z4759⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z6720,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R Z1921 u69 69),(R (R Z7849 u44 44) u52 52),(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R u128 Z2921 128),Z5010⟩,⟨⟨(R Z968 u67 67),Z6898,(R Z968 u67 67),(R Z968 u67 67)⟩,Z2136,Z3428,Z5261⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z5603 u32 32) u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1224,(R Z7392 u44 44),Z1224,Z1224⟩,(R Z2448 u127 127),Z3828⟩,⟨⟨(R (R Z543 u67 67) u73 73),Z5747,(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,⟨(R u63 Z1569 63),(R Z7678 u44 44),(R u63 Z1569 63),(R u63 Z1569 63)⟩,Z2707,(R (R Z4836 u32 32) u96 96)⟩,⟨⟨(R u71 Z736 71),(R Z6789 u44 44),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u7 Z1981 7),(R u57 Z3020 57),Z5058⟩,⟨⟨Z1015,Z6973,Z1015,Z1015⟩,Z2222,Z3519,Z5330⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R Z5621 u32 32) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 Z1290 28),(R (R Z7484 u44 44) u52 52),(R u28 Z1290 28),(R u28 Z1290 28)⟩,(R u128 Z2497 128),Z3875⟩,⟨⟨Z579,Z5771,Z579,Z579⟩,⟨(R u36 Z1724 36),Z7777,(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R (R Z2767 u118 118) u125 125),Z4937⟩,⟨⟨Z785,(R Z6816 u52 52),Z785,Z785⟩,(R u71 Z2019 71),(R u128 Z3114 128),(R (R Z5121 u32 32) u96 96)⟩,⟨⟨(R (R Z1070 u69 69) u81 81),Z7028,(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,Z2278,Z3596,Z5374⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R (R Z5439 u32 32) u96 96),(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨(R u7 Z1137 7),(R Z7172 u52 52),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2344 u110 110) u125 125),Z3719⟩,⟨⟨Z452,(R (R Z5645 u32 32) u96 96),Z452,Z452⟩,⟨(R Z1392 u92 92),(R Z7551 u82 82),(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R (R (R Z2612 u82 82) u118 118) u122 122),(R (R Z4441 u32 32) u96 96)⟩,⟨⟨(R (R Z650 u69 69) u73 73),Z5833,(R (R Z650 u69 69) u73 73),(R (R Z650 u69 69) u73 73)⟩,⟨(R u36 Z1831 36),(R Z7825 u52 52),(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R Z2875 u127 127),(R (R Z4985 u32 32) u96 96)⟩,⟨⟨Z926,Z6885,Z926,Z926⟩,(R Z2077 u100 100),Z3372,(R (R Z5209 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5511 u32 32) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1174 71),(R Z7283 u44 44),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2405,Z3786⟩,⟨⟨Z493,Z5725,Z493,Z493⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z7614 u44 44),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2662,(R (R Z4800 u32 32) u96 96)⟩,⟨⟨Z705,Z6751,Z705,Z705⟩,Z1925,(R u57 Z2939 57),Z5016⟩,⟨⟨(R u28 Z972 28),Z6917,(R u28 Z972 28),(R u28 Z972 28)⟩,(R (R Z2183 u110 110) u122 122),Z3469,Z5273⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z5608 u32 32) u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1232 u96 96),Z7425,(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R Z2452 u127 127),Z3835⟩,⟨⟨Z548,Z5754,Z548,Z548⟩,⟨(R Z1600 u96 96),(R Z7701 u44 44),(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R Z2716 u100 100),Z4860⟩,⟨⟨(R u71 Z745 71),(R Z6795 u82 82),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u7 Z1990 7),(R u63 (R u57 Z3030 57) 63),Z5069⟩,⟨⟨(R Z1021 u92 92),Z6979,(R Z1021 u92 92),(R Z1021 u92 92)⟩,Z2230,Z3545,(R (R Z5343 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R (R Z5626 u32 32) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),(R Z7496 u82 82),(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122)⟩,Z2507,Z3883⟩,⟨⟨Z590,Z5779,Z590,Z590⟩,⟨(R u66 Z1756 66),(R Z7789 u52 52),(R u66 Z1756 66),(R u66 Z1756 66)⟩,Z2826,Z4945⟩,⟨⟨Z799,Z6848,Z799,Z799⟩,Z2024,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z5125 u32 32) u96 96)⟩,⟨⟨(R (R Z1075 u69 69) u81 81),(R Z7034 u52 52),(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,Z2287,Z3613,Z5380⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5455,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z7213 u52 52) u82 82),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u62 (R u46 Z2354 46) 62),Z3754⟩,⟨⟨(R Z462 u2 2),Z5708,(R Z462 u2 2),(R Z462 u2 2)⟩,⟨(R u28 Z1398 28),(R (R Z7563 u44 44) u82 82),(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R Z2635 u52 52),(R (R Z4459 u32 32) u96 96)⟩,⟨⟨Z654,Z5850,Z654,Z654⟩,⟨Z1894,(R Z7830 u52 52),Z1894,Z1894⟩,Z2888,(R (R Z4989 u32 32) u96 96)⟩,⟨⟨Z942,Z6889,Z942,Z942⟩,(R Z2082 u100 100),Z3386,(R (R Z5237 u32 32) u96 96)⟩⟩,⟨⟨⟨Z287,(R (R Z5516 u32 32) u96 96),Z287,Z287⟩,⟨(R Z1203 u32 32),(R Z7339 u44 44),(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2423,Z3803⟩,⟨⟨Z515,Z5730,Z515,Z515⟩,⟨Z1487,(R (R Z7628 u44 44) u52 52),Z1487,Z1487⟩,Z2693,(R (R Z4828 u32 32) u96 96)⟩,⟨⟨(R u7 Z714 7),Z6757,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1951,(R u121 Z2955 121),Z5031⟩,⟨⟨(R u28 Z978 28),Z6923,(R u28 Z978 28),(R u28 Z978 28)⟩,Z2189,Z3489,Z5293⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5612 u32 32) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1239 57),Z7461,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2463,Z3854⟩,⟨⟨(R u28 Z554 28),Z5761,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R Z1604 u96 96) u127 127),Z7726,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,Z2735,Z4876⟩,⟨⟨(R u71 Z751 71),(R (R Z6804 u52 52) u82 82),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u7 Z1996 7),(R u121 Z3047 121),(R (R Z5089 u32 32) u96 96)⟩,⟨⟨Z1032,Z7003,Z1032,Z1032⟩,Z2238,Z3564,(R (R Z5347 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z364 71),(R (R Z5630 u32 32) u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1341,(R (R Z7508 u44 44) u82 82),Z1341,Z1341⟩,(R u121 Z2535 121),Z3979⟩,⟨⟨(R Z597 u92 92),Z5786,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1765,(R Z7796 u52 52),Z1765,Z1765⟩,(R u63 Z2834 63),Z4955⟩,⟨⟨(R Z808 u96 96),(R Z6859 u44 44),(R Z808 u96 96),(R Z808 u96 96)⟩,(R u36 Z2041 36),(R u128 (R u126 Z3302 126) 128),Z5148⟩,⟨⟨Z1082,(R Z7080 u52 52),Z1082,Z1082⟩,(R Z2293 u100 100),Z3647,Z5398⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5432 u32 32) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),Z7109,(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,(R u46 Z2299 46),Z3663⟩,⟨⟨(R u71 Z369 71),(R (R Z5636 u32 32) u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1358,(R Z7519 u82 82),Z1358,Z1358⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z4319 u32 32) u96 96)⟩,⟨⟨Z625,Z5800,Z625,Z625⟩,⟨(R (R (R Z1814 u67 67) u97 97) u100 100),Z7811,(R (R (R Z1814 u67 67) u97 97) u100 100),(R (R (R Z1814 u67 67) u97 97) u100 100)⟩,Z2855,Z4969⟩,⟨⟨(R u1 Z823 1),(R Z6876 u52 52),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2054,Z3322,Z5165⟩⟩,⟨⟨⟨(R u36 Z161 36),Z5466,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u71 Z1161 71),(R Z7261 u44 44),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u62 (R u46 Z2364 46) 62),Z3775⟩,⟨⟨(R u66 Z481 66),Z5713,(R u66 Z481 66),(R u66 Z481 66)⟩,⟨(R u28 Z1409 28),(R Z7586 u52 52),(R u28 Z1409 28),(R u28 Z1409 28)⟩,Z2646,Z4743⟩,⟨⟨Z683,Z6715,Z683,Z683⟩,⟨Z1911,(R Z7845 u44 44),Z1911,Z1911⟩,(R u128 Z2912 128),Z5007⟩,⟨⟨(R (R Z964 u67 67) u81 81),Z6895,(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,(R u121 Z2112 121),Z3424,(R (R Z5242 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u66 Z292 66),(R (R Z5600 u32 32) u96 96),(R u66 Z292 66),(R u66 Z292 66)⟩,⟨Z1212,(R Z7366 u44 44),Z1212,Z1212⟩,Z2434,Z3825⟩,⟨⟨Z538,Z5736,Z538,Z538⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z7656 u44 44),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2701,(R (R Z4833 u32 32) u96 96)⟩,⟨⟨(R u7 Z723 7),Z6785,(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R Z1975 u110 110) u118 118),(R u121 Z2963 121),Z5037⟩,⟨⟨Z1002,Z6945,Z1002,Z1002⟩,(R Z2214 u44 44),Z3505,Z5318⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5618 u32 32) u96 96),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u121 Z1274 121),(R Z7479 u44 44),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u128 Z2488 128),Z3862⟩,⟨⟨Z573,Z5768,Z573,Z573⟩,⟨(R u1 Z1675 1),Z7771,(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2761,Z4913⟩,⟨⟨(R Z781 u32 32),Z6813,(R Z781 u32 32),(R Z781 u32 32)⟩,(R u71 Z2013 71),Z3071,(R (R Z5118 u32 32) u96 96)⟩,⟨⟨Z1053,Z7024,Z1053,Z1053⟩,Z2271,Z3591,Z5365⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),(R (R Z5436 u32 32) u96 96),(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨Z1129,(R Z7167 u44 44),Z1129,Z1129⟩,Z2336,Z3713⟩,⟨⟨(R u1 Z392 1),(R (R Z5641 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1389 u92 92),(R (R Z7542 u44 44) u82 82),(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R (R Z2607 u118 118) u122 122),(R (R Z4431 u32 32) u96 96)⟩,⟨⟨Z641,Z5820,Z641,Z641⟩,⟨(R u36 Z1819 36),(R Z7815 u52 52),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R Z2872 u127 127),(R (R Z4982 u32 32) u96 96)⟩,⟨⟨Z882,(R Z6880 u44 44),Z882,Z882⟩,Z2071,Z3353,Z5176⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),Z5488,(R (R Z192 u67 67) u100 100),(R (R Z192 u67 67) u100 100)⟩,⟨(R u71 Z1169 71),Z7273,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2401,Z3782⟩,⟨⟨Z485,Z5718,Z485,Z485⟩,⟨(R (R u28 Z1419 28) u32 32),Z7607,(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,Z2659,(R (R Z4771 u32 32) u96 96)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z6727 u44 44),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z7852 u52 52),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,(R u128 Z2922 128),Z5012⟩,⟨⟨(R (R Z969 u67 67) u81 81),(R Z6899 u52 52),(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,(R u46 Z2141 46),Z3430,Z5266⟩⟩,⟨⟨⟨(R u7 Z308 7),(R (R Z5604 u32 32) u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1227,Z7396,Z1227,Z1227⟩,Z2449,Z3829⟩,⟨⟨(R (R Z545 u67 67) u73 73),Z5748,(R (R Z545 u67 67) u73 73),(R (R Z545 u67 67) u73 73)⟩,⟨(R Z1574 u32 32),(R Z7682 u44 44),(R Z1574 u32 32),(R Z1574 u32 32)⟩,Z2710,Z4849⟩,⟨⟨(R u71 Z739 71),(R Z6791 u52 52),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u7 Z1984 7),(R u57 Z3021 57),(R (R Z5060 u32 32) u96 96)⟩,⟨⟨(R (R Z1017 u82 82) u92 92),Z6975,(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,Z2223,Z3524,Z5333⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z5622 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 Z1291 28),(R Z7485 u44 44),(R u28 Z1291 28),(R u28 Z1291 28)⟩,Z2498,Z3880⟩,⟨⟨Z581,Z5772,Z581,Z581⟩,⟨(R u36 Z1726 36),(R Z7778 u44 44),(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R (R Z2769 u118 118) u125 125),(R (R Z4939 u32 32) u96 96)⟩,⟨⟨Z788,Z6818,Z788,Z788⟩,(R u71 Z2021 71),(R (R Z3121 u92 92) u122 122),(R (R Z5122 u32 32) u96 96)⟩,⟨⟨(R (R Z1072 u69 69) u81 81),Z7030,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,Z2280,Z3606,Z5375⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),(R (R Z5440 u32 32) u96 96),(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨(R u7 Z1139 7),Z7193,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2345 u110 110) u125 125),Z3721⟩,⟨⟨Z453,(R (R Z5647 u32 32) u96 96),Z453,Z453⟩,⟨Z1393,(R (R Z7557 u44 44) u82 82),Z1393,Z1393⟩,Z2613,(R (R Z4443 u32 32) u96 96)⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z5843,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),(R Z7827 u44 44),(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩,(R Z2876 u127 127),(R (R Z4986 u32 32) u96 96)⟩,⟨⟨Z938,Z6886,Z938,Z938⟩,(R Z2078 u100 100),Z3382,Z5216⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5512 u32 32) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1175 71),(R (R Z7288 u44 44) u52 52),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u63 Z2407 63),Z3787⟩,⟨⟨Z500,Z5727,Z500,Z500⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z7623 u44 44),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2663,Z4807⟩,⟨⟨(R u7 Z707 7),Z6753,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1928,(R u57 Z2945 57),Z5018⟩,⟨⟨Z973,Z6919,Z973,Z973⟩,(R (R Z2185 u110 110) u122 122),Z3471,Z5277⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z5609 u32 32) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1233 u96 96),(R Z7440 u44 44),(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R Z2453 u127 127),Z3837⟩,⟨⟨(R u28 Z549 28),Z5755,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z7708 u44 44),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,(R Z2717 u100 100),Z4866⟩,⟨⟨(R u71 Z746 71),(R Z6801 u82 82),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u7 Z1992 7),(R u63 (R u57 Z3031 57) 63),Z5071⟩,⟨⟨(R (R Z1022 u82 82) u92 92),(R Z6980 u52 52),(R (R Z1022 u82 82) u92 92),(R (R Z1022 u82 82) u92 92)⟩,Z2233,Z3546,(R (R Z5344 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R (R Z5627 u32 32) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z7497 u44 44) u82 82),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,(R u57 Z2509 57),Z3884⟩,⟨⟨(R Z593 u92 92),Z5780,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u66 Z1757 66),(R Z7791 u44 44),(R u66 Z1757 66),(R u66 Z1757 66)⟩,(R u63 Z2827 63),Z4947⟩,⟨⟨Z802,Z6849,Z802,Z802⟩,Z2030,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z5138⟩,⟨⟨Z1076,Z7044,Z1076,Z1076⟩,(R Z2289 u100 100),Z3620,Z5382⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5456,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1146 7),Z7216,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u62 (R u46 Z2356 46) 62),Z3756⟩,⟨⟨(R u66 Z477 66),Z5709,(R u66 Z477 66),(R u66 Z477 66)⟩,⟨(R u28 Z1402 28),(R (R Z7564 u52 52) u82 82),(R u28 Z1402 28),(R u28 Z1402 28)⟩,(R Z2637 u52 52),(R (R Z4463 u32 32) u96 96)⟩,⟨⟨Z657,Z5864,Z657,Z657⟩,⟨Z1895,(R Z7832 u52 52),Z1895,Z1895⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),Z5002⟩,⟨⟨Z943,Z6890,Z943,Z943⟩,Z2083,Z3388,(R (R Z5238 u32 32) u96 96)⟩⟩,⟨⟨⟨Z288,(R (R Z5519 u32 32) u96 96),Z288,Z288⟩,⟨(R Z1204 u32 32),(R Z7341 u52 52),(R Z1204 u32 32),(R Z1204 u32 32)⟩,Z2428,Z3805⟩,⟨⟨Z518,Z5732,Z518,Z518⟩,⟨Z1490,(R Z7629 u44 44),Z1490,Z1490⟩,Z2694,(R (R Z4829 u32 32) u96 96)⟩,⟨⟨(R u7 Z716 7),Z6759,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1954,(R u121 Z2956 121),Z5032⟩,⟨⟨(R u28 Z981 28),Z6926,(R u28 Z981 28),(R u28 Z981 28)⟩,Z2207,Z3498,Z5295⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5613 u32 32) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1242 57),Z7463,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2479 u44 44) u64 64),Z3858⟩,⟨⟨Z557,Z5762,Z557,Z557⟩,⟨(R Z1605 u127 127),(R Z7727 u44 44),(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R (R Z2740 u54 54) u61 61),Z4886⟩,⟨⟨Z758,Z6807,Z758,Z758⟩,(R u7 Z1997 7),(R u121 Z3048 121),Z5096⟩,⟨⟨Z1044,Z7004,Z1044,Z1044⟩,Z2239,Z3568,(R (R Z5348 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z365 71),(R (R Z5632 u32 32) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u28 Z1344 28),(R (R Z7510 u52 52) u82 82),(R u28 Z1344 28),(R u28 Z1344 28)⟩,(R u121 Z2538 121),(R (R Z3999 u32 32) u96 96)⟩,⟨⟨(R Z598 u92 92),Z5790,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u36 Z1773 36),(R Z7799 u44 44),(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R u63 Z2836 63),Z4956⟩,⟨⟨(R Z809 u96 96),(R Z6861 u52 52),(R Z809 u96 96),(R Z809 u96 96)⟩,(R u36 Z2042 36),(R u128 (R u126 Z3304 126) 128),Z5149⟩,⟨⟨Z1088,(R Z7092 u82 82),Z1088,Z1088⟩,(R Z2294 u100 100),Z3649,Z5400⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5433 u32 32) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z7154 u44 44),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R u46 Z2304 46),Z3670⟩,⟨⟨(R u71 Z370 71),(R (R Z5638 u32 32) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1381,(R (R Z7520 u52 52) u82 82),Z1381,Z1381⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z4371 u32 32) u96 96)⟩,⟨⟨Z628,Z5809,Z628,Z628⟩,⟨(R (R (R Z1815 u67 67) u97 97) u100 100),(R Z7812 u44 44),(R (R (R Z1815 u67 67) u97 97) u100 100),(R (R (R Z1815 u67 67) u97 97) u100 100)⟩,Z2858,Z4971⟩,⟨⟨Z875,Z6877,Z875,Z875⟩,Z2058,Z3326,Z5170⟩⟩,⟨⟨⟨(R Z162 u2 2),Z5474,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨(R u71 Z1163 71),(R Z7263 u52 52),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u62 (R u46 Z2365 46) 62),Z3776⟩,⟨⟨Z482,Z5714,Z482,Z482⟩,⟨(R u28 Z1410 28),(R Z7601 u44 44),(R u28 Z1410 28),(R u28 Z1410 28)⟩,Z2649,Z4749⟩,⟨⟨Z689,(R Z6717 u82 82),Z689,Z689⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z7846 u52 52),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,(R u128 Z2913 128),Z5008⟩,⟨⟨(R (R Z966 u67 67) u81 81),Z6896,(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,(R u121 Z2115 121),Z3425,(R (R Z5244 u32 32) u96 96)⟩⟩,⟨⟨⟨Z293,(R (R Z5601 u32 32) u96 96),Z293,Z293⟩,⟨Z1220,Z7387,Z1220,Z1220⟩,Z2438,Z3826⟩,⟨⟨(R (R Z540 u67 67) u73 73),Z5739,(R (R Z540 u67 67) u73 73),(R (R Z540 u67 67) u73 73)⟩,⟨Z1553,Z7657,Z1553,Z1553⟩,Z2703,(R (R Z4834 u32 32) u96 96)⟩,⟨⟨(R u7 Z725 7),Z6786,(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R Z1976 u110 110) u118 118),(R (R (R u121 Z2964 121) u122 122) u125 125),Z5039⟩,⟨⟨Z1003,(R (R Z6955 u44 44) u82 82),Z1003,Z1003⟩,Z2217,Z3506,Z5321⟩⟩,⟨⟨⟨Z334,(R (R Z5619 u32 32) u96 96),Z334,Z334⟩,⟨(R (R Z1282 u73 73) u81 81),(R Z7481 u52 52),(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,Z2489,Z3866⟩,⟨⟨Z576,Z5769,Z576,Z576⟩,⟨Z1712,(R Z7772 u44 44),Z1712,Z1712⟩,Z2764,Z4914⟩,⟨⟨(R Z783 u32 32),(R Z6814 u44 44),(R Z783 u32 32),(R Z783 u32 32)⟩,(R u71 Z2016 71),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R Z5119 u32 32) u96 96)⟩,⟨⟨Z1058,Z7026,Z1058,Z1058⟩,Z2272,Z3593,Z5366⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R (R Z5437 u32 32) u96 96),(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨(R u7 Z1132 7),(R (R Z7168 u44 44) u52 52),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2339,Z3716⟩,⟨⟨(R u1 Z398 1),(R (R Z5643 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1390 u92 92),(R (R Z7548 u44 44) u82 82),(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R (R (R Z2608 u82 82) u118 118) u122 122),(R (R Z4435 u32 32) u96 96)⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z5821,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,⟨(R u36 Z1822 36),(R Z7817 u52 52),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R Z2873 u127 127),(R (R Z4983 u32 32) u96 96)⟩,⟨⟨(R Z885 u2 2),(R Z6883 u52 52),(R Z885 u2 2),(R Z885 u2 2)⟩,Z2072,Z3355,Z5193⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5500,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1171 71),(R Z7274 u44 44),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2402,Z3783⟩,⟨⟨(R u66 Z486 66),Z5722,(R u66 Z486 66),(R u66 Z486 66)⟩,⟨Z1447,(R Z7608 u44 44),Z1447,Z1447⟩,Z2660,(R (R Z4786 u32 32) u96 96)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z6739,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,(R (R Z1923 u69 69) u97 97),Z2923,Z5014⟩,⟨⟨Z970,Z6900,Z970,Z970⟩,(R u46 Z2154 46),Z3443,Z5269⟩⟩,⟨⟨⟨(R u7 Z309 7),(R (R Z5605 u32 32) u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1230 u96 96),(R (R Z7409 u52 52) u82 82),(R Z1230 u96 96),(R Z1230 u96 96)⟩,(R Z2450 u127 127),Z3830⟩,⟨⟨Z546,Z5750,Z546,Z546⟩,⟨Z1590,(R (R Z7683 u44 44) u52 52),Z1590,Z1590⟩,(R Z2713 u100 100),Z4852⟩,⟨⟨(R u71 Z740 71),(R Z6793 u82 82),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u7 Z1986 7),(R u57 Z3022 57),Z5063⟩,⟨⟨(R (R Z1018 u82 82) u92 92),Z6976,(R (R Z1018 u82 82) u92 92),(R (R Z1018 u82 82) u92 92)⟩,Z2224,Z3528,(R (R Z5341 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R (R Z5623 u32 32) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 Z1302 28),(R Z7488 u52 52),(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R u128 Z2500 128),Z3881⟩,⟨⟨Z583,Z5774,Z583,Z583⟩,⟨Z1729,(R Z7780 u52 52),Z1729,Z1729⟩,(R (R Z2770 u118 118) u125 125),Z4942⟩,⟨⟨Z795,(R Z6835 u44 44),Z795,Z795⟩,(R u71 Z2022 71),(R u63 Z3231 63),(R (R Z5123 u32 32) u96 96)⟩,⟨⟨(R Z1073 u69 69),(R Z7031 u44 44),(R Z1073 u69 69),(R Z1073 u69 69)⟩,Z2281,Z3609,Z5377⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R (R Z5441 u32 32) u96 96),(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨(R u7 Z1141 7),(R Z7198 u44 44),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2346 u110 110) u125 125),Z3722⟩,⟨⟨Z456,(R (R Z5648 u32 32) u96 96),Z456,Z456⟩,⟨(R u28 Z1396 28),(R (R Z7561 u44 44) u82 82),(R u28 Z1396 28),(R u28 Z1396 28)⟩,Z2632,(R (R Z4451 u32 32) u96 96)⟩,⟨⟨Z652,Z5844,Z652,Z652⟩,⟨Z1871,(R (R Z7828 u44 44) u52 52),Z1871,Z1871⟩,(R Z2877 u127 127),(R (R Z4987 u32 32) u96 96)⟩,⟨⟨Z940,(R Z6887 u82 82),Z940,Z940⟩,(R Z2079 u100 100),Z3384,(R (R Z5222 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z268 u2 2),(R (R Z5514 u32 32) u96 96),(R Z268 u2 2),(R Z268 u2 2)⟩,⟨Z1182,(R Z7292 u52 52),Z1182,Z1182⟩,(R u63 Z2409 63),Z3789⟩,⟨⟨Z503,Z5728,Z503,Z503⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z7625 u52 52),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2664,(R (R Z4813 u32 32) u96 96)⟩,⟨⟨(R u7 Z710 7),Z6755,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u46 Z1929 46),(R u57 Z2946 57),Z5019⟩,⟨⟨(R u28 Z975 28),Z6920,(R u28 Z975 28),(R u28 Z975 28)⟩,(R (R Z2187 u110 110) u122 122),Z3472,Z5281⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z5610 u32 32) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1234 u96 96),(R Z7442 u52 52),(R Z1234 u96 96),(R Z1234 u96 96)⟩,Z2454,Z3839⟩,⟨⟨Z551,Z5757,Z551,Z551⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z7714 u44 44),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,(R Z2718 u100 100),Z4868⟩,⟨⟨(R u71 Z748 71),(R (R Z6802 u44 44) u82 82),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u7 Z1993 7),(R u57 Z3032 57),Z5073⟩,⟨⟨Z1023,(R Z6988 u44 44),Z1023,Z1023⟩,Z2236,Z3547,(R (R Z5345 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z362 71),(R (R Z5628 u32 32) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),(R Z7498 u82 82),(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,(R u57 Z2512 57),Z3885⟩,⟨⟨(R Z595 u92 92),Z5781,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u66 Z1758 66),(R (R Z7792 u44 44) u52 52),(R u66 Z1758 66),(R u66 Z1758 66)⟩,(R u63 Z2830 63),Z4950⟩,⟨⟨(R Z805 u96 96),Z6851,(R Z805 u96 96),(R Z805 u96 96)⟩,(R u36 Z2036 36),(R (R u63 (R Z3235 u61 61) 63) u64 64),Z5141⟩,⟨⟨Z1077,(R Z7051 u52 52),Z1077,Z1077⟩,(R Z2290 u100 100),Z3642,Z5383⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5457,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1148 7),(R Z7223 u44 44),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u62 (R u46 Z2358 46) 62),Z3757⟩,⟨⟨Z478,Z5710,Z478,Z478⟩,⟨(R u28 Z1403 28),(R (R Z7566 u52 52) u82 82),(R u28 Z1403 28),(R u28 Z1403 28)⟩,(R Z2638 u52 52),Z4611⟩,⟨⟨Z663,Z5866,Z663,Z663⟩,⟨Z1899,Z7841,Z1899,Z1899⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),Z5003⟩,⟨⟨Z948,Z6892,Z948,Z948⟩,(R u57 Z2086 57),Z3390,(R (R Z5239 u32 32) u96 96)⟩⟩,⟨⟨⟨Z289,Z5543,Z289,Z289⟩,⟨Z1205,(R Z7349 u44 44),Z1205,Z1205⟩,Z2429,Z3806⟩,⟨⟨Z519,Z5733,Z519,Z519⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z7630 u52 52),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2696,(R (R Z4830 u32 32) u96 96)⟩,⟨⟨(R u7 Z719 7),(R Z6760 u44 44),(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R Z1971 u110 110) u118 118),(R u121 Z2957 121),Z5033⟩,⟨⟨Z982,Z6929,Z982,Z982⟩,(R Z2210 u44 44),Z3500,Z5296⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z5614 u32 32) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1248 57),(R Z7464 u44 44),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2485,Z3859⟩,⟨⟨(R u28 Z558 28),Z5763,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u1 Z1663 1),(R (R Z7728 u44 44) u52 52),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2741 u54 54) u61 61),Z4892⟩,⟨⟨Z771,Z6809,Z771,Z771⟩,(R u71 Z2007 71),(R u121 Z3058 121),(R (R Z5102 u32 32) u96 96)⟩,⟨⟨Z1046,(R Z7005 u44 44),Z1046,Z1046⟩,Z2240,Z3581,(R (R Z5349 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z366 71),(R (R Z5633 u32 32) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u28 Z1346 28),(R Z7511 u82 82),(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u121 Z2544 121),(R (R Z4071 u32 32) u96 96)⟩,⟨⟨Z599,Z5796,Z599,Z599⟩,⟨Z1791,(R Z7801 u52 52),Z1791,Z1791⟩,Z2848,Z4958⟩,⟨⟨(R Z810 u96 96),(R Z6865 u44 44),(R Z810 u96 96),(R Z810 u96 96)⟩,Z2044,(R u128 (R (R Z3315 u96 96) u127 127) 128),Z5150⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R (R Z7093 u52 52) u82 82),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2295,Z3651,Z5406⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5434 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),(R Z7163 u44 44),(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,Z2310,Z3696⟩,⟨⟨Z386,(R (R Z5639 u32 32) u96 96),Z386,Z386⟩,⟨Z1384,(R (R Z7535 u44 44) u82 82),Z1384,Z1384⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z4427 u32 32) u96 96)⟩,⟨⟨Z629,Z5817,Z629,Z629⟩,⟨(R (R Z1816 u67 67) u100 100),(R (R Z7813 u44 44) u52 52),(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,Z2863,(R (R Z4980 u32 32) u96 96)⟩,⟨⟨Z877,(R Z6878 u44 44),Z877,Z877⟩,Z2059,Z3335,Z5174⟩⟩,⟨⟨⟨(R u66 Z181 66),Z5479,(R u66 Z181 66),(R u66 Z181 66)⟩,⟨(R u71 Z1165 71),Z7265,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u62 (R u46 Z2367 46) 62),Z3778⟩,⟨⟨(R u66 Z483 66),Z5715,(R u66 Z483 66),(R u66 Z483 66)⟩,⟨(R u28 Z1414 28),(R Z7603 u52 52),(R u28 Z1414 28),(R u28 Z1414 28)⟩,Z2655,(R (R Z4755 u32 32) u96 96)⟩,⟨⟨(R Z699 u94 94),Z6719,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z7848 u52 52),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,Z2914,Z5009⟩,⟨⟨(R (R Z967 u67 67) u81 81),(R Z6897 u44 44),(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,(R u121 Z2121 121),Z3427,(R (R Z5245 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5602 u32 32) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1221,Z7389,Z1221,Z1221⟩,Z2440,Z3827⟩,⟨⟨(R (R Z541 u67 67) u73 73),Z5744,(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,⟨(R u63 Z1566 63),Z7659,(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2705,(R (R Z4835 u32 32) u96 96)⟩,⟨⟨(R u71 Z733 71),Z6788,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1977,(R u63 (R u57 Z3019 57) 63),Z5040⟩,⟨⟨Z1006,(R (R Z6957 u52 52) u82 82),Z1006,Z1006⟩,Z2220,Z3517,(R (R Z5327 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z5620 u32 32) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1288,(R Z7483 u44 44),Z1288,Z1288⟩,(R u128 Z2490 128),Z3868⟩,⟨⟨Z577,Z5770,Z577,Z577⟩,⟨(R u36 Z1723 36),(R Z7774 u52 52),(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R (R Z2766 u118 118) u125 125),(R (R Z4924 u32 32) u96 96)⟩,⟨⟨(R Z784 u32 32),Z6815,(R Z784 u32 32),(R Z784 u32 32)⟩,(R u71 Z2018 71),(R u128 Z3103 128),(R (R Z5120 u32 32) u96 96)⟩,⟨⟨Z1064,(R Z7027 u44 44),Z1064,Z1064⟩,Z2275,Z3594,Z5368⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R (R Z5438 u32 32) u96 96),(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨(R u7 Z1135 7),(R Z7169 u44 44),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2342 u110 110) u125 125),Z3718⟩,⟨⟨Z440,(R (R Z5644 u32 32) u96 96),Z440,Z440⟩,⟨(R Z1391 u92 92),(R (R Z7550 u52 52) u82 82),(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R (R (R Z2611 u82 82) u118 118) u122 122),(R (R Z4439 u32 32) u96 96)⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z5823,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,⟨(R u36 Z1825 36),(R Z7823 u44 44),(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2874,(R (R Z4984 u32 32) u96 96)⟩,⟨⟨Z917,Z6884,Z917,Z917⟩,Z2076,Z3357,(R (R Z5195 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5510 u32 32) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1172 71),(R Z7276 u52 52),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u63 Z2404 63),Z3784⟩,⟨⟨(R Z489 u73 73),Z5723,(R Z489 u73 73),(R Z489 u73 73)⟩,⟨Z1461,Z7613,Z1461,Z1461⟩,Z2661,Z4797⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z6746 u52 52),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,Z1924,(R u128 Z2924 128),Z5015⟩,⟨⟨Z971,Z6905,Z971,Z971⟩,(R (R Z2160 u44 44) u58 58),Z3445,Z5270⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z5606 u32 32) u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1231,(R Z7421 u52 52),Z1231,Z1231⟩,(R Z2451 u127 127),Z3833⟩,⟨⟨Z547,Z5753,Z547,Z547⟩,⟨Z1591,Z7700,Z1591,Z1591⟩,(R Z2715 u100 100),Z4856⟩,⟨⟨(R u71 Z742 71),(R Z6794 u82 82),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u7 Z1987 7),(R u63 (R u57 Z3029 57) 63),Z5066⟩,⟨⟨(R (R Z1020 u82 82) u92 92),(R Z6978 u44 44),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,Z2228,Z3534,(R (R Z5342 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z5625 u32 32) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z7490 u82 82),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R Z2502 u110 110),Z3882⟩,⟨⟨Z587,Z5776,Z587,Z587⟩,⟨Z1755,(R Z7787 u44 44),Z1755,Z1755⟩,Z2825,Z4944⟩,⟨⟨Z797,(R Z6837 u52 52),Z797,Z797⟩,(R u71 Z2023 71),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z5124 u32 32) u96 96)⟩,⟨⟨(R (R Z1074 u69 69) u81 81),(R Z7033 u44 44),(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,Z2284,Z3611,Z5379⟩⟩⟩,⟨⟨⟨⟨(R (R u66 Z87 66) u82 82),Z5454,(R (R u66 Z87 66) u82 82),(R (R u66 Z87 66) u82 82)⟩,⟨(R u7 Z1143 7),(R Z7200 u52 52),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u62 (R u46 Z2351 46) 62),Z3750⟩,⟨⟨Z459,(R (R Z5650 u32 32) u96 96),Z459,Z459⟩,⟨(R u28 Z1397 28),(R (R (R Z7562 u44 44) u52 52) u82 82),(R u28 Z1397 28),(R u28 Z1397 28)⟩,(R Z2634 u52 52),(R (R Z4457 u32 32) u96 96)⟩,⟨⟨Z653,Z5847,Z653,Z653⟩,⟨Z1893,(R Z7829 u44 44),Z1893,Z1893⟩,Z2878,(R (R Z4988 u32 32) u96 96)⟩,⟨⟨Z941,Z6888,Z941,Z941⟩,(R Z2081 u100 100),Z3385,(R (R Z5236 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u66 Z286 66),(R (R Z5515 u32 32) u96 96),(R u66 Z286 66),(R u66 Z286 66)⟩,⟨Z1195,(R Z7330 u52 52),Z1195,Z1195⟩,(R u63 Z2413 63),Z3801⟩,⟨⟨Z514,Z5729,Z514,Z514⟩,⟨Z1484,(R Z7627 u44 44),Z1484,Z1484⟩,Z2665,(R (R Z4827 u32 32) u96 96)⟩,⟨⟨(R u7 Z713 7),Z6756,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u46 Z1935 46),(R (R (R u57 Z2948 57) u58 58) u61 61),Z5030⟩,⟨⟨Z976,Z6921,Z976,Z976⟩,(R (R Z2188 u110 110) u122 122),Z3473,Z5285⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5611 u32 32) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1235,(R Z7457 u44 44),Z1235,Z1235⟩,(R u46 Z2458 46),Z3840⟩,⟨⟨(R u28 Z552 28),Z5759,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z7723 u44 44),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,Z2719,Z4869⟩,⟨⟨(R u71 Z749 71),(R Z6803 u82 82),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u7 Z1995 7),(R u121 Z3046 121),(R (R Z5075 u32 32) u96 96)⟩,⟨⟨Z1027,(R Z6990 u52 52),Z1027,Z1027⟩,Z2237,Z3550,(R (R Z5346 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z363 71),(R (R Z5629 u32 32) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R (R Z7499 u52 52) u82 82),(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122)⟩,(R u57 Z2518 57),Z3886⟩,⟨⟨(R Z596 u92 92),Z5783,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R (R Z1759 u97 97) u100 100),(R Z7793 u44 44),(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,(R u63 Z2833 63),(R (R Z4953 u32 32) u96 96)⟩,⟨⟨(R Z807 u96 96),(R Z6852 u44 44),(R Z807 u96 96),(R Z807 u96 96)⟩,Z2038,(R u128 (R u126 Z3301 126) 128),Z5146⟩,⟨⟨Z1079,(R Z7078 u44 44),Z1079,Z1079⟩,(R Z2292 u100 100),Z3645,Z5390⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5458,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1149 7),(R Z7225 u52 52),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u62 (R u46 Z2360 46) 62),Z3762⟩,⟨⟨Z479,Z5711,Z479,Z479⟩,⟨(R u28 Z1404 28),Z7579,(R u28 Z1404 28),(R u28 Z1404 28)⟩,Z2643,(R (R Z4738 u32 32) u96 96)⟩,⟨⟨Z679,Z5869,Z679,Z679⟩,⟨Z1900,(R Z7843 u44 44),Z1900,Z1900⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),Z5005⟩,⟨⟨Z950,Z6893,Z950,Z950⟩,(R u57 Z2089 57),Z3415,(R (R Z5240 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u66 Z290 66),(R (R Z5598 u32 32) u96 96),(R u66 Z290 66),(R u66 Z290 66)⟩,⟨(R Z1207 u32 32),Z7350,(R Z1207 u32 32),(R Z1207 u32 32)⟩,Z2431,Z3818⟩,⟨⟨Z525,Z5734,Z525,Z525⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z7639 u44 44),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2697,(R (R Z4831 u32 32) u96 96)⟩,⟨⟨(R u7 Z720 7),(R Z6762 u52 52),(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1973 u118 118),(R u121 Z2961 121),Z5034⟩,⟨⟨(R u28 Z984 28),Z6931,(R u28 Z984 28),(R u28 Z984 28)⟩,(R Z2212 u44 44),Z3501,Z5303⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5615 u32 32) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1265 121),(R Z7470 u44 44),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u128 Z2486 128),Z3860⟩,⟨⟨(R u28 Z560 28),Z5765,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u1 Z1666 1),(R Z7729 u44 44),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2743 u54 54) u61 61),(R (R Z4908 u32 32) u96 96)⟩,⟨⟨(R Z779 u32 32),Z6810,(R Z779 u32 32),(R Z779 u32 32)⟩,(R u71 Z2010 71),(R u121 Z3059 121),(R (R Z5116 u32 32) u96 96)⟩,⟨⟨Z1049,(R Z7018 u44 44),Z1049,Z1049⟩,Z2241,Z3583,(R (R Z5350 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z367 71),(R (R Z5634 u32 32) u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u28 Z1347 28),(R Z7517 u82 82),(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2560,(R (R Z4139 u32 32) u96 96)⟩,⟨⟨Z615,Z5797,Z615,Z615⟩,⟨Z1808,(R Z7808 u44 44),Z1808,Z1808⟩,Z2852,Z4959⟩,⟨⟨(R u1 Z814 1),(R Z6867 u52 52),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u36 Z2047 36),Z3318,Z5154⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z7105 u52 52),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u46 Z2296 46),Z3654,Z5409⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24316 ok24316)
