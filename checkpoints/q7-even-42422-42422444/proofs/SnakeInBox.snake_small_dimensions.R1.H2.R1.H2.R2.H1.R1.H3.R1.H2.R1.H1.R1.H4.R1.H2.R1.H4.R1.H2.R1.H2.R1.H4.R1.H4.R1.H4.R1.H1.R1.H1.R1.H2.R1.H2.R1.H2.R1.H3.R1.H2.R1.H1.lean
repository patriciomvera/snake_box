import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s29040 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506545) (lf 7674737335355692335136) (lf 90117)) (node (lf 1318945) (lf 8633913979596758794264) (lf 1318945) (lf 1318945)) (node (lf 117111478853765) (lf 900819988549009462) (lf 117111478853765) (lf 117111478853765)) (node (lf 9076870068535266394278) (lf 6493884492663606050824) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1138699) (lf 954848891969896476) (lf 7453376415266868084784) (lf 1138699)) (node (lf 58827831877675) (lf 819740900531290140) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634058123378647646346) (lf 954865383637680186) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 135255098540210) (lf 828759097586614280) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 3422724115) (lf 963872583899070522) (lf 3422724115) (lf 3422724115)) (node (lf 91882494582086001678942224) (lf 918834384642424872) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430150867) (lf 8412697194487219961932) (lf 14430150867) (lf 14430150867)) (node (lf 3195157) (lf 936849886958714892) (lf 3195157) (lf 3195157))) (node (node (lf 10268876937) (lf 128651921014880) (lf 10268876937) (lf 10268876937)) (node (lf 4094124061) (lf 7379535393577343860780) (lf 4094124061) (lf 4094124061)) (node (lf 1826911) (lf 1053968763756265568) (lf 1826911) (lf 1826911)) (node (lf 3457347) (lf 7305703369191469744150) (lf 3457347) (lf 3457347)))) (node (node (node (lf 1335431) (lf 3187075) (lf 108863999754276) (lf 1335431)) (node (lf 88521290514584) (lf 8412670144302153367576) (lf 88521290514584) (lf 88521290514584)) (node (lf 56630687899719) (lf 8412679167994082541622) (lf 56630687899719) (lf 56630687899719)) (node (lf 13355992207350703931434) (lf 7674512142180183867400) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 112710479126669) (lf 116557292929064) (lf 999907981276201030) (lf 112710479126669)) (node (lf 8633913991695816810634) (lf 7527172387765978988572) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 112713499443340) (lf 102262635233338) (lf 112713499443340) (lf 112713499443340)) (node (lf 206716307161204) (lf 7305766411889671651336) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 46731190542357) (lf 981894675969933319) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282388627) (lf 1053944574500093992) (lf 12282388627) (lf 12282388627)) (node (lf 14295916741) (lf 8634040113371674230868) (lf 14295916741) (lf 14295916741)) (node (lf 3440925) (lf 6125039689778361270292) (lf 3440925) (lf 3440925))) (node (node (lf 120407194837147) (lf 126452897808486) (lf 120407194837147) (lf 120407194837147)) (node (lf 860289795624386718) (lf 7822338316140471222316) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1004422578034032798) (lf 720650715021967368) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3457357) (lf 7674755344256643710998) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630683653) (lf 116557292929035) (lf 1044931881713664038) (lf 4630683653)) (node (lf 55528357404707) (lf 1026904285441196056) (lf 55528357404707) (lf 55528357404707)) (node (lf 44535120453701) (lf 1026920778652483638) (lf 44535120453701) (lf 44535120453701)) (node (lf 13503521126143666798638) (lf 7231817306008113594376) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1433745) (lf 963864887317676076) (lf 1433745) (lf 1433745)) (node (lf 11812577450) (lf 8412670146501176623132) (lf 11812577450) (lf 11812577450)) (node (lf 16040714439) (lf 8043735289215570313288) (lf 16040714439) (lf 16040714439)) (node (lf 16040845503) (lf 1044957168468213768) (lf 16040845503) (lf 16040845503))) (node (node (lf 117108525670533) (lf 112159246712908) (lf 117108525670533) (lf 117108525670533)) (node (lf 11437512780695877238806) (lf 1026937269984591912) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14967038151) (lf 1053958868554301524) (lf 14967038151) (lf 14967038151)) (node (lf 3309863) (lf 1044931880505704468) (lf 3309863) (lf 3309863))) (node (node (lf 18143888187405) (lf 702645112806801432) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624713411) (lf 963864885774172204) (lf 13624713411) (lf 13624713411)) (node (lf 15772475619) (lf 909811795379175450) (lf 15772475619) (lf 15772475619)) (node (lf 3473755) (lf 8191246166121964421146) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1368199) (lf 83571944194072) (lf 8191291208715307974694) (lf 1368199)) (node (lf 88859811084653856798556166) (lf 6862963500321660567580) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 7822338323837052616762) (lf 1663051) (lf 1663051)) (node (lf 1007735) (lf 101164196855816) (lf 1007735) (lf 1007735))) (node (node (lf 3288473609) (lf 963870384875814966) (lf 3288473609) (lf 3288473609)) (node (lf 16040468655) (lf 1035913683719208988) (lf 16040468655) (lf 16040468655)) (node (lf 114912724066449) (lf 109959216627784) (lf 114912724066449) (lf 114912724066449)) (node (lf 3211529) (lf 7305631306099873546252) (lf 3211529) (lf 3211529))) (node (node (lf 118209782210711) (lf 1035945568885194763) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416630936) (lf 1053967664244621352) (lf 12416630936) (lf 12416630936)) (node (lf 14228717720) (lf 1053962166686449754) (lf 14228717720) (lf 14228717720)) (node (lf 3359035) (lf 6125039690877872898070) (lf 3359035) (lf 3359035))) (node (node (lf 6375612447) (lf 774702706307989528) (lf 6375612447) (lf 6375612447)) (node (lf 55531042086981) (lf 94566053969964) (lf 55531042086981) (lf 55531042086981)) (node (lf 15571132612) (lf 882802292242808880) (lf 15571132612) (lf 15571132612)) (node (lf 3408231) (lf 828759099197227040) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 155659) (lf 3424627) (lf 1044949473497317408) (lf 155659)) (node (lf 6509830175) (lf 7822320290746845429784) (lf 6509830175) (lf 6509830175)) (node (lf 125907840311429) (lf 8412634131997808754742) (lf 125907840311429) (lf 125907840311429)) (node (lf 9076870067985174806694) (lf 7674476113383164837896) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 614411) (lf 1035913683047514123) (lf 7674755358550294872112) (lf 614411)) (node (lf 90068884478223274941366282) (lf 819740902141902876) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921869) (lf 8634040099078023069754) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121147495) (lf 8191147077034557440008) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570256915) (lf 1053944574500093959) (lf 5570256915) (lf 5570256915)) (node (lf 11879694480) (lf 1035927976698888232) (lf 11879694480) (lf 11879694480)) (node (lf 14698602707) (lf 981896877006602316) (lf 14698602707) (lf 14698602707)) (node (lf 3162391) (lf 8191246158425383026700) (lf 3162391) (lf 3162391))) (node (node (lf 12416393353) (lf 8053850119) (lf 12416393353) (lf 12416393353)) (node (lf 1564735) (lf 8043618180232095678508) (lf 1564735) (lf 1564735)) (node (lf 53332690001999) (lf 128650914381920) (lf 53332690001999) (lf 53332690001999)) (node (lf 3211591) (lf 882806692101259286) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335443) (lf 3416479) (lf 891820483057057828) (lf 1335443)) (node (lf 2617548835) (lf 963853891194765336) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768159698950) (lf 963870383869182006) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 129207851638955) (lf 5903633718300100444168) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 112711552835717) (lf 126450682626059) (lf 1044943977952362558) (lf 112711552835717)) (node (lf 26941055131685) (lf 8412616103305648078876) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 1035930176393625658) (lf 6376005711) (lf 6376005711)) (node (lf 1007723) (lf 8191237149027105013768) (lf 1007723) (lf 1007723))) (node (node (lf 10182981044251920580612) (lf 109960223260744) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1507506) (lf 981894675969933352) (lf 1507506) (lf 1507506)) (node (lf 117112082825364) (lf 8486484175180238897236) (lf 117112082825364) (lf 117112082825364)) (node (lf 3211553) (lf 7674566191972782178324) (lf 3211553) (lf 3211553))) (node (node (lf 120409073901723) (lf 128651921129578) (lf 120409073901723) (lf 120409073901723)) (node (lf 175926021685296) (lf 8633995055385167888428) (lf 175926021685296) (lf 175926021685296)) (node (lf 193520556703776) (lf 101164197568520) (lf 193520556703776) (lf 193520556703776)) (node (lf 3342673) (lf 7010483408616565243930) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221568645) (lf 9060614155) (lf 909828290939273254) (lf 13221568645)) (node (lf 10773096719422698307588) (lf 1053925883742339096) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1477220814650114056) (lf 1053942375879884854) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16040943823) (lf 720650709586149384) (lf 16040943823) (lf 16040943823))) (node (node (lf 1695883) (lf 1035922479140667403) (lf 1695883) (lf 1695883)) (node (lf 3288719403) (lf 954848890963263516) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192783) (lf 8634031099575349706824) (lf 62128917192783) (lf 62128917192783)) (node (lf 3195139) (lf 7305577262904345001996) (lf 3195139) (lf 3195139))) (node (node (lf 1237015) (lf 116557293027412) (lf 1237015) (lf 1237015)) (node (lf 105015777091751) (lf 1026938369496236072) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430036119) (lf 8412697199984778100822) (lf 14430036119) (lf 14430036119)) (node (lf 3244331) (lf 7305793440084505690132) (lf 3244331) (lf 3244331))) (node (node (lf 10478020867438799912972) (lf 918817891967893528) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 14161600707) (lf 8634058105779951190060) (lf 14161600707) (lf 14161600707)) (node (lf 15772442787) (lf 882793496149786656) (lf 15772442787) (lf 15772442787)) (node (lf 3342687) (lf 891800691847495712) (lf 3342687) (lf 3342687)))) (node (node (node (lf 22541666230281) (lf 1035911484024225803) (lf 8781442906086034505770) (lf 22541666230281)) (node (lf 127005875364007) (lf 7895981168451274506268) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829979639883) (lf 8412634134196832010298) (lf 58829979639883) (lf 58829979639883)) (node (lf 1007715) (lf 6494001586253917896712) (lf 1007715) (lf 1007715))) (node (node (lf 5436219409) (lf 1053942375476805639) (lf 5436219409) (lf 5436219409)) (node (lf 12819226791) (lf 85769960947740) (lf 12819226791) (lf 12819226791)) (node (lf 114912791167120) (lf 1026930674257133640) (lf 114912791167120) (lf 114912791167120)) (node (lf 3326217) (lf 127552744357900) (lf 3326217) (lf 3326217))) (node (node (lf 1253401) (lf 119855827910746) (lf 1253401) (lf 1253401)) (node (lf 34638576050203) (lf 126451891093544) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765696389844703002650) (lf 8634103167064992415834) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3506491) (lf 7305631311597431685142) (lf 3506491) (lf 3506491))) (node (node (lf 4228112407) (lf 7822239225953552613400) (lf 4228112407) (lf 4228112407)) (node (lf 97926090784102505085681668) (lf 7896044233139708969014) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 65427854647335) (lf 127555160940592) (lf 65427854647335) (lf 65427854647335)) (node (lf 3359083) (lf 8191147090228696973344) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 548883) (lf 3252619) (lf 936839987327189028) (lf 548883)) (node (lf 6509830173) (lf 900803495874592792) (lf 6509830173) (lf 6509830173)) (node (lf 8412634141899923931268) (lf 918834387595395126) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638249672) (lf 5903624711100845686792) (lf 15638249672) (lf 15638249672))) (node (node (lf 1663115) (lf 85770967646236) (lf 882809992917844030) (lf 1663115)) (node (lf 102815948431523) (lf 7896044218846057807900) (lf 102815948431523) (lf 102815948431523)) (node (lf 1495239061920055308) (lf 8486484160886587736122) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 7986798647) (lf 882806691161735176) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161191059) (lf 102263642062906) (lf 14161191059) (lf 14161191059)) (node (lf 3691405347) (lf 900822184887795752) (lf 3691405347) (lf 3691405347)) (node (lf 14698569875) (lf 8634103159368411021388) (lf 14698569875) (lf 14698569875)) (node (lf 3293463) (lf 6493929535256949604372) (lf 3293463) (lf 3293463))) (node (node (lf 32437539397651) (lf 1053967666459263076) (lf 32437539397651) (lf 32437539397651)) (node (lf 4228309039) (lf 8633913990591875072044) (lf 4228309039) (lf 4228309039)) (node (lf 12913148743045081579550) (lf 1053967664647323748) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3342663) (lf 127555698081814) (lf 3342663) (lf 3342663)))) (node (node (node (lf 872488965) (lf 3539325) (lf 999907975236206628) (lf 872488965)) (node (lf 6644097059) (lf 981868289704280088) (lf 6644097059) (lf 6644097059)) (node (lf 127007486189767) (lf 981884782378696758) (lf 127007486189767) (lf 127007486189767)) (node (lf 129207784521898) (lf 828744803935240200) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 7527046280383705464964) (lf 819749693805658123) (lf 1044943978355015748) (lf 7527046280383705464964)) (node (lf 24741897609229) (lf 900805695434719260) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 102262635364410) (lf 6375989319) (lf 6375989319)) (node (lf 208915397509180) (lf 8191246156226359771144) (lf 208915397509180) (lf 208915397509180))) (node (node (lf 10537312403) (lf 1053952273296474184) (lf 10537312403) (lf 10537312403)) (node (lf 1499191) (lf 109958679560232) (lf 1499191) (lf 1499191)) (node (lf 52232641372183) (lf 1035944469373648980) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195173) (lf 936830091722522644) (lf 3195173) (lf 3195173))) (node (node (lf 8043618171440365453450) (lf 702645107438092312) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 175925887369248) (lf 8043735273822407524396) (lf 175925887369248) (lf 175925887369248)) (node (lf 7181492323) (lf 720652914447876108) (lf 7181492323) (lf 7181492323)) (node (lf 3473749) (lf 7305658335394219212826) (lf 3473749) (lf 3473749)))) (node (node (node (lf 882786900221427845) (lf 774702707851493400) (lf 1044939578295173158) (lf 882786900221427845)) (node (lf 30239321546787) (lf 918820090991149084) (lf 30239321546787) (lf 30239321546787)) (node (lf 15638012103) (lf 7822320309438543102010) (lf 15638012103) (lf 15638012103)) (node (lf 1076488969238724782) (lf 7010483398720960593928) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1433759) (lf 94566053412871) (lf 1433759) (lf 1433759)) (node (lf 3154468903) (lf 1035913683048071196) (lf 3154468903) (lf 3154468903)) (node (lf 62127843418129) (lf 963880279473832008) (lf 62127843418129) (lf 62127843418129)) (node (lf 3326211) (lf 7305586270103599759372) (lf 3326211) (lf 3326211))) (node (node (lf 47832446984211) (lf 1053958870366240852) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015642841255) (lf 1053962166686400552) (lf 105015642841255) (lf 105015642841255)) (node (lf 14430150857) (lf 117655798022230) (lf 14430150857) (lf 14430150857)) (node (lf 3457325) (lf 8191246162823429537812) (lf 3457325) (lf 3457325))) (node (node (lf 720662262378037388) (lf 6715389545532692463640) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8338874188302428700867) (lf 1053936877919010860) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1603345245797105700) (lf 1071944680097038368) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3490145) (lf 828753601639006240) (lf 3490145) (lf 3490145)))) (node (node (node (lf 79791760605864921497911300) (lf 83572212826136) (lf 882806693846089776) (lf 79791760605864921497911300)) (node (lf 1035927981531652230) (lf 8633850931400998748188) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 129206375243971) (lf 918836586618650682) (lf 129206375243971) (lf 129206375243971)) (node (lf 679987) (lf 7305658325498614562824) (lf 679987) (lf 679987))) (node (node (lf 14026940557) (lf 100063074762763) (lf 14026940557) (lf 14026940557)) (node (lf 62125695688745) (lf 918828887084204072) (lf 62125695688745) (lf 62125695688745)) (node (lf 6107603027) (lf 109959216758856) (lf 6107603027) (lf 6107603027)) (node (lf 3326221) (lf 1044926382410612748) (lf 3326221) (lf 3326221))) (node (node (lf 18143619751945) (lf 119855828041818) (lf 18143619751945) (lf 18143619751945)) (node (lf 94905178115550791936065562) (lf 7379517379178834346028) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610245066907) (lf 1035947769116541018) (lf 122610245066907) (lf 122610245066907)) (node (lf 3350935) (lf 891795194289356822) (lf 3350935) (lf 3350935))) (node (node (lf 12819112095) (lf 8633895965198249279512) (lf 12819112095) (lf 12819112095)) (node (lf 117111478853827) (lf 8486340043499488362550) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407277777123) (lf 15570763899) (lf 131407277777123) (lf 131407277777123)) (node (lf 3539307) (lf 882806692772347936) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 882802288551657508) (lf 1204357)) (node (lf 87046200935750735069642768) (lf 8633995044390051610648) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 47833655337027) (lf 8486457137089800208438) (lf 47833655337027) (lf 47833655337027)) (node (lf 61030076604459) (lf 7010429355525432049672) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000833945388945089052676) (lf 100064618266664) (lf 999906881764573252) (lf 81000833945388945089052676)) (node (lf 129205167055019) (lf 8486340029205837201436) (lf 129205167055019) (lf 129205167055019)) (node (lf 114362968260804) (lf 1026922976333529146) (lf 114362968260804) (lf 114362968260804)) (node (lf 2023607) (lf 999900281473581064) (lf 2023607) (lf 2023607))) (node (node (lf 14161240211) (lf 954873077803057159) (lf 14161240211) (lf 14161240211)) (node (lf 1466531) (lf 981886979388424232) (lf 1466531) (lf 1466531)) (node (lf 1531287650685304900) (lf 1053954470507790412) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3244315) (lf 8191029990041315360788) (lf 3244315) (lf 3244315))) (node (node (lf 85231410240267290920763402) (lf 125353386246244) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819325111) (lf 8043681230626878980140) (lf 12819325111) (lf 12819325111)) (node (lf 14967070927) (lf 126451891175526) (lf 14967070927) (lf 14967070927)) (node (lf 3195211) (lf 7453376400973216923670) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1409392645) (lf 9060024331) (lf 828759099599880230) (lf 1409392645)) (node (lf 12013887651) (lf 83570400690200) (lf 12013887651) (lf 12013887651)) (node (lf 7896134315035445444742) (lf 100063611977782) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129856929871) (lf 8191029983444245594120) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 81605370723245044590002182) (lf 900814492802809900) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11068316686594672508940) (lf 8486421093999130017820) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 13893198023) (lf 8486421118188385828936) (lf 13893198023) (lf 13893198023)) (node (lf 1958079) (lf 1044946173351772168) (lf 1958079) (lf 1958079))) (node (node (lf 10268876933) (lf 981896878013235276) (lf 10268876933) (lf 10268876933)) (node (lf 65425170161687) (lf 112157702848552) (lf 65425170161687) (lf 65425170161687)) (node (lf 12618104422856248672278) (lf 8634103163766457532500) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3162407) (lf 1044926382947483668) (lf 3162407) (lf 3162407))) (node (node (lf 18143888236557) (lf 7379400274593406222360) (lf 18143888236557) (lf 18143888236557)) (node (lf 5570617411) (lf 954857686519414828) (lf 5570617411) (lf 5570617411)) (node (lf 15504023779) (lf 936830094205911060) (lf 15504023779) (lf 15504023779)) (node (lf 3490135) (lf 891813891624452122) (lf 3490135) (lf 3490135)))) (node (node (node (lf 319495) (lf 900803497686532120) (lf 7674737338654227218470) (lf 319495)) (node (lf 30239724199971) (lf 1053928081825529884) (lf 30239724199971) (lf 30239724199971)) (node (lf 15638077641) (lf 8486403096093294919738) (lf 15638077641) (lf 15638077641)) (node (lf 1657386792661942320) (lf 7674566185375712411656) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1140957193) (lf 900819990092513334) (lf 1140957193) (lf 1140957193)) (node (lf 7449600047) (lf 8486529180390187106332) (lf 7449600047) (lf 7449600047)) (node (lf 62128917192721) (lf 8634058121173113978952) (lf 62128917192721) (lf 62128917192721)) (node (lf 3514795) (lf 7010456379322219577356) (lf 3514795) (lf 3514795))) (node (node (lf 84023517546408279848181766) (lf 116556286296075) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9076626847213796245654) (lf 126450683084840) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14363033800) (lf 1053959968602800214) (lf 14363033800) (lf 14363033800)) (node (lf 3359031) (lf 1044949472692011028) (lf 3359031) (lf 3359031))) (node (node (lf 87971467526284) (lf 8043555118842196099096) (lf 87971467526284) (lf 87971467526284)) (node (lf 55531042021443) (lf 1035922479812231212) (lf 55531042021443) (lf 55531042021443)) (node (lf 127558718603460) (lf 127554489901094) (lf 127558718603460) (lf 127558718603460)) (node (lf 3457381) (lf 1044926383752790048) (lf 3457381) (lf 3457381)))) (node (node (node (lf 7379382255801213173892) (lf 900805696441352220) (lf 7305766433879904206896) (lf 7379382255801213173892)) (node (lf 26940786647049) (lf 7379517370382741323804) (lf 26940786647049) (lf 26940786647049)) (node (lf 129207314768067) (lf 8412670162993851039802) (lf 129207314768067) (lf 129207314768067)) (node (lf 2023603) (lf 1044926382142177288) (lf 2023603) (lf 2023603))) (node (node (lf 14027071633) (lf 900822189384204346) (lf 14027071633) (lf 14027071633)) (node (lf 7583703085) (lf 1026915279751708712) (lf 7583703085) (lf 7583703085)) (node (lf 5839151171) (lf 954875278705459276) (lf 5839151171) (lf 5839151171)) (node (lf 3260687) (lf 828759097855049740) (lf 3260687) (lf 3260687))) (node (node (lf 101715094462613) (lf 125351037239307) (lf 101715094462613) (lf 101715094462613)) (node (lf 104466155454618) (lf 8486322023603420708908) (lf 104466155454618) (lf 104466155454618)) (node (lf 122060489244826) (lf 1035953265466703968) (lf 122060489244826) (lf 122060489244826)) (node (lf 3473729) (lf 7305658333195195957270) (lf 3473729) (lf 3473729))) (node (node (lf 14966579355) (lf 7527109335172172431384) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182403) (lf 8043681236124437119030) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407277777063) (lf 5460866824533992112136) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408241) (lf 127555698163744) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 155653) (lf 3539313) (lf 8191246169420499304480) (lf 155653)) (node (lf 2214846493) (lf 837753101091291160) (lf 2214846493) (lf 2214846493)) (node (lf 125907571875973) (lf 900819989085880374) (lf 125907571875973) (lf 125907571875973)) (node (lf 8781695141208057757862) (lf 828739306377019400) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 106507) (lf 963856091224653852) (lf 7674737344151785357360) (lf 106507)) (node (lf 58827831894059) (lf 8412535038512355262492) (lf 58827831894059) (lf 58827831894059)) (node (lf 8634058124478159274122) (lf 8043744288718243676218) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 991349) (lf 7231916385199915925512) (lf 991349) (lf 991349))) (node (node (lf 1812127763) (lf 981886982677020730) (lf 1812127763) (lf 1812127763)) (node (lf 97318457409680) (lf 954863182198259752) (lf 97318457409680) (lf 97318457409680)) (node (lf 14698586323) (lf 8486484170782192386124) (lf 14698586323) (lf 14698586323)) (node (lf 3227925) (lf 7305766414088694906892) (lf 3227925) (lf 3227925))) (node (node (lf 12416393365) (lf 128649974775819) (lf 12416393365) (lf 12416393365)) (node (lf 499757) (lf 7527109346167288709164) (lf 499757) (lf 499757)) (node (lf 53332690034775) (lf 126451354222688) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178821) (lf 7674638250666331865110) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597575) (lf 3219847) (lf 114361557975076) (lf 1597575)) (node (lf 88521290514576) (lf 8634031073187070640152) (lf 88521290514576) (lf 88521290514576)) (node (lf 98530627489893313900199942) (lf 8486466144289054965814) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407411962059) (lf 8191020976244990836744) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 112711552868493) (lf 117656804573224) (lf 936859785516154954) (lf 112711552868493)) (node (lf 8633913990596238000266) (lf 7822320292945868685340) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114362968211596) (lf 8634103149472806371386) (lf 114362968211596) (lf 114362968211596)) (node (lf 206716307161204) (lf 7674701293364533772296) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 46731190509573) (lf 981894678989979720) (lf 46731190509573) (lf 46731190509573)) (node (lf 12550824099) (lf 102262098051112) (lf 12550824099) (lf 12550824099)) (node (lf 14295916693) (lf 963886876006727764) (lf 14295916693) (lf 14295916693)) (node (lf 3490077) (lf 828750302298767380) (lf 3490077) (lf 3490077))) (node (node (lf 102814874558611) (lf 126451354222603) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228259873) (lf 7896125292435443646508) (lf 4228259873) (lf 4228259873)) (node (lf 53332689952801) (lf 720650715424620552) (lf 53332689952801) (lf 53332689952801)) (node (lf 3490125) (lf 8191291199919214952470) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4630814725) (lf 117656804573195) (lf 8781442903887011250214) (lf 4630814725)) (node (lf 55528357437477) (lf 1026904285978066968) (lf 55528357437477) (lf 55528357437477)) (node (lf 40136939708425) (lf 8634112154473037873206) (lf 40136939708425) (lf 40136939708425)) (node (lf 13503521126143398363182) (lf 7305604282303086018568) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1695889) (lf 981879285827190828) (lf 1695889) (lf 1695889)) (node (lf 96768634470540) (lf 8486457122796149047324) (lf 96768634470540) (lf 96768634470540)) (node (lf 1712209) (lf 954873078608461896) (lf 1712209) (lf 1712209)) (node (lf 135255903944894) (lf 1071984263790706696) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 14295474325) (lf 963886877550231636) (lf 14295474325) (lf 14295474325)) (node (lf 105015777091763) (lf 1053958868151468072) (lf 105015777091763) (lf 105015777091763)) (node (lf 16577716439) (lf 1053958869091172436) (lf 16577716439) (lf 16577716439)) (node (lf 3457321) (lf 891813891221798932) (lf 3457321) (lf 3457321))) (node (node (lf 33537319477269) (lf 819738698689347608) (lf 33537319477269) (lf 33537319477269)) (node (lf 14161584323) (lf 963864886311043116) (lf 14161584323) (lf 14161584323)) (node (lf 15504007363) (lf 747685507328426016) (lf 15504007363) (lf 15504007363)) (node (lf 3490139) (lf 747685501624156192) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1630343) (lf 83572212629528) (lf 1044949473899970598) (lf 1630343)) (node (lf 88859811120682653817520134) (lf 7379472334386467536924) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 50033081294923) (lf 7896125300132025040954) (lf 50033081294923) (lf 50033081294923)) (node (lf 974947) (lf 891787497707962376) (lf 974947) (lf 974947))) (node (node (lf 5435957257) (lf 981884783385329718) (lf 5435957257) (lf 5435957257)) (node (lf 11745452199) (lf 1035913684256079900) (lf 11745452199) (lf 11745452199)) (node (lf 114912791199944) (lf 8486529204579442917448) (lf 114912791199944) (lf 114912791199944)) (node (lf 3227913) (lf 7674566187574735667212) (lf 3227913) (lf 3227913))) (node (node (lf 6715326495144419672198) (lf 117656804786262) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1531963) (lf 125351842578472) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 119854284406874) (lf 1794139) (lf 1794139)) (node (lf 3391803) (lf 6493974572352735019030) (lf 3391803) (lf 3391803))) (node (node (lf 2080595991) (lf 774702706844860440) (lf 2080595991) (lf 2080595991)) (node (lf 46734412128261) (lf 7379535399074901999670) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892455) (lf 909823889604427824) (lf 1892455) (lf 1892455)) (node (lf 3424615) (lf 7305703374689027883040) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 286731) (lf 3473779) (lf 792724797103849508) (lf 286731)) (node (lf 2214830105) (lf 900803494800850968) (lf 2214830105) (lf 2214830105)) (node (lf 125908377182341) (lf 8486421108292781178934) (lf 125908377182341) (lf 125908377182341)) (node (lf 128108608659657) (lf 8190984947447971807240) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1155211) (lf 1053928083772227612) (lf 8191291214212866113584) (lf 1155211)) (node (lf 90068884532267569981440010) (lf 7379535384781250838556) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388872717) (lf 963872582892437562) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147479) (lf 1044931879700398088) (lf 8121147479) (lf 8121147479))) (node (node (lf 10134659219) (lf 1053944576715079738) (lf 10134659219) (lf 10134659219)) (node (lf 11879678096) (lf 1053942375476805672) (lf 11879678096) (lf 11879678096)) (node (lf 14430134467) (lf 1035940071327137868) (lf 14430134467) (lf 14430134467)) (node (lf 3211543) (lf 8191291194421656813580) (lf 3211543) (lf 3211543))) (node (node (lf 6789122479188201341064) (lf 9060679776) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4228341815) (lf 837764095133827116) (lf 4228341815) (lf 4228341815)) (node (lf 53332690001951) (lf 8053981280) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227975) (lf 891813891356016662) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597587) (lf 3441021) (lf 936856480001851428) (lf 1597587)) (node (lf 2885984291) (lf 981868288093667352) (lf 2885984291) (lf 2885984291)) (node (lf 118210990497987) (lf 8412697182392592056374) (lf 118210990497987) (lf 118210990497987)) (node (lf 130857656139978) (lf 675614713312362504) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 112711552966797) (lf 9060614184) (lf 1044949475510583358) (lf 112711552966797)) (node (lf 33538393350187) (lf 8486403079600620503068) (lf 33538393350187) (lf 33538393350187)) (node (lf 7449747535) (lf 1035930176930496570) (lf 7449747535) (lf 7449747535)) (node (lf 1007707) (lf 1044942874816839688) (lf 1007707) (lf 1007707))) (node (node (lf 10182981046450943836164) (lf 1026930675263766600) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12349489300) (lf 109957605818408) (lf 12349489300) (lf 12349489300)) (node (lf 1761367) (lf 8634058127770183745620) (lf 1761367) (lf 1761367)) (node (lf 3244321) (lf 8191075026037589147668) (lf 3244321) (lf 3244321))) (node (node (lf 120409073868947) (lf 128652189565034) (lf 120409073868947) (lf 120409073868947)) (node (lf 175926021685280) (lf 918828889500385324) (lf 175926021685280) (lf 175926021685280)) (node (lf 1859683) (lf 891787500862357512) (lf 1859683) (lf 1859683)) (node (lf 3375445) (lf 7305631313796454940698) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10000375941) (lf 9060679691) (lf 936849888703545382) (lf 10000375941)) (node (lf 88255274378863047984037892) (lf 83570937692184) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1477224663142137864) (lf 1053942376416755766) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 16040943791) (lf 6125039683181291503624) (lf 16040943791) (lf 16040943791))) (node (node (lf 1302663) (lf 1053936879865249836) (lf 1302663) (lf 1302663)) (node (lf 3288719399) (lf 963856090218020892) (lf 3288719399) (lf 3288719399)) (node (lf 53331750395977) (lf 954873079682203720) (lf 53331750395977) (lf 53331750395977)) (node (lf 3227907) (lf 7674512144379207122956) (lf 3227907) (lf 3227907))) (node (node (lf 30238247673875) (lf 116554675683339) (lf 30238247673875) (lf 30238247673875)) (node (lf 105015777091735) (lf 117655797940264) (lf 105015777091735) (lf 105015777091735)) (node (lf 16577650839) (lf 8634058128869695373398) (lf 16577650839) (lf 16577650839)) (node (lf 3260715) (lf 7674728321559367811092) (lf 3260715) (lf 3260715))) (node (node (lf 88521223397525) (lf 83569326489624) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235342531) (lf 981879284283686956) (lf 15235342531) (lf 15235342531)) (node (lf 8634112179769926238370) (lf 891800695404544032) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3375457) (lf 936836688792289312) (lf 3375457) (lf 3375457)))) (node (node (node (lf 40134926082057) (lf 1053925882802143239) (lf 891813892698193962) (lf 40134926082057)) (node (lf 819750800901554310) (lf 774704904257503260) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99739700883462732043010058) (lf 8486421110491804434490) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1007699) (lf 828753600028393480) (lf 1007699) (lf 1007699))) (node (node (lf 9731940489) (lf 1053942377423388726) (lf 9731940489) (lf 9731940489)) (node (lf 16040452263) (lf 819749693805658152) (lf 16040452263) (lf 16040452263)) (node (lf 114912656949392) (lf 1035937873511891016) (lf 114912656949392) (lf 114912656949392)) (node (lf 3178765) (lf 6494001588452941152268) (lf 3178765) (lf 3178765))) (node (node (lf 18143619768341) (lf 119853210615819) (lf 18143619768341) (lf 18143619768341)) (node (lf 94905178124558541550665770) (lf 128650914381864) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12765696389844702937114) (lf 1026940569324912730) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3522875) (lf 7674566193072293806102) (lf 3522875) (lf 3522875))) (node (node (lf 6375596055) (lf 819738701508034584) (lf 6375596055) (lf 6375596055)) (node (lf 97926681079912863791333380) (lf 8043618185729653817398) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13208400242012121219142) (lf 127555160989744) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3391851) (lf 1044931881311010848) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 548899) (lf 3375481) (lf 127554489204772) (lf 548899)) (node (lf 2214797329) (lf 900803496411463704) (lf 2214797329) (lf 2214797329)) (node (lf 8412670170696942895236) (lf 8043735279319965663286) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638233288) (lf 6124985639985762959368) (lf 15638233288) (lf 15638233288))) (node (node (lf 1155085) (lf 85771236081692) (lf 891817192172601406) (lf 1155085)) (node (lf 129204227498147) (lf 8043618171436002656284) (lf 129204227498147) (lf 129204227498147)) (node (lf 114912724082885) (lf 8634058113476532584506) (lf 114912724082885) (lf 114912724082885)) (node (lf 7986667575) (lf 891813890416492552) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403111059) (lf 102263910498362) (lf 10403111059) (lf 10403111059)) (node (lf 3691405331) (lf 918836583665713192) (lf 3691405331) (lf 3691405331)) (node (lf 8043744303020015894674) (lf 1026932873280389196) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3326231) (lf 828744804740546580) (lf 3326231) (lf 3326231))) (node (node (lf 50031738724379) (lf 125353386180708) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228309023) (lf 837764096207568940) (lf 4228309023) (lf 4228309023)) (node (lf 122610245099727) (lf 1053967665184194660) (lf 122610245099727) (lf 122610245099727)) (node (lf 3457353) (lf 7674701301061115166742) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1409359877) (lf 3383707) (lf 127556636950564) (lf 1409359877)) (node (lf 11476983971) (lf 1026904284635856920) (lf 11476983971) (lf 11476983971)) (node (lf 127008023060679) (lf 1026920777310273590) (lf 127008023060679) (lf 127008023060679)) (node (lf 1071985919098699946) (lf 7231799291609604079624) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 7527046286980775231620) (lf 819749699509993516) (lf 1044949475913236548) (lf 7527046286980775231620)) (node (lf 33538393350181) (lf 7822338307344378200092) (lf 33538393350181) (lf 33538393350181)) (node (lf 7449731143) (lf 7822338331533634011208) (lf 7449731143) (lf 7449731143)) (node (lf 2023663) (lf 1044943974328483848) (lf 2023663) (lf 2023663))) (node (node (lf 14295408787) (lf 109960223391816) (lf 14295408787) (lf 14295408787)) (node (lf 34638307680279) (lf 109959216431144) (lf 34638307680279) (lf 34638307680279)) (node (lf 65427317907479) (lf 1053958868151566420) (lf 65427317907479) (lf 65427317907479)) (node (lf 3227941) (lf 6494001592850987663380) (lf 3227941) (lf 3227941))) (node (node (lf 8043618172539877081226) (lf 6346382606463792283672) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4765294659) (lf 954857685445673004) (lf 4765294659) (lf 4765294659)) (node (lf 6913024067) (lf 891789699885613068) (lf 6913024067) (lf 6913024067)) (node (lf 3490133) (lf 6494019610548032061466) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1105927) (lf 819738704125280280) (lf 7305793449980110340134) (lf 1105927)) (node (lf 30239724216359) (lf 954848888546983964) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027399365) (lf 8043681238323460374586) (lf 14027399365) (lf 14027399365)) (node (lf 62129856716849) (lf 7231844327605877866504) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1695903) (lf 94567060668460) (lf 1695903) (lf 1695903)) (node (lf 7449468971) (lf 1053928081825988636) (lf 7449468971) (lf 7449468971)) (node (lf 62128917192777) (lf 981894676372734024) (lf 62128917192777) (lf 62128917192777)) (node (lf 3350935) (lf 7674521151578461880332) (lf 3350935) (lf 3350935))) (node (node (lf 47832447049751) (lf 116557293158484) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015642841239) (lf 119854284357672) (lf 105015642841239) (lf 105015642841239)) (node (lf 14430150809) (lf 8634103164865969160278) (lf 14430150809) (lf 14430150809)) (node (lf 3522861) (lf 1044943975133790228) (lf 3522861) (lf 3522861))) (node (node (lf 87971467575444) (lf 6862963498122637312024) (lf 87971467575444) (lf 87971467575444)) (node (lf 1613893) (lf 94566053838892) (lf 1613893) (lf 1613893)) (node (lf 13134604253569890156580) (lf 792724801734443046) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3514795) (lf 7231871362397781671968) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760605869320014209030) (lf 85770966990876) (lf 891813893100847152) (lf 79791760605869320014209030)) (node (lf 26940786663461) (lf 774704905331245084) (lf 26940786663461) (lf 26940786663461)) (node (lf 129207314784459) (lf 7896161328929044070458) (lf 129207314784459) (lf 129207314784459)) (node (lf 111830139851395718072385586) (lf 7453232278088559411208) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11879456905) (lf 100063611633671) (lf 11879456905) (lf 11879456905)) (node (lf 7583703087) (lf 954857684640038952) (lf 7583703087) (lf 7583703087)) (node (lf 5704933443) (lf 8043735291414593568844) (lf 5704933443) (lf 5704933443)) (node (lf 3162383) (lf 7305676342096147333132) (lf 3162383) (lf 3162383))) (node (node (lf 1261025489527685140) (lf 119856096542810) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 105015911276699) (lf 7822239236948668891180) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245001371) (lf 1053962167089184858) (lf 122610245001371) (lf 122610245001371)) (node (lf 3375425) (lf 936831191234150422) (lf 3375425) (lf 3375425))) (node (node (lf 14966595743) (lf 819738702581776408) (lf 14966595743) (lf 14966595743)) (node (lf 125907571876035) (lf 8633913996089433210934) (lf 125907571876035) (lf 125907571876035)) (node (lf 128108608643239) (lf 127556503167044) (lf 128108608643239) (lf 128108608643239)) (node (lf 3162479) (lf 891813892027105312) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1335429) (lf 3473785) (lf 891809487940616228) (lf 1335429)) (node (lf 88521357631641) (lf 918817894920978456) (lf 88521357631641) (lf 88521357631641)) (node (lf 56629748359235) (lf 8634031089679745056822) (lf 56629748359235) (lf 56629748359235)) (node (lf 13355992209000575549514) (lf 7231790284410349322248) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 81000834017446539126980612) (lf 102263641554984) (lf 127556503666756) (lf 81000834017446539126980612)) (node (lf 129205167022243) (lf 8633913981795782049820) (lf 129205167022243) (lf 129205167022243)) (node (lf 936861435992506508) (lf 1035930175722487866) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16577781975) (lf 127555697967112) (lf 16577781975) (lf 16577781975))) (node (node (lf 7748434236364146507923) (lf 954873081225707592) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466515) (lf 102261024309288) (lf 1466515) (lf 1466515)) (node (lf 1531287650685304852) (lf 1053954471044661324) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3277083) (lf 6125012668180596998164) (lf 3277083) (lf 3277083))) (node (node (lf 85232590831888008332066826) (lf 125352379449355) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819325103) (lf 900814489917128748) (lf 12819325103) (lf 12819325103)) (node (lf 14967070879) (lf 128650914431082) (lf 14967070879) (lf 14967070879)) (node (lf 3244363) (lf 7674737329858134196246) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483134469) (lf 100064618266635) (lf 7305703377987562766374) (lf 2483134469)) (node (lf 15235113123) (lf 83570937561112) (lf 15235113123) (lf 15235113123)) (node (lf 8486430125394151096454) (lf 8486529194683838267446) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129856929839) (lf 1044917586049024008) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1187979) (lf 918828891043889196) (lf 1187979) (lf 1187979)) (node (lf 11068316686594672459788) (lf 8633995046589074866204) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14966972619) (lf 8633995070778330677320) (lf 14966972619) (lf 14966972619)) (node (lf 1827007) (lf 8191291192222633558024) (lf 1827007) (lf 1827007))) (node (node (lf 117108257235077) (lf 112159246516300) (lf 117108257235077) (lf 117108257235077)) (node (lf 65424633159703) (lf 112158239719464) (lf 65424633159703) (lf 65424633159703)) (node (lf 14967038163) (lf 1026937270790029396) (lf 14967038163) (lf 14967038163)) (node (lf 3211559) (lf 7305676346494193844244) (lf 3211559) (lf 3211559))) (node (node (lf 33537319477275) (lf 702645111196188696) (lf 33537319477275) (lf 33537319477275)) (node (lf 6644359235) (lf 954857687056285740) (lf 6644359235) (lf 6644359235)) (node (lf 15772459235) (lf 936830094608564244) (lf 15772459235) (lf 15772459235)) (node (lf 3359067) (lf 7305793443383040573466) (lf 3359067) (lf 3359067)))) (node (node (node (lf 581639) (lf 954846692946640920) (lf 8191246172719034187814) (lf 581639)) (node (lf 56628540137507) (lf 85769423487004) (lf 56628540137507) (lf 56628540137507)) (node (lf 14027399305) (lf 8633977048683239768122) (lf 14027399305) (lf 14027399305)) (node (lf 202317723467824) (lf 8191075019440519381000) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 2214731789) (lf 954863182198259719) (lf 2214731789) (lf 2214731789)) (node (lf 11879702699) (lf 8634103132980131954716) (lf 11879702699) (lf 11879702699)) (node (lf 101553310987325458780586000) (lf 981894677446475848) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3547567) (lf 7305604284502109274124) (lf 3547567) (lf 3547567))) (node (node (lf 84023517546408279781031942) (lf 117656804655190) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651826838) (lf 128649974775848) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14363033752) (lf 117655798153302) (lf 14363033752) (lf 14363033752)) (node (lf 3408183) (lf 828747003898052630) (lf 3408183) (lf 3408183))) (node (node (lf 2214846491) (lf 774702705234247704) (lf 2214846491) (lf 2214846491)) (node (lf 46734412161093) (lf 1035922480349102124) (lf 46734412161093) (lf 46734412161093)) (node (lf 15571132642) (lf 101166881873968) (lf 15571132642) (lf 15571132642)) (node (lf 3506533) (lf 6494019613846566944800) (lf 3506533) (lf 3506533)))) (node (node (node (lf 900799099506311300) (lf 900805696709787676) (lf 7305793455477668479024) (lf 900799099506311300)) (node (lf 1333091880732508196) (lf 7527091322972686172188) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 8043708269824413548682) (lf 8486457139288823463994) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859795) (lf 7231889363602151653384) (lf 1859795) (lf 1859795))) (node (node (lf 14027202705) (lf 918836583665713159) (lf 14027202705) (lf 14027202705)) (node (lf 3288670225) (lf 1053936877918584872) (lf 3288670225) (lf 3288670225)) (node (lf 5839151123) (lf 954875279242330188) (lf 5839151123) (lf 5839151123)) (node (lf 3293455) (lf 7305703363693911605260) (lf 3293455) (lf 3293455))) (node (node (lf 12416393367) (lf 126452897726560) (lf 12416393367) (lf 12416393367)) (node (lf 102816283967642) (lf 8633895976193365557292) (lf 102816283967642) (lf 102816283967642)) (node (lf 122060489179290) (lf 1053967664244621408) (lf 122060489179290) (lf 122060489179290)) (node (lf 3506497) (lf 7674593214670058078230) (lf 3506497) (lf 3506497))) (node (node (lf 12819095703) (lf 7896044216647034552344) (lf 12819095703) (lf 12819095703)) (node (lf 125907840344261) (lf 8412616117599299239990) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143526599) (lf 5682227753418909384712) (lf 131407143526599) (lf 131407143526599)) (node (lf 3441009) (lf 7305766425083811184672) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 286725) (lf 3359091) (lf 1044943975939096608) (lf 286725)) (node (lf 53328528793629) (lf 837753101628162072) (lf 53328528793629) (lf 53328528793629)) (node (lf 125908377247941) (lf 7822338321638029361206) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076843046387410583718) (lf 7231754255613330292744) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 221195) (lf 85770967449628) (lf 1044943977012838448) (lf 221195)) (node (lf 58827831861283) (lf 8633895967397272535068) (lf 58827831861283) (lf 58827831861283)) (node (lf 1679437) (lf 963872581281824826) (lf 1679437) (lf 1679437)) (node (lf 958565) (lf 7305703361494888349704) (lf 958565) (lf 958565))) (node (node (lf 3422740499) (lf 102263641866298) (lf 3422740499) (lf 3422740499)) (node (lf 11879694508) (lf 963870381587218472) (lf 11879694508) (lf 11879694508)) (node (lf 14295916739) (lf 8634058123372137234508) (lf 14295916739) (lf 14295916739)) (node (lf 3277077) (lf 7674701295563557027852) (lf 3277077) (lf 3277077))) (node (node (lf 10805780617) (lf 9060614240) (lf 10805780617) (lf 10805780617)) (node (lf 499741) (lf 7822257251347178405932) (lf 499741) (lf 499741)) (node (lf 53332690034767) (lf 126451891093600) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195205) (lf 1044931880639922198) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335435) (lf 3375485) (lf 15570763812) (lf 1335435)) (node (lf 88521290481808) (lf 954846691940007960) (lf 88521290481808) (lf 88521290481808)) (node (lf 98531217785703672605851654) (lf 8634040096878999814198) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407411962027) (lf 1044916486537379848) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 95118293049477) (lf 9060483112) (lf 7453376422963449479230) (lf 95118293049477)) (node (lf 8633913991695749628042) (lf 8043681221830785957916) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436465227) (lf 1026922977138868282) (lf 5436465227) (lf 5436465227)) (node (lf 206716307161204) (lf 1044939576281907208) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10182728842672787832836) (lf 981894675969933323) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12550824083) (lf 102262634922024) (lf 12550824083) (lf 12550824083)) (node (lf 117112149942421) (lf 963886876543598676) (lf 117112149942421) (lf 117112149942421)) (node (lf 3522845) (lf 7010483405318030360596) (lf 3522845) (lf 3522845))) (node (node (lf 120407060603027) (lf 126452897874022) (lf 120407060603027) (lf 120407060603027)) (node (lf 4094042145) (lf 8043699245025388494892) (lf 4094042145) (lf 4094042145)) (node (lf 193520556818512) (lf 792708309462679560) (lf 193520556818512) (lf 193520556818512)) (node (lf 3539277) (lf 1044949472826228758) (lf 3539277) (lf 3539277)))) (node (node (node (lf 9463472261) (lf 9060483083) (lf 882806693175001126) (lf 9463472261)) (node (lf 55528088969221) (lf 1035911485232824344) (lf 55528088969221) (lf 55528088969221)) (node (lf 44535120453641) (lf 1035927977370370102) (lf 44535120453641) (lf 44535120453641)) (node (lf 13503516619794991923246) (lf 7674539163777948139528) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1302667) (lf 94567060471852) (lf 1302667) (lf 1302667)) (node (lf 11611226252) (lf 8634031075386093895708) (lf 11611226252) (lf 11611226252)) (node (lf 53331750412361) (lf 8412670170690432434248) (lf 53331750412361) (lf 53331750412361)) (node (lf 3162371) (lf 6124985642184786214924) (lf 3162371) (lf 3162371))) (node (node (lf 14295408773) (lf 981901276059746388) (lf 14295408773) (lf 14295408773)) (node (lf 101717107957927) (lf 116556286296104) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967038103) (lf 116556286525524) (lf 14967038103) (lf 14967038103)) (node (lf 3162411) (lf 936849887495585812) (lf 3162411) (lf 3162411))) (node (node (lf 10478020867438799962132) (lf 837753097467265048) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 15235326147) (lf 981879283209945132) (lf 15235326147) (lf 15235326147)) (node (lf 15504007331) (lf 792721503199559712) (lf 15504007331) (lf 15504007331)) (node (lf 3277151) (lf 792721498568949792) (lf 3277151) (lf 3277151)))) (node (node (node (lf 22541666164741) (lf 1026904286984699928) (lf 7305703380186586021930) (lf 22541666164741)) (node (lf 88859811120685952352403462) (lf 7527046286976412385308) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979623499) (lf 8043699252721969889338) (lf 58829979623499) (lf 58829979623499)) (node (lf 974931) (lf 127552475922440) (lf 974931) (lf 974931))) (node (node (lf 3288604689) (lf 100064618610742) (lf 3288604689) (lf 3288604689)) (node (lf 12819226795) (lf 1053928082228723740) (lf 12819226795) (lf 12819226795)) (node (lf 941365585509941392) (lf 8634103157169387765832) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3260681) (lf 891789696731217932) (lf 3260681) (lf 3260681))) (node (node (lf 7895918115861830975622) (lf 117656804851798) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 34638710399019) (lf 125352379449384) (lf 34638710399019) (lf 34638710399019)) (node (lf 52232909905995) (lf 119854821277786) (lf 52232909905995) (lf 52232909905995)) (node (lf 3440955) (lf 828750302432985110) (lf 3440955) (lf 3440955))) (node (node (lf 4228112411) (lf 7379517368183718068248) (lf 4228112411) (lf 4228112411)) (node (lf 55530505150469) (lf 7527109351664846848054) (lf 55530505150469) (lf 55530505150469)) (node (lf 56631493189671) (lf 936845487368699952) (lf 56631493189671) (lf 56631493189671)) (node (lf 3457383) (lf 7453277327278972731424) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 548875) (lf 3506547) (lf 101166210138148) (lf 548875)) (node (lf 53328528777241) (lf 8412616101106624823320) (lf 53328528777241) (lf 53328528777241)) (node (lf 8412670172896167502018) (lf 8633995060882726027318) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 128108541542600) (lf 1044912088490803208) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1269899) (lf 85770967580700) (lf 1044949474571059248) (lf 1269899)) (node (lf 102816082665643) (lf 7527109337371195686940) (lf 102816082665643) (lf 102816082665643)) (node (lf 1495239061920104516) (lf 981886979791339578) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 8121147447) (lf 8781442887394336833544) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403094675) (lf 102262098051079) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 100063074762792) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 1053954470105055308) (lf 14430134419) (lf 14430134419)) (node (lf 3227927) (lf 8781587004781436207116) (lf 3227927) (lf 3227927))) (node (node (lf 1269787) (lf 8053850123) (lf 1269787) (lf 1269787)) (node (lf 4228341807) (lf 8412553061706957799468) (lf 4228341807) (lf 4228341807)) (node (lf 105784551419033653416149022) (lf 1035953266137808996) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260743) (lf 936849887629803542) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597603) (lf 3473789) (lf 909835981346619428) (lf 1597603)) (node (lf 2886000675) (lf 8412697165899917639704) (lf 2886000675) (lf 2886000675)) (node (lf 127007083520195) (lf 8634058111277509328950) (lf 127007083520195) (lf 127007083520195)) (node (lf 130857656139946) (lf 6124994647185017716744) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 6346382602072256233604) (lf 9060679720) (lf 7674737355146901635140) (lf 6346382602072256233604)) (node (lf 26941055131661) (lf 8633977032190565351452) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214727) (lf 1053944574903140410) (lf 5302214727) (lf 5302214727)) (node (lf 1007675) (lf 7453376393276635529224) (lf 1007675) (lf 1007675))) (node (node (lf 10268876947) (lf 1035937874518523976) (lf 10268876947) (lf 10268876947)) (node (lf 1458324) (lf 1026930672914726952) (lf 1458324) (lf 1458324)) (node (lf 52232641470487) (lf 981901275053113428) (lf 52232641470487) (lf 52232641470487)) (node (lf 3277089) (lf 1044923084412551188) (lf 3277089) (lf 3277089))) (node (node (lf 6862900449933387776138) (lf 9060679792) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1441185969645944864) (lf 918828890037256236) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 6913040483) (lf 891787501265010696) (lf 6913040483) (lf 6913040483)) (node (lf 3391829) (lf 7674566195271317061658) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221601413) (lf 702645113813434392) (lf 127555698212902) (lf 13221601413)) (node (lf 10773348921001831055364) (lf 774704900767809564) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13490512069) (lf 100063612108854) (lf 13490512069) (lf 13490512069)) (node (lf 16040911055) (lf 6493974564656153624584) (lf 16040911055) (lf 16040911055))) (node (node (lf 1433735) (lf 94567060602924) (lf 1433735) (lf 1433735)) (node (lf 4228259887) (lf 981870488727535644) (lf 4228259887) (lf 4228259887)) (node (lf 62127843418185) (lf 954873080219074632) (lf 62127843418185) (lf 62127843418185)) (node (lf 3260675) (lf 5903633720499123699724) (lf 3260675) (lf 3260675))) (node (node (lf 30238650343447) (lf 1035944471588290644) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107859607) (lf 119853210615848) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976631495) (lf 981902374564741206) (lf 122609976631495) (lf 122609976631495)) (node (lf 3309867) (lf 7453376399873705295892) (lf 3309867) (lf 3309867))) (node (node (lf 88521223397517) (lf 1053925882802274328) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161633475) (lf 981879284820557868) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 936836691678330912) (lf 1876069) (lf 1876069)) (node (lf 3408225) (lf 127554086535200) (lf 3408225) (lf 3408225)))) (node (node (node (lf 79790579942186610048679940) (lf 83571944325144) (lf 7453376411968333201450) (lf 79790579942186610048679940)) (node (lf 1035923583015338118) (lf 8412490002516081475612) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129206509478091) (lf 8633995063081749282874) (lf 129206509478091) (lf 129206509478091)) (node (lf 1007667) (lf 7010510420318724866056) (lf 1007667) (lf 1007667))) (node (node (lf 10805715085) (lf 1053942375476805643) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 837764092583575592) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 1053952271484534856) (lf 1728595) (lf 1728595)) (node (lf 3195149) (lf 7305658327697637818380) (lf 3195149) (lf 3195149))) (node (node (lf 13745439023113) (lf 1035947767908483083) (lf 13745439023113) (lf 13745439023113)) (node (lf 94905178124558541550665754) (lf 8053981224) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12765696388194831515674) (lf 1026940569861783642) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3244351) (lf 8191075027137100775446) (lf 3244351) (lf 3244351))) (node (node (lf 6375858207) (lf 8412535036313332006936) (lf 6375858207) (lf 6375858207)) (node (lf 97926681115941660810297348) (lf 837769592691966006) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13208400242012121219110) (lf 107764488560708) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3441003) (lf 8781442900588476366880) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408249) (lf 127554757672996) (lf 77978150488493595035746308)) (node (lf 6509830169) (lf 918817893310365720) (lf 6509830169) (lf 6509830169)) (node (lf 8412670172895966150788) (lf 954863183003811894) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925227) (lf 6493920521460625080328) (lf 1925227) (lf 1925227))) (node (node (lf 42334217805837) (lf 94567060045864) (lf 891820490707484740) (lf 42334217805837)) (node (lf 129205167038635) (lf 837755299040804892) (lf 129205167038635) (lf 129205167038635)) (node (lf 112713566560397) (lf 981886980865081402) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023655) (lf 909828288926007304) (lf 2023655) (lf 2023655))) (node (node (lf 14161207443) (lf 918844284206678088) (lf 14161207443) (lf 14161207443)) (node (lf 1499315) (lf 954865381221548072) (lf 1499315) (lf 1499315)) (node (lf 1744981) (lf 8634112166567665778764) (lf 1744981) (lf 1744981)) (node (lf 3490073) (lf 7305586274501646270484) (lf 3490073) (lf 3490073))) (node (node (lf 50031738740763) (lf 125353654616164) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576148527) (lf 837764096744439852) (lf 34638576148527) (lf 34638576148527)) (node (lf 14967070935) (lf 125352379547748) (lf 14967070935) (lf 14967070935)) (node (lf 3490121) (lf 7305793441184017317910) (lf 3490121) (lf 3490121)))) (node (node (node (lf 2483101701) (lf 83571943604235) (lf 7453250308979743342630) (lf 2483101701)) (node (lf 12013854883) (lf 1035911484024815640) (lf 12013854883) (lf 12013854883)) (node (lf 127008023044291) (lf 1053942375477149750) (lf 127008023044291) (lf 127008023044291)) (node (lf 1957999) (lf 7305586267904576503816) (lf 1957999) (lf 1957999))) (node (node (lf 385055) (lf 837764092583575559) (lf 1044949476047454278) (lf 385055)) (node (lf 26941055082509) (lf 7896125283639350624284) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448523) (lf 8043699260418551283784) (lf 14027448523) (lf 14027448523)) (node (lf 2023615) (lf 8781541966586139164680) (lf 2023615) (lf 2023615))) (node (node (lf 10537345173) (lf 109960223457352) (lf 10537345173) (lf 10537345173)) (node (lf 30239992635415) (lf 112156629106728) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426780905495) (lf 116555749523540) (lf 65426780905495) (lf 65426780905495)) (node (lf 3260709) (lf 7305658332095684329492) (lf 3260709) (lf 3260709))) (node (node (lf 1286173) (lf 6715317487938654404632) (lf 1286173) (lf 1286173)) (node (lf 5570601027) (lf 8412670155297269645356) (lf 5570601027) (lf 5570601027)) (node (lf 6913024035) (lf 891789700288266252) (lf 6913024035) (lf 6913024035)) (node (lf 3359063) (lf 7305703371390492999706) (lf 3359063) (lf 3359063)))) (node (node (node (lf 73735) (lf 837753102634795032) (lf 7674728331454972461094) (lf 73735)) (node (lf 56628003282983) (lf 85768349745180) (lf 56628003282983) (lf 56628003282983)) (node (lf 15638012101) (lf 900822186498523194) (lf 15638012101) (lf 15638012101)) (node (lf 202317723713616) (lf 7305631303900850290696) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1695919) (lf 94567329103916) (lf 1695919) (lf 1695919)) (node (lf 4228243495) (lf 85769423945756) (lf 4228243495) (lf 4228243495)) (node (lf 53331750363153) (lf 8412697192288196706376) (lf 53331750363153) (lf 53331750363153)) (node (lf 3449251) (lf 6125012663782550487052) (lf 3449251) (lf 3449251))) (node (node (lf 84022336846697872777953286) (lf 116556286296071) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7010591510958326464662) (lf 119854821228584) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14430052505) (lf 1026938370838528086) (lf 14430052505) (lf 14430052505)) (node (lf 3244337) (lf 8781541973183208931348) (lf 3244337) (lf 3244337))) (node (node (lf 87971467575436) (lf 7822194189957278826520) (lf 87971467575436) (lf 87971467575436)) (node (lf 46734412128323) (lf 8634103141776224976940) (lf 46734412128323) (lf 46734412128323)) (node (lf 1603345245796859940) (lf 792724802137096230) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3391845) (lf 7305658338692754096160) (lf 3391845) (lf 3391845)))) (node (node (node (lf 110511187370117) (lf 774704907143184412) (lf 936849889374634032) (lf 110511187370117)) (node (lf 22542605918217) (lf 774704905868115996) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410416439491) (lf 8043735281518988918842) (lf 120410416439491) (lf 120410416439491)) (node (lf 2023651) (lf 7674593206973476683784) (lf 2023651) (lf 2023651))) (node (node (lf 14026940553) (lf 100064618807350) (lf 14026940553) (lf 14026940553)) (node (lf 3288703017) (lf 981879282806915112) (lf 3288703017) (lf 3288703017)) (node (lf 5704933395) (lf 8412670172889455689804) (lf 5704933395) (lf 5704933395)) (node (lf 3211535) (lf 7453250294686092181516) (lf 3211535) (lf 3211535))) (node (node (lf 1261025489527685128) (lf 125351037239303) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 105015911211163) (lf 819749696624312364) (lf 105015911211163) (lf 105015911211163)) (node (lf 120410684874907) (lf 1053962167626055770) (lf 120410684874907) (lf 120410684874907)) (node (lf 3408193) (lf 6494001593950499291158) (lf 3408193) (lf 3408193))) (node (node (lf 10671579287) (lf 819738703118647320) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289283) (lf 837769593765707830) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805726957799) (lf 936859781019861066) (lf 135805726957799) (lf 135805726957799)) (node (lf 3285391) (lf 936849888300892192) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597573) (lf 3506553) (lf 936845484885409828) (lf 1597573)) (node (lf 88521223381137) (lf 8043735262827291246616) (lf 88521223381137) (lf 88521223381137)) (node (lf 47834058006599) (lf 954863184077553718) (lf 47834058006599) (lf 47834058006599)) (node (lf 13355992209000575549482) (lf 7305577260705321746440) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 112709673787525) (lf 109960223064104) (lf 909835988728627270) (lf 112709673787525)) (node (lf 6862972516324592599178) (lf 837755300114546716) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 936861435992506508) (lf 1053944574500405306) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16577781943) (lf 1071957875511640072) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220629) (lf 954873077803057163) (lf 1220629) (lf 1220629)) (node (lf 12550856883) (lf 1026922976333217832) (lf 12550856883) (lf 12550856883)) (node (lf 12544308434414017740820) (lf 112158240014412) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3375389) (lf 7010456383720266088468) (lf 3375389) (lf 3375389))) (node (node (lf 85232590957989897410068490) (lf 125353654681700) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819292335) (lf 8412616112101741101100) (lf 12819292335) (lf 12819292335)) (node (lf 14967038159) (lf 666607519493423112) (lf 14967038159) (lf 14967038159)) (node (lf 3391821) (lf 8191246163922941165590) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4630618117) (lf 109960223064075) (lf 7674638259462424887334) (lf 4630618117)) (node (lf 1017911383730471075) (lf 8486529178191163850776) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 8486466157489704943750) (lf 8634103147273783115830) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129856897103) (lf 5903651732698609958920) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1187975) (lf 954857684640038919) (lf 1187975) (lf 1187975)) (node (lf 97318390292621) (lf 918820093944234012) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 918844282663174216) (lf 16040714443) (lf 16040714443)) (node (lf 16577847487) (lf 1044949471886704648) (lf 16577847487) (lf 16577847487))) (node (node (lf 14295441557) (lf 1035940071326973963) (lf 14295441557) (lf 14295441557)) (node (lf 11437512784544503578662) (lf 981901273039798312) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14430134471) (lf 1026937271326900308) (lf 14430134471) (lf 14430134471)) (node (lf 3227943) (lf 7305703368091958116372) (lf 3227943) (lf 3227943))) (node (node (lf 15944730714125) (lf 8412417942723020161048) (lf 15944730714125) (lf 15944730714125)) (node (lf 97322144410151951708749891) (lf 8043744281021662281772) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15369789635) (lf 720658412006014998) (lf 15369789635) (lf 15369789635)) (node (lf 3391835) (lf 7453376403172240179226) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1122439) (lf 963853892201398296) (lf 1044943976341749798) (lf 1122439)) (node (lf 56628540203047) (lf 85769960357916) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638012041) (lf 900822187572265018) (lf 15638012041) (lf 15638012041)) (node (lf 958563) (lf 1044923083607244808) (lf 958563) (lf 958563))) (node (node (lf 5435957261) (lf 954863185621057590) (lf 5435957261) (lf 5435957261)) (node (lf 11879702695) (lf 1026906484464451612) (lf 11879702695) (lf 11879702695)) (node (lf 101553901283135817486237712) (lf 981894677983346760) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3383707) (lf 6125039685380314759180) (lf 3383707) (lf 3383707))) (node (node (lf 118209782161559) (lf 1026938371845161046) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653868811560468630) (lf 7516979240) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 117661972889752) (lf 1026940568519573594) (lf 117661972889752) (lf 117661972889752)) (node (lf 3424567) (lf 7305604289999667413014) (lf 3424567) (lf 3424567))) (node (node (lf 2214846487) (lf 8412490000317058220056) (lf 2214846487) (lf 2214846487)) (node (lf 55530505183301) (lf 1053936878321745964) (lf 55530505183301) (lf 55530505183301)) (node (lf 127558718603460) (lf 101166881923120) (lf 127558718603460) (lf 127558718603460)) (node (lf 3539301) (lf 7305676353091263610912) (lf 3539301) (lf 3539301)))) (node (node (node (lf 900803497552822404) (lf 918820094950866972) (lf 7674728336952530599984) (lf 900803497552822404)) (node (lf 1333091880732491784) (lf 7822239228152575868956) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 8634004080183119200394) (lf 8634031091878768312378) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1859763) (lf 7305676339897124077576) (lf 1859763) (lf 1859763))) (node (node (lf 1543675923) (lf 918836583665713163) (lf 1543675923) (lf 1543675923)) (node (lf 7583703081) (lf 94566053412904) (lf 7583703081) (lf 7583703081)) (node (lf 6107586627) (lf 8634040108973627719756) (lf 6107586627) (lf 6107586627)) (node (lf 3326223) (lf 1044931879968833548) (lf 3326223) (lf 3326223))) (node (node (lf 10805780629) (lf 126450683084811) (lf 10805780629) (lf 10805780629)) (node (lf 499771) (lf 819749697698054188) (lf 499771) (lf 499771)) (node (lf 120410617757850) (lf 125351842578528) (lf 120410617757850) (lf 120410617757850)) (node (lf 3522881) (lf 1044926383081701398) (lf 3522881) (lf 3522881))) (node (node (lf 14966579351) (lf 837753100017549336) (lf 14966579351) (lf 14966579351)) (node (lf 112713432342661) (lf 8486403093894271664182) (lf 112713432342661) (lf 112713432342661)) (node (lf 127008828350631) (lf 5903588682303826657288) (lf 127008828350631) (lf 127008828350631)) (node (lf 3457393) (lf 7305793446681575456800) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 548869) (lf 3391859) (lf 7674755349754201849888) (lf 548869)) (node (lf 2214846489) (lf 7527172385566955733016) (lf 2214846489) (lf 2214846489)) (node (lf 117111747289221) (lf 8043699250522946633782) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076870068535266164902) (lf 7305541231908302716936) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 352267) (lf 1026906486007955484) (lf 8781541988576371720240) (lf 352267)) (node (lf 90067113590792198824411146) (lf 819740901605031964) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921925) (lf 8412679170193105797178) (lf 44535388921925) (lf 44535388921925)) (node (lf 958549) (lf 7674638242969750470664) (lf 958549) (lf 958549))) (node (node (lf 5570224147) (lf 1035930175722176523) (lf 5570224147) (lf 5570224147)) (node (lf 97318457409680) (lf 100062001020968) (lf 97318457409680) (lf 97318457409680)) (node (lf 14295916691) (lf 981896876469731404) (lf 14295916691) (lf 14295916691)) (node (lf 3293461) (lf 7674737324360576057356) (lf 3293461) (lf 3293461))) (node (node (lf 12416458905) (lf 7516979211) (lf 12416458905) (lf 12416458905)) (node (lf 4094009373) (lf 7896044227642150830124) (lf 4094009373) (lf 4094009373)) (node (lf 53332690034719) (lf 128650377511008) (lf 53332690034719) (lf 53332690034719)) (node (lf 3162439) (lf 855785094336987158) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597579) (lf 3391869) (lf 891817184522125348) (lf 1597579)) (node (lf 88521156264080) (lf 963853889584152600) (lf 88521156264080) (lf 88521156264080)) (node (lf 98531217821735768226848774) (lf 963870383332311094) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407411765419) (lf 8781316786604770230280) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 112710479093893) (lf 126452897726504) (lf 7674737351848366751806) (lf 112710479093893)) (node (lf 1417261) (lf 900805693824106524) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 1026922977675739194) (lf 5436465223) (lf 5436465223)) (node (lf 25233924212) (lf 7674728314962298044424) (lf 25233924212) (lf 25233924212))) (node (node (lf 83418980732527781374738436) (lf 981894679258415176) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12416606357) (lf 963880277192015912) (lf 12416606357) (lf 12416606357)) (node (lf 14295802005) (lf 8412697198885266473044) (lf 14295802005) (lf 14295802005)) (node (lf 3178785) (lf 7305631310497920057364) (lf 3178785) (lf 3178785))) (node (node (lf 120409073885339) (lf 126451891093515) (lf 120409073885339) (lf 120409073885339)) (node (lf 1441185969645944864) (lf 8486421102795223040044) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 193520556818464) (lf 101164197519368) (lf 193520556818464) (lf 193520556818464)) (node (lf 3178833) (lf 6125039693076896153626) (lf 3178833) (lf 3178833)))) (node (node (node (lf 10000343173) (lf 126452897726475) (lf 891813892429758502) (lf 10000343173)) (node (lf 55528357404677) (lf 1053925883205468184) (lf 55528357404677) (lf 55528357404677)) (node (lf 44535120437257) (lf 1035927977907241014) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943847) (lf 1044919785072312328) (lf 16040943847) (lf 16040943847))) (node (node (lf 1433739) (lf 1035922481355735084) (lf 1433739) (lf 1433739)) (node (lf 11812577420) (lf 954848890426392604) (lf 11812577420) (lf 11812577420)) (node (lf 62127843434569) (lf 8486457146985404858440) (lf 62127843434569) (lf 62127843434569)) (node (lf 3187075) (lf 7010429357724455305228) (lf 3187075) (lf 3187075))) (node (node (lf 7822122132367603810436) (lf 116554675683335) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101717107957911) (lf 117654187327528) (lf 101717107957911) (lf 101717107957911)) (node (lf 16577650887) (lf 981902372954128470) (lf 16577650887) (lf 16577650887)) (node (lf 3195179) (lf 7305766418486741418004) (lf 3195179) (lf 3195179))) (node (node (lf 10478020867438799962124) (lf 900803493189976088) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 13624729795) (lf 8412697176895033917484) (lf 13624729795) (lf 13624729795)) (node (lf 15772442819) (lf 792721503602212896) (lf 15772442819) (lf 15772442819)) (node (lf 3318163) (lf 882793492458536992) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40133852209157) (lf 1035911486239457304) (lf 1044931881982099498) (lf 40133852209157)) (node (lf 127005875298467) (lf 7822194192156302082076) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829174300739) (lf 918836585008037946) (lf 58829174300739) (lf 58829174300739)) (node (lf 974899) (lf 6272640657369000624136) (lf 974899) (lf 974899))) (node (node (lf 5436088337) (lf 1035927976698888203) (lf 5436088337) (lf 5436088337)) (node (lf 16040452267) (lf 1053928082765594652) (lf 16040452267) (lf 16040452267)) (node (lf 114912791199888) (lf 1026930673720262728) (lf 114912791199888) (lf 114912791199888)) (node (lf 3293449) (lf 936825693676011532) (lf 3293449) (lf 3293449))) (node (node (lf 7896026205551422750854) (lf 119853210615815) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638710399003) (lf 126451354222632) (lf 34638710399003) (lf 34638710399003)) (node (lf 12765696389844703002698) (lf 8486529214475047567450) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3473723) (lf 7231844335302459260950) (lf 3473723) (lf 3473723))) (node (node (lf 6375596059) (lf 7527091320773662916632) (lf 6375596059) (lf 6375596059)) (node (lf 55531042021381) (lf 7822257256844736544822) (lf 55531042021381) (lf 55531042021381)) (node (lf 61029808136231) (lf 999895882554654768) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539303) (lf 7674638256163890004000) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 286739) (lf 3539315) (lf 891803990382395428) (lf 286739)) (node (lf 53328528777233) (lf 8486403077401597247512) (lf 53328528777233) (lf 53328528777233)) (node (lf 7822338331541218279556) (lf 918834387058524214) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638249700) (lf 5534689829625983565832) (lf 15638249700) (lf 15638249700))) (node (node (lf 1400971) (lf 85769423388683) (lf 1071984266475061296) (lf 1400971)) (node (lf 129204361732267) (lf 7822257242551085383708) (lf 129204361732267) (lf 129204361732267)) (node (lf 1495239061920104460) (lf 8412697184591615311930) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 7986798679) (lf 855785093397463048) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013707411) (lf 102263641997370) (lf 12013707411) (lf 12013707411)) (node (lf 3959873587) (lf 100063611633704) (lf 3959873587) (lf 3959873587)) (node (lf 14698569923) (lf 112158239883340) (lf 14698569923) (lf 14698569923)) (node (lf 3277079) (lf 5903633724897170210836) (lf 3277079) (lf 3277079))) (node (node (lf 32437673631771) (lf 1035953265466703883) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341791) (lf 8486340038001930223660) (lf 4228341791) (lf 4228341791)) (node (lf 12913153249393488019486) (lf 1035953266674679908) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3293511) (lf 999900282413105174) (lf 3293511) (lf 3293511)))) (node (node (node (lf 7158066364012550996100) (lf 3506557) (lf 936857579513495588) (lf 7158066364012550996100)) (node (lf 3422871587) (lf 981868289167409176) (lf 3422871587) (lf 3422871587)) (node (lf 118211393167559) (lf 981884781841825846) (lf 118211393167559) (lf 118211393167559)) (node (lf 130857655943338) (lf 6493929528659879837704) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 7526974222789667537028) (lf 9329115176) (lf 8191246189211708604484) (lf 7526974222789667537028)) (node (lf 33538124898341) (lf 900805694897848348) (lf 33538124898341) (lf 33538124898341)) (node (lf 7449731147) (lf 1053944575440011322) (lf 7449731147) (lf 7449731147)) (node (lf 1007677) (lf 7674737322161552801800) (lf 1007677) (lf 1007677))) (node (node (lf 117108257235091) (lf 1035937872303685643) (lf 117108257235091) (lf 117108257235091)) (node (lf 1507476) (lf 1053952271081603112) (lf 1507476) (lf 1507476)) (node (lf 47834326425623) (lf 1026937269984690260) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178789) (lf 891794094777729044) (lf 3178789) (lf 3178789))) (node (node (lf 8043492070650799079562) (lf 9329115248) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 175926021586976) (lf 7896161321232462676012) (lf 175926021586976) (lf 175926021586976)) (node (lf 7181475939) (lf 720652914045222924) (lf 7181475939) (lf 7181475939)) (node (lf 3424597) (lf 1044923084815204378) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221666949) (lf 83571943735320) (lf 7305766428382346068006) (lf 13221666949)) (node (lf 1368103) (lf 837755296490520604) (lf 1368103) (lf 1368103)) (node (lf 128106595147973) (lf 7527172404258653405242) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911023) (lf 828750301493461000) (lf 16040911023) (lf 16040911023))) (node (node (lf 1695879) (lf 94567329038380) (lf 1695879) (lf 1695879)) (node (lf 7449485359) (lf 1026906483659112476) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192781) (lf 963880278936961096) (lf 62128917192781) (lf 62128917192781)) (node (lf 3318163) (lf 828744804203675660) (lf 3318163) (lf 3318163))) (node (node (lf 47832447000599) (lf 1035944469373550603) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802102669479) (lf 1026940568519524392) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798001593970114710) (lf 1053959967663194198) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3391789) (lf 7674737328758622568468) (lf 3391789) (lf 3391789))) (node (node (lf 86322065875085) (lf 83570937102360) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235375299) (lf 1026915279752134700) (lf 15235375299) (lf 15235375299)) (node (lf 1603345245797105732) (lf 127554087247904) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3440993) (lf 6494001599448057430048) (lf 3440993) (lf 3440993)))) (node (node (node (lf 79791760533807327459983364) (lf 83571944390680) (lf 7674737340853250474026) (lf 79791760533807327459983364)) (node (lf 1035927981061849222) (lf 8486276978811053899804) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410282221763) (lf 918836586081779770) (lf 120410282221763) (lf 120410282221763)) (node (lf 811091) (lf 7231871349203642138632) (lf 811091) (lf 811091))) (node (node (lf 11879456909) (lf 100063074762759) (lf 11879456909) (lf 11879456909)) (node (lf 3288719401) (lf 900814488306286632) (lf 3288719401) (lf 3288719401)) (node (lf 5839167571) (lf 1053952272021405768) (lf 5839167571) (lf 5839167571)) (node (lf 3244301) (lf 7674593209172499939340) (lf 3244301) (lf 3244301))) (node (node (lf 18143619768329) (lf 1053962168632688730) (lf 18143619768329) (lf 18143619768329)) (node (lf 94905178124558541550600218) (lf 6863008545114027376684) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122610245066955) (lf 1035947768579670106) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277119) (lf 1044923084546768918) (lf 3277119) (lf 3277119))) (node (node (lf 10805829787) (lf 8486322012608304431128) (lf 10805829787) (lf 10805829787)) (node (lf 112713432342723) (lf 8412553067204515938358) (lf 112713432342723) (lf 112713432342723)) (node (lf 13208400238163494748198) (lf 15570763893) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3457387) (lf 855785095008075808) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 101166881308708) (lf 1106053)) (node (lf 6509830161) (lf 8486421091800106762264) (lf 6509830161) (lf 6509830161)) (node (lf 8412670172896167501956) (lf 8412670160794827784246) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 61030076801099) (lf 828743704423596040) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 80999653353768227677749252) (lf 94567328481320) (lf 936856486981271620) (lf 80999653353768227677749252)) (node (lf 129204361715875) (lf 8412553052910864777244) (lf 129204361715875) (lf 129204361715875)) (node (lf 114912724033677) (lf 981886981401952314) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023639) (lf 936849886690279432) (lf 2023639) (lf 2023639))) (node (node (lf 12013756563) (lf 918844284475113544) (lf 12013756563) (lf 12013756563)) (node (lf 1532083) (lf 963872580610506792) (lf 1532083) (lf 1532083)) (node (lf 46734814781461) (lf 1035940072535146572) (lf 46734814781461) (lf 46734814781461)) (node (lf 3162395) (lf 7674521155976508391444) (lf 3162395) (lf 3162395))) (node (node (lf 50031738707987) (lf 125352379449351) (lf 50031738707987) (lf 50031738707987)) (node (lf 11732412989545260630046) (lf 7822320301741961707564) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122610245099679) (lf 1053968764695822438) (lf 122610245099679) (lf 122610245099679)) (node (lf 3162443) (lf 7674728322658879438870) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630585349) (lf 85770966892555) (lf 1044928583178731558) (lf 4630585349)) (node (lf 15235080355) (lf 1053925882802733080) (lf 15235080355) (lf 15235080355)) (node (lf 127008023109831) (lf 100063075106870) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129856929895) (lf 7674521149379438624776) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 647199) (lf 900814492534374444) (lf 1044957172628963398) (lf 647199)) (node (lf 11068316686594672508964) (lf 8412634117704157593628) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 16040730831) (lf 8412634141893413404744) (lf 16040730831) (lf 16040730831)) (node (lf 1958111) (lf 7674755336560062316552) (lf 1958111) (lf 1958111))) (node (node (lf 117108525703317) (lf 963882479503720524) (lf 117108525703317) (lf 117108525703317)) (node (lf 34638307581975) (lf 1053954470104891432) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104422856248672326) (lf 116556286394452) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3309861) (lf 7674593213570546450452) (lf 3309861) (lf 3309861))) (node (node (lf 18143888236565) (lf 6862891440528599253016) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033746499) (lf 8634031084182186917932) (lf 5033746499) (lf 5033746499)) (node (lf 7181459523) (lf 127552745070604) (lf 7181459523) (lf 7181459523)) (node (lf 3424599) (lf 1044931880908357658) (lf 3424599) (lf 3424599)))) (node (node (node (lf 188423) (lf 900803497418096664) (lf 7453376409769309945894) (lf 188423)) (node (lf 56628540153895) (lf 1026906483658653724) (lf 56628540153895) (lf 56628540153895)) (node (lf 13490495625) (lf 8412616119798322495546) (lf 13490495625) (lf 13490495625)) (node (lf 202317723713584) (lf 7453205256490795139080) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 7600842271574581133446) (lf 837769595309211702) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449468967) (lf 85769960816668) (lf 7449468967) (lf 7449468967)) (node (lf 62127843385361) (lf 8486484168583169130568) (lf 62127843385361) (lf 62127843385361)) (node (lf 3482023) (lf 6272586616372495335436) (lf 3482023) (lf 3482023))) (node (node (lf 84023517438318590189256710) (lf 116557293224020) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653869361651925142) (lf 125351037239336) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14295834777) (lf 1035945570093285462) (lf 14295834777) (lf 14295834777)) (node (lf 3309873) (lf 7674755343157132083220) (lf 3309873) (lf 3309873))) (node (node (lf 86321998758028) (lf 7895981166252251250712) (lf 86321998758028) (lf 86321998758028)) (node (lf 55530505150531) (lf 1026915281094344748) (lf 55530505150531) (lf 55530505150531)) (node (lf 128108474425541) (lf 127554489851942) (lf 128108474425541) (lf 128108474425541)) (node (lf 3424613) (lf 7674593220167616217120) (lf 3424613) (lf 3424613)))) (node (node (node (lf 684626317392527492) (lf 819740903148535836) (lf 127555698294832) (lf 684626317392527492)) (node (lf 26940786663433) (lf 6863008536317934354460) (lf 26940786663433) (lf 26940786663433)) (node (lf 129207314800843) (lf 954865382027067450) (lf 129207314800843) (lf 129207314800843)) (node (lf 2023635) (lf 8191102041038283653128) (lf 2023635) (lf 2023635))) (node (node (lf 11879587985) (lf 900822189115768890) (lf 11879587985) (lf 11879587985)) (node (lf 62125695672361) (lf 94564442800168) (lf 62125695672361) (lf 62125695672361)) (node (lf 6107619411) (lf 8634031101774372962380) (lf 6107619411) (lf 6107619411)) (node (lf 3244303) (lf 1044928581433901068) (lf 3244303) (lf 3244303))) (node (node (lf 1261025489527668744) (lf 125353386082400) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 104466155454634) (lf 8412535047308448284716) (lf 104466155454634) (lf 104466155454634)) (node (lf 122060489244874) (lf 119854821408858) (lf 122060489244874) (lf 122060489244874)) (node (lf 3440961) (lf 828753600967917590) (lf 3440961) (lf 3440961))) (node (node (lf 12819095707) (lf 7379535382582227583000) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311491) (lf 837769594302578742) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407277777095) (lf 127557308473424) (lf 131407277777095) (lf 131407277777095)) (node (lf 3342703) (lf 999900283084193824) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1204359) (lf 3539321) (lf 127555160375332) (lf 1204359)) (node (lf 725166411895472272) (lf 954846690329395224) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 56630151028807) (lf 954863184614424630) (lf 56630151028807) (lf 56630151028807)) (node (lf 13355992209000575352874) (lf 7453151213295266594824) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 95118293082253) (lf 112159246352424) (lf 936857586492899398) (lf 95118293082253)) (node (lf 8633859947400709554314) (lf 837755300651417628) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114362968260748) (lf 102262098362426) (lf 114362968260748) (lf 114362968260748)) (node (lf 16577650871) (lf 7231979435594699227144) (lf 16577650871) (lf 16577650871))) (node (node (lf 46731190509587) (lf 963880280480464968) (lf 46731190509587) (lf 46731190509587)) (node (lf 12282388643) (lf 1035930175722176552) (lf 12282388643) (lf 12282388643)) (node (lf 1531287650685190164) (lf 8412679184486756958292) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3391773) (lf 7305604288900155785236) (lf 3391773) (lf 3391773))) (node (node (lf 102815008792731) (lf 1053968763756265483) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819292319) (lf 900814491527741484) (lf 12819292319) (lf 12819292319)) (node (lf 14967038111) (lf 666607519896076296) (lf 14967038111) (lf 14967038111)) (node (lf 3440973) (lf 1044943975268007958) (lf 3440973) (lf 3440973)))) (node (node (node (lf 2483200005) (lf 112159246352395) (lf 8191147093527231856678) (lf 2483200005)) (node (lf 55528088969251) (lf 8634103130781108699160) (lf 55528088969251) (lf 55528088969251)) (node (lf 1646665) (lf 1026920778115612726) (lf 1646665) (lf 1646665)) (node (lf 62129856897071) (lf 6125012661583527231496) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1302673) (lf 954857688062918700) (lf 1302673) (lf 1302673)) (node (lf 96768634470540) (lf 954848889352650780) (lf 96768634470540) (lf 96768634470540)) (node (lf 14966972615) (lf 918844283200045128) (lf 14966972615) (lf 14966972615)) (node (lf 16577716415) (lf 8781587002582412951560) (lf 16577716415) (lf 16577716415))) (node (node (lf 10537312389) (lf 112159246647372) (lf 10537312389) (lf 10537312389)) (node (lf 11437512784544503578646) (lf 116554675683368) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14430134423) (lf 1035944470581657684) (lf 14430134423) (lf 14430134423)) (node (lf 3260711) (lf 7674638249566820237332) (lf 3260711) (lf 3260711))) (node (node (lf 33537051025429) (lf 8633778871607937433624) (lf 33537051025429) (lf 33537051025429)) (node (lf 13356277955) (lf 8412679162496524402732) (lf 13356277955) (lf 13356277955)) (node (lf 15369789603) (lf 792716006044074006) (lf 15369789603) (lf 15369789603)) (node (lf 3440987) (lf 7674737332057157451802) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1237127) (lf 981868290710913048) (lf 7674755353052736733222) (lf 1237127)) (node (lf 88858040197222780681601030) (lf 6715389547731715719196) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8560226109437932765320) (lf 900822188109135930) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 958547) (lf 8781370829800298774536) (lf 958547) (lf 958547))) (node (node (lf 2214731785) (lf 954863182198259723) (lf 2214731785) (lf 2214731785)) (node (lf 12819243183) (lf 1026906485001322524) (lf 12819243183) (lf 12819243183)) (node (lf 101553901350691461298487312) (lf 1026930672914923592) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3178761) (lf 7010483400919983849484) (lf 3178761) (lf 3178761))) (node (node (lf 118209782145171) (lf 1035945571099918422) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416639129) (lf 8053850152) (lf 12416639129) (lf 12416639129)) (node (lf 14362935448) (lf 1035947767908532314) (lf 14362935448) (lf 14362935448)) (node (lf 3522871) (lf 720658406167543830) (lf 3522871) (lf 3522871))) (node (node (lf 4228128799) (lf 8633850929201975492632) (lf 4228128799) (lf 4228128799)) (node (lf 55531042054213) (lf 1053936878858616876) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369781444) (lf 855780694075883568) (lf 15369781444) (lf 15369781444)) (node (lf 3359079) (lf 1044928582776078368) (lf 3359079) (lf 3359079)))) (node (node (node (lf 900803498022609030) (lf 918820090991050763) (lf 1044942877501194288) (lf 900803498022609030)) (node (lf 1400875) (lf 8043600157037493141532) (lf 1400875) (lf 1400875)) (node (lf 8634058124478226456714) (lf 954865383100809274) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1728691) (lf 7674611221371986198536) (lf 1728691) (lf 1728691))) (node (node (lf 1812111379) (lf 954865384644313146) (lf 1812111379) (lf 1812111379)) (node (lf 7583703057) (lf 837769590141796392) (lf 7583703057) (lf 7583703057)) (node (lf 6107586579) (lf 963882478497087564) (lf 6107586579) (lf 6107586579)) (node (lf 3178773) (lf 891813890684928012) (lf 3178773) (lf 3178773))) (node (node (lf 101715094446217) (lf 128649974775815) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094124077) (lf 819749698234925100) (lf 4094124077) (lf 4094124077)) (node (lf 999919527894007962) (lf 125352379449440) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3547567) (lf 7231916392896497319958) (lf 3547567) (lf 3547567))) (node (node (lf 8191210140627843104918) (lf 8412553050711841521688) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377215173) (lf 8633977046484216512566) (lf 125908377215173) (lf 125908377215173)) (node (lf 9076870068535266394310) (lf 6124949611188743929864) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3482023) (lf 7674728328156437577760) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p29040 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c8e3e98722877b1ffc1de47e98ffe1fba3f2c7ff0fc91e863ff87a08f271ffc3c947d98ffe1f62368c8330da11f7e41987e88f9320cc3ef47718ee21fda3e3c7710f911ea63b887a88e6f1f1c39b47c58fea1f12396c7f50e591b2641186c88f0b208c3c2473190461cc2358c8310d61209e41786b0904b209c358480f904a1ac2406c82d0d61202e41586b08ce7203c3394805901a19ca3c0c80b0ce51b464028672877b1e041de40158da20052366c6cd00291b2e36580148d931b2400a46c58d8a00528bec059232545d6075804500ed458e3559174a21f023c8875109811e4422885c08f221511ee048847a8167022c05940b1811602c2135c06104d511f6048847c89030244240426f80c209ba136c06104d909c60308270854b023c152429d811e0a7214fc08f053d436e04790da8547023c151443b80c610ea0b1c05f02c5059e02f816680f3017403c407f80ba01fa057c08b015d02b604580ac82cb017c0b2407b80ba01ea867c08d219d06be04681ae835b02340d641b1811a06c221cc063087144ee0bc917ca1e70f1c879476f8b8e00ba3b6c03301c245ec8b147518ffe1d4239ec0e122c50e5e3b78396887b018c21e436985aa07941b4913b072e1cf4408876c8e8307a43a0471790421c5a89ed13d04c91be607e816b02a90a8604782a081731be405c519989de437239cc73901351c163fa8704a32f1e1c36f519590061dfc3be83b0a3270b4489d51918f121e664118798a31f023c16d80d688ff024423f5155817245540ab44838122120a8c5c1e5010a462a8c6c3370e81462e081833722cd4626018809a8f4f1b8c3a446f78dee02e226ec7a709b91bde37b86e300e11bf637e80b8867301540b7815686670ce419990dca30f0fdc2ef46f38de602e28c2d13d04c11dbe3b780b8a307050c29448079052201c339515b80aa09d401a806c8eab1b8c3aa514582de037c13b82cb0e8301548ad87c70e82097c00780052289456e02a86e70e22456a3b7c6f90fea1dba8c0c2a7060545fe3868718a28f005405c91470d911d363e3874c83fb017c0fe854502c945f608581fa8f231dc43c847398e7202e237ac6f5017145ee3808124a2f345c41d851778dc61bba8bac4f70b0615a2143c087050d45ce1c182f507611d8e41487628de31ea43b886f0a2e3205c3bb46cf8d9e1ea2351c6a322df1ac440a8829104d1d0e3ff8742a27302e489c806e8d4b1a0c27886a48db31b643d947bd90521ef23b9c70d0e911d863b088330ee5205e40c88168df71bec05c47ad90521eb28b6c135065545ae1d486dd8dba1d82380c70110461b8225bc4b701ad1b4e07586d283f7017c0fd834b02c51d1e14480b9228e1d1a3a2c8210e8945a6408873c8dc72044371516380b209dc8b1516780ae02e48aa815aa2cb20cc3b05163806601b2376c8230dd9437633986b121ba20128aec8230e8d454602c915c8e731bcc41086ea8da7022c02280ac8d9f02e436986fc8d8f1ce43a086c70d9e1b7c3c79150a2c31bdc05c5151a2a201c28afc0b9084a1bdc3c5c8110f1545761168260a2b701b40018154a2b312d406b5157a2aa02e28a9d15301711c36408870ca2ab1c3440886f6a2a71be487d81548eaf1b3c3ab5151800e1092384c8210e11453e02b803501be05bc8a6c06d229702e489cd1390dbd1c6e3fa871aa287450c39c514990421ce203bc05d00ed1e1e4108786a28f208c37a473f8e4e0862387c70f0fea1cfa8a2c15500da1c248a1c8210dbd45064118700a27f1b3c3a047eb90521faa89ec74101721b3c37d513b845a097a89cc8210de501f602e807c8ffb195c36bc6d70ff906ce04681b28ebf134c88246db8db61d7a89bc235046e1a02352c51b0f661a9436cc6d9103944d610685a68ee71dcc1d551338142128a898c6890d4144be0c981c4a22f445c3b046d5902e1b543bb83a8a25b1a3c2108536a2570c5419551298fa21b643bd83aa8dbb1b743b951278b4e1a1c27787cf0f5e146a892c3ab067e448e3b9875990661d62890c21d026e074a88fc14f067d20264048672a23b1c843d7c8190f5d1c5636c8714a2371f0c3e98768a2331eac3ddc8330f75445e4198812a22b15a4889c6730f7e206440447b590661ed2888c0290056172a887c23b05ce0a7a886c693029e14e2885c2e50539084e17f821307614426171829e8f07101424c43e989e213fc1f480150f062084362510788e61262882c6a122071694275c81710321f3a271c4e3018613aa880c68709de146287fc0190056103a874c3c721d143f604884b9078e120a87dc7f50e1d43e618b8328a1ef0324067802ea1eb1ac43eb8819105543ce03184b9087143c60c38560a1df044428950ed82fa1582113c0bd0196088a110c227017e0882875c30901a2088a874c091097211ea873c67f0651439635883a9104e20a43ba50e38d561194870c56721bf1ac43dd90dd90662092150c2e70541436e119829ca1b31a0c35185d121af20543eac8290fa9435635887510ffe20b2869c6ab08ca15b2868c6830d161a92867c119035d433633d86770c0a17fc175826a8d4f1a0c35350cb8d061a3435250c986fa0e1454e50c787062ee2862c38314e5430e2828507005d430617c865aa17f1ab4187838b06fa0daa85ec6ab0b0613dc2b350bb85f20ada350c6830d4142e626684d31a1d) (q (ReplayFast.packedGroup 6 0x47a6277851aa3cb14242bc51e1821a06b28eec3c70875105e3eb87ec881b103400e8416a3ab203436b865aa397013424a83c1081d370633e85de934f1ecc41349a38f5a1f542e7866f0a31267e2818528931f0c5c196497d815625b60d381d692c31014294494f8d3e153a49ec80d0fd21882497c4050bbd0d5e34f815d06ad241e18b88e7852a0dea464c5bb0c5522a6239857691131c8c4134869834e15e2423c4eb0d411e962df802e8f471ecc40e86a08c3f1ebc28d40a1902a1a82040c847010225f44d389a301420e141be83831112241c46483170c3e24f4055832d058a04740a18131026a04fc148894f005e21a410a87690b52130c26984a307de24ba3b4c7cd0f9e1eb43afc8170a361c8633286a08c3f268c4be84cf23961e8c40088a905fa196a050c9a312fa022404180a10ece1e8430f91c51279187e4be80a10ed21c8c8e1888922ca269c341880f010a022435586ad0d5225b4483899f08e6069c6e040a181421d7c4c740a192fa1c8440a881d0fa21fac3ce87d5102e269c050861f12da160434189a32392267c2d2880b2396130c334893d220e0f4c2e74141828214a23cfc5bf0b7a00ba3afc97d0e42205438f91c3111220743e8874f134e028430f896d0b2a258434585811346020c043875f0b4a24bc26184cf127a0fec25180ab23b22322390c9a70142187c4b6859521a2258230fc0a10b02269c341808501121aac86f856a814302844b68721102a187a390c6ab134e1a0c3e9461f814225b439086ab134e1a0c86588e70d321e7c34087a5120e0e6436183770c6a18944cf861f0fbe203a3d2c085010e0dc433386a08f3f0214043830d063a4752390c6ab134e1a0c042808909da437c2b6448f8a36146408e83d303b2128c10084c30b5102864d3897d108e02048f2899f0f4a19ec284850312c21a2c247893d08e615ec318862b05ce19248f08721238622240d080d70142127c2708558891f268c4d3897d0112020c26791bb0f3e123a3d2c9a70d06268c4be8089010615dc2bc8473127a133c24787a50f421c9440691c30d5a47728f3c5030aed479635489a70d060224043880f0fa61f7c40a862123c7198c350461f8112021c30f51e1a376269a8efd1710755477648381a71111476e0a1832ca3b30be415c51d7852a18b28eac371120d474e0c181d2a3a31ac433086a0a39f1e843e051cd862e0dda8e5c089010647128e4c089010e46e28e3c6a1102e1fb28e2c4cf091d470e042808323830e148dfc211038d46f68b187bf2377205c35051b98b5e18828dbc4f10ad946d634b86c2801745840058260a367022425786f2889b0efc2268438884b10948d8d19700e146be01c805701b646bc37c87090dd546be0e08096a35b170431551ab806e110c212919700dd46a602280ae8b27164c8d3c5090aed45f60fa81130359433e2b890cea2a3045c18b81ac82f307d40bc81628b6707a419b8154851709dc168822d00aa021c019873d01fa1b7c37086c522921d148a0917d22a20a241458691066a0cdc2d982ab06da04a43b284f30fdd469608681ef039606b2245c0dd007a122c04d476f8b921dba8d1c08b03ad01fe22d807e87970f2c1e48680a28708a48ad914304bd468618a8328a33f03ec18450eb8062111c245806f22ee026238cc0f30e3120ae2dd85d88e33011c8754199833220ac38c519d828e043c194519b8766108a394c21901321bb43944781878a104a1dec3bd0f01464e2dd86308e071c0c377514582aa4514092518b891602628c4c45700f91f2e3dd87cb0b491b3687d86cca30b03b4274517f805a10428a7c6f30dfa1b7c3c88071000e108a8a2c7090dfd056e298815a8e7f1bcc39f44dd8de61372875c17f00ed43160ab917f033542ee18b837a90670a9c058483187661092085c10b02c520be3be86b08f731ee4402482d8dde20ae3818124892f03c424b80b090531ac43be83aa878b0f141e18680904b209c3e885a486b71e8c413435586aa19e41ad473981061ce2411c05923090fa627e83e88d8f016c363482183ba453a1b4c05906d1206616a918a902303dc87546f983ba1be219cc1dd067120260ee91448fff020c8c4407180aa01c2036c05500d901be02a806e80e70154039461f8d52187a310c6a90c411876354861c8c371aa430d456b8d5615aa2b3c6ab0acd174e34285d2833302140cc425f80b2097a04dc08301350a260438288833702140cd419d810a0672212c05b0849025e04180968847016c211442980b610a2213c05b084d098e02c826284cb0164132426180b209820adc05702b5055e02b815682b3015c0ac415580ae0552235c08908d5026604180988fef133c246451f8d0e147a28ec6870a39146e343851a8517021c145436b8d5a0daa2b6c6ab0ad915a6355856886e31ab41b8436f8d5a0dba1b6c6ad06d9146634385188feb0e1486247f3870642ea2eac6850ba9173e34285ce8ba31a142e847ef903220223f1c8190fc51ede40c87b68ebb20643ae47d790321f5a3e9c82910491e76414879c8e9f20a43a7471f90521c7a365c8110d951cce40887328e07204438146f390421bca362c8210d891e5e41087f28eff20843cb477d8efe1df23b5c77f0ed51d4e3bf87528e4b1dfc39247d18fa61f423e1c7d30f851ee63e987b88f671f4c3d947a38fa61e8a3cac7d30f29) (ReplayFast.packedGroup 6 0x77407e80611ce245544d0c2d705aa3ad43608ea092e3018c279805d019602f44b882251ca925c621f806309e601742b0805f1c6a134c971816b041a38740a1888c8e2702ac25144f3898a134c2228441135a1a9c40a881d0f5a1f444d08e4712a6440428f85190b4e13d427984f112e238e40b5871310d938e64b1805f00ba165471c471382d210fc0ee81570e261e442148ea98bc61842723d2f10996134c49f89a10882111421f8ec30aa6060c72380cf0196017475490c58a52140c2d04ec39342134c265893f087e4b8c2af8501135a1a9c40e87d1226a223472391829d8308a44114e47880a184a4d0c4d3135a1a9c40a87ad0882111426284d5087e032c05e805d1d823a6c9738eab1d72389407e8e4713424b8c0b58225259d268602e8061088a39e4973884900c605a42a9818712c64b3c21081dd13423b0c34a860705aa4312723c441098a132c269843f0ac215644a981690a56146472384f112e143163608ea49c8f111402e843f08823aac75c8e2525ce3b0406580bd1c8e4bd49674eb98306149c2b04e4783ba158c07e90c502ae391c38585730f324bcc75c4ec380ba018473c805322a61bf419b87711d4a190c3608ec2a5eb061c11252f3876e11aa72fc6c11cbd37ee6fd8dfd037a38f26fdc1c1036e37ea978c441088a0174748852700ba017c26992ef135a21b4353818b103a08043e885a6a5df032c05e8169044a3c8a381c0990e06049a41fc05d0106022441f8e03092a3a52976d1551086154c41a52eb80ba3a6a974c05d1c491096009800508494b9e02f805d1c7547b612191ec9c37018c70d8445088e3d2270dc06300ba38742208e1a9e47017c02e8f22829705340a59146a5cb11142239094a16f1b7c3c384229d83018c02e90b7088a3b02971c86125c3134c43652dfa2b61b7c12e86f2a3570ecc8d5503d80c6018402e8e71201e09e481d501180c2017473a901104f240f23aac75506014b76472897b04ae229296dc95f11c2095c4514f239e263c8c70b805f00ba4b660b58e309e47017c789805d1c9d3c4e791816f02e23c4a791cf2302da3d927fbc16f1fed4b5e02f805d1c72396c0b58e22a5ab085445252d384e63a2a968c1a703a54b3e02e8e5ca56b4ad472e52cd80c2017c1cc831d06b94b2e031805f00ba3e2c749816f1fe5405e13b8275202d4b266e08328a58f018402f831506b14b1602f805d1f1a3a5c0b78ff4a58716e430252c180c601747498275204144b6031805d1d2609dc83947b98d1e1ee489652bf819e02f427448238596208a892c6c704c107960f181e522494af689183aaa57719ec33f823ca57308a416b8260a31301248c452b7a1ee10ea319c5c10c654ad67f582771fb14ace24a83c108f54ac607b8222a55f15c40d952ada26e09aa955c50b25530f3c340426585a20992862c1e3020606dc0b590c4a54f0854952d1df0d4d4a8e3d787768c4712f431183cf08f94a8640687e90c351f063f487c0a53f05941ae529d80c209b401280d6a53720543ea85cea22b1aac187819322294a6628092978d3e1a0294ac04700f94a4e1ef92918b5e173a947c35f22554a36284857723ba153a945c3dd0b9d4a261ef89a2a50f11cc25052758b7249d2942c80d0f4212423fbc31b02660cb21adc35b0fed4a0e31b85b10c354a0605582c2a4ff0fcc201802ea4fb0e0c12182f5057549ee02680b2a4f31f5c3fd527784ae413293ac60b0bb149ce34885b121b949c62ed867d065149be12185d4a4db16b434290dca4d70244046857aa4d3133c41252678cfe0caa932d2070b4d201640292638f661462930c7d324bf2054353525d8d1a496e35692528ebf04743af52598116023c1625257811602340a181d6a4ab1a34929c6830d451d7e341882710161ecc3af525188ca159a927c091011a492288fc693223d4936278851aa49716bc14084650c414926281857ca48f17c43405245901a1b5c32a52438fd21d9a3fec7fd10194906406923f8fb2173a91ec7e90c3948ee047808b058602ec184423b8d5a0dfc11d5239901a1b5c32c52378b5e174291ac6ad04753c961d48ed98eee205c3534ec79d8e3b6276fc68d24693b1e7638f25037a3b7a7d4c7630eb53b6676c8fa8a46b0cfc35092338db6207a918c81d219548be274849e8aff0244046857ea45b1b6428d461f8c3e202a915c9a70a3148a634186a1102a3c763ea87d30cd2174276ccf1d03823b62763c1b703723b1a2bfc5090b2a15fa913c2e3046609b2912c04d016108ee140880f22ca0daa11cc23904761a02911d0bd0b061ef43e685a6a443021c16486faa43f0f0c28084150c16103a362c05904521b1290ec4af076e179c214424984ea08a4124521b83ee0dd40d65219805647dc8618146a42f16bc86c52158baa484e86b86a0a4230e0c1d5520f8a1221a22e9c5af0ba54836341916fa1960e0c8b7520b87060be487252098cae46c636b881a8e030494380806e884f129c22291b1084d481e3e88826a40b023c17280d686e7045c1b992038b2a06ca900c117036547fe36486e0a3fb0c5c1d0515580ae45523d3c7a7050d47ee15691f9845a0a1a8fbc5c323eb1a7434051dd897247728f9cf190a823c528abc1dd22ae05628f8c1f706ea0b941d0430b86ea442a182c30b01820c128f7c0ab03b12a3e1c28a8ea3db1f648f5c5ad0ba1))) (q (q (ReplayFast.packedGroup 6 0xcd47a3c6a11e771b444094f0980ba385c78481871c2138663608e189e13017c02e8e0f03ba367c0308e131c4636742f4843f019e032c0318053108a256c2d0898b0ab210842978535083a140c4bd85290d2a4afc71092e901ce1a8440a87d50dce1a04304830d0d82201c70c823105aa0cdc89e46e787a616ac2eb85cf12ed17a621f80cf017a017418586e70bd213a47104eff8f1a1e2c87d91610012055a76dc6a710dd17a6373843f019e02f427485e89d6b16e42ed4ead80c201747358eb91cdd221e9698e7890471a9c22587958f2a207237dc211112117a602e830b1d2e10fc75c8ebd020f184c30885b90bbd041616580530dea1bec41186c9227e17a42f28105020e097c368814b10261a8443746e7861610fc030805f0dce221c75c81831d5a3b6c2218eff257e415475a8f969dff3ae4772c0cf017a13a46d58ffe9db7060c06780bd00c63b6c2748dab20013b6e06780bd00c6018402f84e920b23e6c75ac27502de213a756c43f06163ab422180cf017a018c274902e9d5b221c21f86e71d720c2c06780bd09d240aa6d6c5ad0b9d181e21f8eb88c07181c33a8602910f0c2c21f92bf110d36ae06580bd25e9221e0308f371e6209d444388ac8dcf0c2c21f80cf017a1b9c2748f448dcf0c2c373817d132710fc03185610a4e24fe95f87028dcf10fc02f86e702d24b2c22185610a4e1ffe7c4816f1fe11b9e18587ff0dce21bc443d1030d4d1ffe21f85590a4e033c05e843f00c60c2c3cdc4e90e07427c22190968dcf0c2c21f80610046005c2a98373088613548258ff5212e037c20985cd204600d46d644d5887e4afa1b9c0cf017a018c274909e861710fc031806100ba008c00b84d509e60dcc749904725ca0c2c7a185270ac2104c0b485cd0c834b04810803522b608a46d5430b86e6018c279805d1d264b9402f8f8b00c2411c26284cb09aa134c21f80cb023a05b401980fd0c821b7c37086e70e121bb48a087570b66424c1858eff0e061e6c0c592b1039a06d47dc812703c614540ab852b0ab11e6e279805d00c60dcc749805f1f1605b4970470380be018c7c580fd00ba3a4c019816d023a018482380bd00a6005c839912d05960c0415380b1015a12540da909d024e022428a86f30ac2078c0c581cd1f710c2e02e80631d2600cc065802101321ffc0da81c1037a0a9c7f98fb906164ac483582ad20e5190602e80631d26017c7c5816d00c2411c8ad902086e713cc26284cb09aa033c065806300c2017c32083731d6a3ab40b487031e2a3de47ce85a1110e158c00880ff1eba15cc7cc846b0f361b8c8ad8f708e070dcc26a84cb09e6190475a8ead030e05a426280cf0196018c3818f511e4e16842b18211132600440818f1f0ae63d34235879b0dc624fa4c9c0631e4e24fc2b181dd00c2018c79a80530dbe1c2438b85b303363d1c78f86c10ae63d547a682d7236524fe03080631e6a456c797470386e610fc26a84cb09e6190475685590a2a061c0b48447019602f4031801f002e00cc07e8887200642bc29087031e1224fc0da81b7015e3f0424a8577035d24fe030806320b600cc09387050dca456c818470383821c0a443c64106e610fc26984d5099613cc75a8ead0ab214540c38169088e130c06780cb0b42140c294893f080a264c4438093092a15f44d6888d031a1a9c1c28211102a1c7c0e349938066018c0da81270e0a1b9403691ef0c26264c46682432065221e031849f0ae611cc4438ec39d863eac0de8ee09d8707040db8eda910f2244443888b0d4e16bc94d4eb583063ab61b98e47887e157a1b9c641088e13cc21f806300be0dcc0b48e471d423ae47ca816f1ff93a8606580bd0449391e1b981690c8213cc06580bd00be391c1128e389c8f05c40b791f29c73018c02f8f690f7305b479343738a56190422384f3098a132c26a843f00c6018402f8023002e1ee4970855306e6104c71c437386e614ac223806300c2017c71cce1b1f2a414c0c380fd1ffa0ce487d86e522b640a21b9c52b087e018c030805f06e641747cf8f53030e03f4802833921f61b948ad903286e714ac031806100be175c0c383731ef2416c7ea8f350a8614ec01980fd0d020ce4385914100be018c0308f7901fa032c00f8317024a06d40db81ad1f610dce2eb85cd00c6017c1b991f31ee200cc6d6c22904ea456c6d5c6e10e6209324d0c8390de50dce0c385cd0a56018c029837313420a9c6d5915b20623f2479785430a7603f434083390e161bb43ff8dad1dca409c8e58643011240b26d6c0cd01960d0c8fe4dab80c6014c36f86e10e121cc40ab81590012000c00780fd0de63cbc129824a9343033405e806313421b7c8ad8f2f0e7a0c0c80d49a180c6014c010870902ae056400480fd02060cdc3798f1f1e8e0b441858f3a86e7061c065806303d2078c0ee8ffb1f56400c2a1853b06e61a024b0c50112c125c6239862a8f73134c0c1886c8f33216c0a1884c8c870cdc16a91568c83134c26584f300ba018c75888491b5601847388dad00be38d426284d5087e033c0658053004625c40b48183030e387472a80fd03ba38e429585590b42158c28185291342454c8b086f50dfa0cd419b87990ee23a843608eb50c82190c30a85b104b61ee427c86cb08d600e47568e07092a11f24d0c06100c601744d08e709c730174031805f1c6a) (ReplayFast.packedGroup 6 0x14ac033811d087e033c0658eb1061616842ac898b0a061a2c29483d306e71a843ca844884b714ac72341078a0214a2033c0cf017a10fc274810700ce018c02e825b1d263a442208e9684b7019c083841f06e6160421f806300be060c12d46cf80c601747298e5908823952303c06300ba3acc75584411d79175e2208e748b1b38242208e048abb3a0c2208e8689af017c02e8e33088238da20fc05d1c363882083c4d509ae111c20f8067087e018c08390b484b7158412d855e89af107c033837300c642547a484d500c642b40c1805f1f2a3a841dc85a302de2182225c81b0d4d107e20f84450886019c21f805f08963b940b792bf1f2d112e21f8063127d107e2228067087e033c05e80630f3610fc0338443088a112c0c1841e889710fc0338443088a033c05e84e91e96019c2218445019e02f421f837309ae14c427490b30b0221742eb806300be1a6c2a785230896385443744d7819e02f402f84e91f2d112e0c1855d10b60c9c6d4869b0a3a13b4340441fa57e3d2a12dc5231b4d08c606780bd09c9019e21f8023002e019c20785270b1a112c1b980cf017a017c02e82310aa6061c272825b1c1e38444c98e2084b7018402f84451e2e3cdc79885311c2508c621f855f06e61604031805f087e008c00b8067081e14842a786790a4e0cb2033c43f08963ae4033410580c2017473a80e71c95019e118858d087e0dcc02f80670a624afc78b406784620dcc2c684b1087e018402f84d7257e3c5c79b8dbb1b7207ac20f8ecb092a3d5c1db85431e7e0224165827701c2014c001916102d2019c3c581050852003c12d9166883f10fc95f8485083e150c79f441f81b200c40308f3700a609dc20f8f3089af017495f8e2084630dcc2c684b1089610fc02f805d088a383c2988607080a08c42d186ce8463017439984050462017c70781eb090a10fc02984d70b1e039c367d0f11c21163e36784de89af135c2c74733810602246fc84951c3d163e02e823100be383c0f580530b1e1bf2303c58d088a01746cf8e248b1b112c1b980cb017a018c26a86071e9e16342d192f51e4d1636031805d1c3a3d4c713805f1e2a07ac25480e300c23cd421f80530b1a388c8b087330c261734797803504ea08a4126458d80c6017470e8e270952017c78a80611e6a163479388451e5e09d4410458d8ac6018c02e8e1d1c4e017c78a81eb0952038c21f8053030e399c37e87c70b1a14ac2af4e67817a018c00b8083011202147648f4d1e3e073424a80ae9c4f01840318f350596150c79e4e23819e018c04180891d924acc7a646078c0e112a70cc281217d385636c86a69b53018c02f867b0cea153a6d3c6970a9d112e26a806300ba112c2938e171e8611147a2444b80ba0dcc21f806100be014c22584b11b4e3d1474b8f8d209607ac29890ed20464b147fa803504ea037c03686df0f0e1c240ac83390012004496f84289b4f0dcc225843f00ba111470b90ed1c9e039c2d1805d21da393c02f8e310a6207ac0118017081e121441f84b11b4d163e3e3858e9b4f017402f8e311b52369c0308e6b00a615844c581691ea2190c74e86b91d1d112e21f80631e86427c876805d00c63a4c965844b1fe5384e13a88a2908712c402981eb0a62210c001c0e104ee0b2c37991550dbe000c03649938b4614c44ad479384ea450a381c2f91155190617682772079107e1658229056a1ce404d841f0dde45a413045e980c2017416582c91ccd150e06680bd061114ee34c92cc8897008c00b843f0826173406f806300c21114320904687733ff42228ffe86e70ee42f4898b06e614ec4bd84210d12256c35088150f5a150c22284430896264c2a9851f1291150e1b983b9087e033c05e805d0a8614ec2ebc43f0c2114ee1b985e9108a0ee421f80cf017a018c030805f00ba014c01180170a761c0c3c983d31d72149c7568e991c6215648768561082614ac34d8e4f02d2175c27489850c123a5c26b84a70c861b0474747938bd20ee41b98703087e041a381c53b087e033c05e805d0a87150c755844109d23af22a1c43f00ba3ae474d453b888a10fc06780bd00c214ec75c84e9114a412c13a90228a77111421f80cf017a018c27487030897060c2a143bb87a6018c030881510361f543c986e7089618243408647061a26144c08807099a16bc49d840512ed0dce1dc83bb0a7610fc031805d0ac2060c74992e506e514ee29d83b90bd204f42a1453b877614ea6cfc43f0c2514ee031805d087e041c75943bb8bd20ee421f806300c23ae482392c111490ee62f483b900c6017470e80611e6a0eec79743b9877217a421f92bf0a75367613b88a48a77111429d454390c201ac452453b9e62018479b83bb84ea22921dcc5e900ba388c70a83b9131621140b4852b1b3e0184709805f1c1e367470b843f00a64afc71084a70aa643c470881dd01ce190c7a883ba877314ac29d854300ba10fc4c584d51c424ba42538e271c323aa442283b912f5386606580bd00ba039c70c4e2780be017470780cb017a077470cc2251c210ee602e82311b3e0184709805f1c1e36740298f510772389c18692469c2b10fc784855e846301740308e13019a02f416583091c2908be118822f0da10eee70c8e26877345843c5842900220eec1dc916706763d1a7a8c5e705ae45843c5842900220eec1dc91670676)) (q (ReplayFast.packedGroup 6 0x3a5424a8e0301ba460404d425980ba096c21f806700be38c407e84d51d2e003c2208e9109f21c2c8a082590046005c20785151cc200fc2db400189f21c2c8a0825b00ba003c26a8e9708823a44033805f1c6203f421f8083000220fc7018485094913ce02e805f1c6201847358023002e0b2c074915525da20fc242840e8677096c02e800f09aa3a5c2208e9125d60184735806300be3a64279833b11ca0d5436086bf1d3a0d642f3867d0c1225ea19dc98b00ba3a6402f8e3100c239ac031833706763a3c35088150d821afc3ea8e9d0bce25ec373860889f3096c02e800f09aa3a5c2208e9125d6019c02f8e3101fa018473580630b663a3c2628e9909e6262c36086bf1d3a179c4bd86090cfa1b9c1ac87d911ca206c19d86a084b3096c02e84d51d2e019c02f811d03161d5c72741558072020c07e81dd0a66036c37786eb0e1a1b2c379825902a9137e386815684b7096c06f80e101b2003c222843f0a8641d477c84df1fc1119e05e8023002e104405884a50b9a0a9c38387370495096e007844500c2096c26a904b22b6408a12dc6e104b6119c26a84f900ce003c222805f1f1a03f421f91410dda00cc01180170c82103c28a85b78b6e049a320c485092a3c0404c85b7836a089a27cc067001e111402f8f8d01fa018482586df0066428c04483b70d8a408a233c4d500ba019c08e805f031620d436f87090dc2003c222803300c2014c7fa8f8d20961be40ee80fd02ae106420e84670d9113160f5853102ad119e12c86f284b7003c221844509aa425a007c25b098a018c21f806700be3e2c0b692bf213e038c030904700a6003c85081eb0952150c839846705961cf44d086de801f1314031843f001e017c7c592bf213e018482385810616262c27c85b707120cdc1aa88e48b6f080476c83ae89f3096c03184c5087e4afc84f8581061601846ce9046894b02f40118017015e103c0da84a489bf033c8c244c7856a025a262cdab001d0ef6198836084070be41c183b0816f42c422390b4801f018c00780b70a863f8a05bc06700c6017c0078f6901fa01847ea811d04b638e4065801f0e7a0b2c36f87450e1216cc7fd80b7036a080c7708ec3243606b47ee836323f5080e033825b001e018c05b81b5023a38e40308fd50e7a1b7c370873122920b2c13b8033087e02f400b80ad200a01840318fd51f920a9c114824b04c217342f1860c816f018c02f8f6901fa047471c80610eda3f52007c06704b600cc21f806300c2017c06f817109aa080c2a183bd016a02dc0ee81df1ef23e6c7c084470e221cf413b8f950dbe1b84374914922821cc43d484c50a2a049c007810104be3b7c4c544c580be018c0308f790046005c20784131ee212142e6822909be0be412543bd84b6019c0b8843f00c6018402f84c520b23e6c84183bd0e79131612d806702e2037c019871104321cac371879a894b1454093446780c601848969046877b03f40b8803306eb1b7c370870922820ce4093852b051714542ac420389aa096c033817101be032c05e806300c2017c00f8017036a07040db820320b23e6c7838fbf03ba02b40d682a706c60a2c15e902f20de456c11482d10f4d0a2e00f80cb035a0d8c02f80631f36018482c9083110a1cf413b918d0dbe429c3a2921b23f241ba101c067038206d412d817101be018c05e806100be014c00b84470f2a0a2c7bc8ed11f2a02bc24a85431f323e044428089094a1cf436f82030de50a2e00f81b50196019c12d84470f2a06b40e08063017a018400b828b1dda414c05780ad0a86125481d9057011212941de83750c82403c82782cd10410ef62a182c08517077403380fd036a007c12d84470f2a06dc0e0817101be00cc0318053098a36d46d985431df6221439e82771012463436f86e106760cd4781870924360ce4779808705161ca437984f908ce16dc1de44c584b6019c2a184c5110a02f400b80af0196007c0d7844700c612542b990af0b4612a442287c6898b2214065801f03ba06b40b880df00c624fc3e384c5098e261249fc087011241b4840837504ee4634852488580c6007c16582d505a241e490d90648f8f07740b880df0066014c37986df0f3719040364795836e06d40b880df00c602f4030805f00a6005c7618fb11eba3eec05781dd092a3ef42a18089094a3ed439e82cb22951e2e38888848eaf1c444304733a2ee1cf2320c64100c640f413a901a8603033405e830284b70174031805f1c6a019c749825b1b5639540ee80fd02d6055c386872b087e4afc75780e70e2208640da81c10602381a388c5a306150c06073805d00c6017c71a81dd01fa05ac0ab87110eae43ec0308e71017a014c00b80ad054e1ccc73e8301057a134c2638e85108a0b2c05c473381ce0174031805f1c6a077407e816b02ae1c34395870b22ba018473880cb003e021c168822d22aa0a1c2628363043206b40db8e42860302f400b80ad054e0184031805d1ce20af47318e8504e60b2c07283008a6707042994729810e08b43644607807214ce06d809888930704394425b887e033c05e84e904b5107e33d852886e7206c350425b80ba018c75780671d26096c02f8e35030e395420f85a30a6614ac08e843f0ab2262c1b983d30c0e2614266893b0a5219dc33d85030c26033c031806100461e0c24186110c8e182220fc06300ba) (ReplayFast.packedGroup 6 0x55c3859141025100fe033800b002a041401f80b509d63b6a082cdab0001036e2788518816b16a4430403f887e033c05e805d02da055200ac00b00ce00540b58756802b003c222843f0016019c07e8001023a017400a8dab259e37f42a1855f0ac2393428a803f12c2184a01fc05d00c2392c05e8023002e104405880af0b9a0a9c0da8e49007e08a4139824b0e6a1c1409540838e76098200ac00f0002002c00a8083080a36ac2228d9f259d020e0078001088a36ac049805d0a8639241638e4d056a231426588ba802b10fc2b0400b801e019c000800b0106036c25384c3030e018402e8015020a392c7398711011202d42a18e68816b017403081871c9607740b480fd003e02d40ab91550e1a0b342f4872b1cda08640da81b7243638fa05ac05d00c2061c72585311cee018402e83a30d7639b200ac00f00ce0004005808301b6129c0c3816901fa014c05a852b002a0774073871102ae21144c5870d0c86455439582cb04320e147924015894e03f402e80531cae02241db85431c92393401f822901d20b2c00a91550f2207ac0f4921d1cb6397c72840b5801e019c000800b0106036c09380b50616134c2988962816b02d421f8001030e002c00792cf0ab2148402e8da11b46256c4c584210a6a14bc350897b0d2a0eea093c067001e0004005808301b610fc388895b084214d42978559024e003c0338001001602d404180db0e22262c350881f0efa20543b1852112f6211407381dd094e130c1e9816901fa014c49d878312ee0ce4145858f0462485417e8ec08517262c350868300ba0b2c16b828b1b4a3a342fa83ba8673019c00780010016020c06d8711127621140c3816901fa047402982ed04621a5419c878b23de0c0219cc2d105aa070c0db836f120a4b344728253114908c607381dd094e0dd48a98219066e0e141d4415589d23962072d2070b51036e26a818700ba396406d85431d0d036e0ee805d1d6e12b404480611cea05a407e805301ca0b2c19c91530a620cdc75d86bb1d45020e05a800b0002061c0b4806701fa003c08e843f019e02f4030805d0046005c1188083081e11ec28a855302aa39d472c81dd0a863a1c06d82cb01ca382405781d30ae63aec258853125d905560078155127624dc298830a82ab132c093c4cd1309036e01c856301fa39640ee81c1024e1bfc3848717098a066c75d85731c89020e2a180b5092a10fc118800b0002061c02e80db010638246fe87111089036e05a8495090a10fc118800b0002061c0078067023a032c02e801f01b639647268dfd094e03a40aa81eb03c6396c71e857303b206ba0aac03900ba018472582cb00a61ce415a8e4881b702d424a8485087e08c40058001030e05a403380fd001e032c030805d00a6007c0ee80db1c1237fc70084a701ce1c44165833906ea14c410c8e0b036a37ec2b981ae81b70774005816900ce03f4007806100ba014c01c81c101b6181c22486ed0e22055473a82cb1d0d08c624982308773153c2ac433983ba03948aa40b589aa02d2145c06100ba3a2c1658e7882ab1c2c19c86f4816b01740058543001e157400081870d9e0e8c05a84b3094e12c475f83b91d4502d602e800b0a86003c2ae8001030e1b3c1d181550b1a0a2c16580e503ba05a403380cb017a014c00f8017016a11043888e9f083208640da81b7015a390415381ad24360d8c73d822d08370a1c3a692208833077407e805d00a61cac1ba870d010e021437c8e7b1c820cc48f840b5830e1b3c1d1828b059603940ee816901fa10fc02e80531d4e3a8c1d9804108321bd43948e7f016a017400f81b5036e486c722441990920bf441c40b581fa4554379852b0dfe02d20aac00f00160a2c02e85430aba0b2c00081870d9e03940ee816900ce03f40298083007207041ba82190e220e8c7538ea30766106437981550dfe0f6c093441980ba12cc2588ebf07731b0475d43758e561c9c38686f3067310740ab428b80c201742eb8e6e8017135400540b58516049a005c00f088a019c0198001030e05a41dc80df016a002c19c841b00d90ce6222844300c2415401980fd087e033c06586df0dc21c243bf9141098a0ce425290610a56106420e8485092a168482f856308d5002e06f8443088a014c005846706ea150c83e4467a2b6119a1bac053001610fc222803301fa1b7c370870922820ce42528419092a150c844901d01121b12005c1dd01be03f439e827705961b7c371870922920ce4210841d001502d607e80b501be11140308eef1dce09d48ad86df0e12452426283390b663c2c2108f0525721b0478640b581be10fc222803301fa070405a841b06ea01b220dc543202102d606f8445006603f402980b508361cf4233c5432039106e0e0803301fa45ea05ac08301690ee621f8443088a00cc07e806300c2014c1dc8fd708363b8c04180d91f9602d611480b522b610648ff441b9f9601847eb803300a609d41148467092a150c8038fe701120edc8ff873c816b08a413a808301b2456c36f870922921b140ab841b016a098219dc3b10b52096e3e8877a80030004033811d25dd09660b48ea08003019c02e825b000200fc730400184b21214000805d04b610fc033805f1c6203f426a8e97001e129c2208e91067607ac29884f31d0213e438586ed00c239ac06680bd00a6398411486c9076e)))) (q (q (q (ReplayFast.packedGroup 6 0x13c47238e45031a09fc8db85691b0e160417c874d057218d424486589dbf08541d847b189e211941ed84cb0a3212343d087b09db70be41d84ed9831a0742757ceaf0bbd3b4e27885689da3343c7548d6521a63622076c1d303ae03b40584ecb89e2434a764c6ab0d523582761c6651b653b062dc91f49d0716fc2de8e829d7f16549074ebb8d561aa46954c198d1a1a2460c4eb7803a029c204883e9d63385428e4eaf8cfa16fc7114ead85ea0ea2754cd6509e234da753c08b012202ec064922e90af000442b4ea380c202241928376804b02340128e229d3f03e4899474185aa0cdc0b680e10e813a7609b9121244a075a74bc31723b53a562d886370c3938ce71985289d1b07c40e94e878a022212741c325005e068c711419f9c8e068c7238e27033e059273fc5831ab50c961918325005d39f604691a29cf708940ea47a7a1fa11fc3d3854e9cef074c0eb80ed044939d635586a91ae939ce40f91d0907f20fc2504e71896a120a713c31d07321a64713835c9cdf0c743a683990d3213561bb84d50d01381e33f874d07320ddc1738e069cdb203c3dd90d29c0f19fc70383769ccf160c3e590bc9cc7133c2658cda9cbf16fc2dc92b68983130421c4e57831a15b2728c20103a5391e18e839906f1391618e839906ed38063558e009c871f4c720c775076138fe31a865698871a243468c42824f1a540934e3d805e0c8c0934e39878212023dbc7b70f7d38de02580ac9c6b058c2a74e33826e157a716c69d1c5717143404e2781120dda70fc67b0cee387a6dcc3831b71388e1bd837905ca0a7a710c4cb0b49387e13386089c3b1a6c3404e1b85ea4392703ce07053d384e36a86a09c1f484c94847db8fb64a42705c3df25261f6e93187da9c1313c46a6c4ef1a99381e2df85de9c0b0f846d94e0387be1462700c4f11b6537fe1f089a29bfb090c86c4dfb8706209a547ca8f0fb51e962f085db08121e926fcc4c301c936ee10883b09b7308540724db58efa45ca6d9c687245536a634886850d45369e1e692a89b4b13b428d4da1842220a26cfc2ed0581367613983a885871c943be8211070a0dec1bb818d071246fc1d6809305da0b0a547c7b30a3d26fe1c483a8835714440d58578934f024c16349a187c2002a4c9c9a70a3d258634d85fe92b70f1c25c847c927f1aa42d7893da1ea174249dc6a90b5e4a82411c0bf1045246e88e91e8910b1a5c3404879896a13a239bc0c101861cda430c211041628ca424c69b0c11211e2c19264907f120c25a84a2907308444df4833908e169a411c1af018600ac2414141880e0502410c7ed0fae4a42404c38b0c811f1e00089348f53446c1b847a781a6058a3d1c68b0d451e6e24786a68f2b0fec389478ba2f21a823c1c3d30eff130c389476d8436035a3abc3cf09051d361cc874c891f205440e87ad0fa2123a3a6c6990d851d1634a85b90c111cf628e865f8f661f6a252c4a50cba197c31087c10ad9129640786070f76129239dc6950c111ce63dd8193236d1cde152802d09051cd634491c725051cce1fd92748e5707d408981ae8e530f4c2ef47278fa216a2388d2ab09051c3e44481c88e1716b492047098fd61fe432a47078a1a1a0237fc4f1236e446428c46f98a1a057c4a746ef93462052373c0e909b91b8e01080cd05491b6641783ac89d716a427586a68d9f1e8c8f446c98fde1fb431044e189c20ff425146c5a54647a2321c2110c83477c86546278812177a303c6a9127917d610880e4882f105c2e845e985b60c222ebc00110f116de000891a8b671a1429a458f842207122c6c68b2375157611982e3054914d635485af1279109e0718426816f130c05b4533870244ba290c0590e51092601a824889f303748c544f381ba43aa1a2c235068905e60898178823307e408c44e5826a4a3a26bc1f9219d1356312910e898f0b8c86d44c588fe11f428183c10a511296337856c8927069c2bc867f06f511ae25f85410899119e26785a488931b64868441da1aa0ae220cc7f90cad0eee12191ea87470b741384345868a09ba1bac5bb0bb50dbe32d91b10d4d0a2e070828a86b319fc1ac4339862e0de2185c4bd05ce189c328428b884a4492132c22d04c909862ca91e484970df454740b7888a02da118cd3f07c2345a08cc119255d0566387815883f703ac8d441e18a0615e20aac1f923c104a606e84ab0e71049e34083c5020b1714017408984664422033c11303f500562e384710c55003e14a82c080171a242d6929b0d41000602f805d00160004007801500ce36ac7144067887e033c05e84e9088a017c6d58f6a802b017c005800f00ce10fc0308127006611140b88105090a005495f8f7b1da6150c29987331f050056082843f019e02f4274817101be111402f806100a600547bd84950a863e847c18089095a0b2c39e86df0de6077c0f08f930d763e8a082c43f02e2037c222803300be033c05e80610046005c27280151ef610442e685431ee63e0c13a822922b61b843768731020a092c4198ed2824f0174005805f09aa38dc38885431c5e017402f80611c5a38ac13988a4820b070426340b583b6451a01fc3150659005602f84d7088611147cb400b802a002c033843f0abe158408e8106802b002c03383d3002a00fc0b5886f1046002c033803f02d6077407e843f0066157c2b0852b0a2a) (ReplayFast.packedGroup 6 0x35a2516c4c30935288e4a58a1d901a16bc91e47279d761c9a4ebc2fd17b926fe2d886910c6e25be12b85ec92d7095c6e947b78f6e14e225ec4bb0b41120e25e8da7090525a68db87c10c35259e0d3924892971aac5da8b411b6a28824a4c4f712731a4c86e48eb96c236d451f48bf8d0e22fa461c685127d22fe5168b4f1b6a2f1a3edc3e10fb51c9e69c8bb714461c9c5a148b79a4e2ec459e8a1d0e4f1a146da448985d64ab2012c489004912d63548dfa8913069c18b90f9065a04d47238360804b3a5c24480251d762edc5d58d42833f1a0c93040258912067c18b80251d6e12d44b78bc91aea3a0c1c188c50cd622da25ac7270d56122425a8bde8e4f1aac24486870e4e14ec465916f11d51c9e278819f062e009475b8e83116d1226393819f1d2e12244a48bb307060c5c0128eb71d0634d417c8d37065a177c1fb86a706de206c40f84c30dae1df432b83a90c6a18dc1c48d3106723a8c0e7874521fa127a393c489033e3a5c18b80251d6e1c9c6a28bbb12ae0be47418383065a177c09a83fb144a333410a84d3076243043e5c6d70ef11c9e35486830e4e14ec45f916f11b91c9e18b80251d062f045dc832d0bbe04d41fd86a713aa2e5c40e821509a61c9a244c19f0f9612240cf8317004a3adc4b48e83118622dc6b248c389da13bc4428d4689130c5c0128eb71272230c5e68e83116e13b4277848892731a1c35483830fa61fe44628d7705f2430432b84d30c6e33743998d70918b1a1c93047cb8d52067c18b80251d6e1f2c25a88c517a63a0c27888b7862e0cb42ef811d1d611f2e49c84f1033e0c5c3e5802111a614ec711818d00021e6c4a388b7039e23042aa836106551f2e0cf8317004a3adc74187ca928f1a2c8de49398d5212d23e5d0f9065a177c1fd8eb8896b1a1c1c188270f6613c418b8f0c891322145de419f833e3b2425a86831d2e1f2c6b08d3317a234341c192530fa6203c358868d0ff21eec3a9848918691f2e0cf8ec9096a3a5c1b187cb1766251c4a58d3511762cfa3e5c19f1d9212d41b187cb178a25ac4b38d63169a22ee34183830fa61fe43ba82f924a645cc8ea865721ca1a340ef84ab01ce18ec1cb47cb896a1bfe18b8f248d4b0cb434686a4833f12d43418e97033e1bfc45d8ebb176e1f2c67b48bb91763414267885116a122ee45d8ba9099e214457d48bb8d561a0c18b8ef9004a0e0c8b7882710163b9447587b323763a0c3458c431e0e309237fc6831d2e35cc6a08bdd0d560e0c8b78ee51891067e25a86831d2e1aa44df86ff033e2ec467987cb85f2133c780419f8d060c5c77c80250f9624e45d28e83070645bc3e98827180e20543d984e52262067c7838d028f97133c3e5885115e91f2e2678a2e8dff26fc35484b50d063a5c37f87cb1e0a2e823e5ce97099e1f2c579885185fa0dba3e5c2f9099e1aa43418f008dff26fc25a8c0f0dfe2bc418b80251df222ec74182fd0d4e205440d87ad0f7a1b5c06d865707a618dc7578ba7031a3c1c8b18ba28dff119427884cf0f9616044288e471cde381c0c683d30dfd214623284cf1cce0c5c6918f47062e3be4012836110a2275c7418de29a4705a410a83610b520cac08e8768981f12d45e0c6a917571a0c7824a2f8d063cfa4dfc6a9096a1a0c4df8bcb22de30bc2728a2e937f1aa425a8683062e3be40128e97137e33e44a990c708ca3a0c3e9880f102a1eec85e8d23110a13b4869818d1c8e432c60e49bf8d5212d434189bf17560e0c8b78ee5181d26fe23289bf184e2f044f04c27862e3d1a5e0c317004a3be44668e8302d208549118bc1110a439c1b0853f1c4d26fe4df87b1096a13c43548683070645bc8718ee51802160c4f98555184d26fe25a86a9137d378e8738884937f1a0c1c1916f1b6a3b9458644b5896a3a5c7648d8b17a634dc34382f907061f4c40787750f763b440c689bf067112d625a8d750d5212d474b8d09179a34b46bb84cf0d0e3cfa25ac4b51bc53cd640085a49bc71aac18b8e971b36350c5ef8d1b099e36e47a38a489b731a1c6dc44b59d2e3cd45dd8f35062e3a5c25a8f47144912d679a8de30d563a5c67d82f908ca133c5a28305096a36d279ac3171e6a3d0c7a389e29e873cd46f183171e86286c7a3c13506593d1613f91cc9e87133c34386ab1e7f0be47804f378c6a2d4a79acde3062e3be40128f35175a234c10a8465099e3a0c2d48e670f9a2f0c3d687eb1e0e4a0c5ed4f359e6a2cec34386ab099e36e279ac6870d5636d26f1ce971bc63512798c50b1109378e3558d1d17c22db417a8de29e5f46c432d46a5823a1a92783c69b0d0213b47864b5385f20e0c91c4a2f97962d4c6da8a2e9bc71a1c1c1880f21ca1eec1c48f071d951f2e3e58566896b378c25a8de49b6b0e0c10a8db50d6111fe25d847e9e4b13c478fc6a71e2f205478ac7ad1e1b146c785c11d06593c262858680896b12d423f4f07831a0ce2782c38324c13c0e8a087889e030e0c8ea47fd85f21ff277dc7bb0ad13be609f832c90031f444004ef389ee160c8864659899e1962777c2f90cad177620185dc9ddb061c8e94eb187a63ac2773c4bb08f93b8626185810b4939462dc8ee092c3063472846cb92c20a1e175826a82bb0574713422b84561b2c3a482869dcb1aac723818d104e38043e183d31da616047038e6e9dc310cc4b0448997a2)) (q (ReplayFast.packedGroup 6 0xaae31b82aa89371f04869447f8a9e10cc2b044698d061e8a012c3170049107623f87a688371aa473643638d361a04082c5c302090ade716802e8567069c1bc417987ea14a20a4c5af1bf900968ed802481bb13dc3db403d8a16170c70e4025807a052406e802516ae00945e78d7b0d5225e44ba8363117635f206ec149007a00941598179004a037472381a70dfe2f1a06ec31716ee432c40a87ad01ba106c5e340dd862e3afc06e8bbe82f30524012803d05661a0c0128179056e28bc8b78c3d09ca23aa15bc1a7056e391c3d9923118790ade18b8ebf01ba354a0bcc683004a1aa41c182b707321a647238e4509ca06340d3827f0d4622fc331866502f10ade34186a9070612d43d9880b22de0c5c15b8c2b083713c478642b79d7e163461042b3976a34e435482b31a4e1a0c15b8c1709ca252a15bc683180d0ace34181a71c8e45bc60b4149807a009469e802517ae364c3548d7f0d0e0e0c25a87d30f661f0c3ba81491ada13c41238d550d2e0adc19c91cd031a09fc8db8ed302f2185c1598d94856f0e0c1c490e505ea2d92123c31701b9052618b8ebf1aaa0376196811d23d100f615b8149007a2f2475f869701ba2f445e284f1048e2dd41cc8e471c8a063413f8468848f052401e80dd17923afc5e283170d4a0ada06ec2b717923afc01e8ec90d2e1a1429a8339031a0e0c06e8d6109e2209c3e987c30ff215a42c086c30c6a3bbc6c340dd8b5e473413f8685036a03746b184f1083503761c185b30b5e1a1440787df0c3a12bc40587d725261f4c3fc82f90936107457d865b048e037427c83e10de2136a234c46924bd14d675f8ec907121a145d3449b8fba1fca15bc03d145a2ecc69981490936473413f8d3505f22cfc12187dd056d126e1c48399182a1a3469a82f91c2505265e48ebf007a3b2434b8d651d5205246c485af17a61a1420dc339239a063413f8179870612d440787c30fbe15a420d861c829300f45e48ebf07122f4c76486852416362a01ecbc9029200f20aec7bb1da505260bc849b1d7e0c5c37f84ff02ba389c4ec8149042a1a9c40e87151e1605ca24dc49b02f1112e3ec844a89ff0c5c5de449b87062314241c66b062e3c7a157d22d0d4d05e618b8ebf055e0ce48e684ff17c21a5c13f818d179a13c45ef84690ff205e48da85810b3a3b4c38887bf0fae4a441e983e1175a0cb40e784a082f32f7c2d78bcd04fe063431a848312d205e432a846507a6130c5d6832d039e126a27fc2af239a09fc19c818d1d7e39d427f8d9b1d7e1a141c184b5101e1f0c3ef8b510c6a46d42c08ed31aed13fe19c818d1d7e39d434b868509fe35d41c184f10fa6209c3ba87c30ad23b6c2c085a31e6e1b0a27fcebf1cea473413f8339031a0c5c75f8685070612d440787c30fbe2d4431a91b5065a160409a8ed317410abe75f82af179a13c45ef8e0b173e13fc2aa89e289ff0e640b484fd862e0aee1b08328855f0e2475f8e750d0a0abc1c1893f0486482c5b642ab8d0a0aac3e9880f127e1fe43ef865705522d42157c38321ca0bd45b542ab85561fe43ea87eb246e0abc5a8417990422d4201ec17917923afc75d8697004a00f41cc815d1c8e39140c6827f0e4e22dc27e89d5042a0aec35344fd8d0a0e0c25a87d314461f0c40a8635236a16043908568829b32f4353403d862e3afc34b814d067247340c6827f007a2edc5d88b731e8e275410a90cb0577205440e87eb08d21f448dc85650b4d00f68e6827f0672063475f8ebb0d0a13f460d88db11be304c1c184b5101e14d43e187df08ca2d446028635236a30742c082f9083a0aec2b491d515f600f412084d307d111a63de87eb0ad22d4420dc5810c6a1b0a0a6c3171d7e3aec3428363071211a427f8bb7117a2dcc2d7868d1e8e275410a90cb0fda204c40e881f0eb21f443be85a90b4e0ebc2c280e9029a181c351414d8ce20cfc19e814d0aca1884116841a8c0f1a342d788bd0d0a0d8c10a90cb0fda205440e881f100e1f443be83110b52169c1d785870b0a03a420d8b510ca6431a20dc2c9083513fe1c48ebf1d761a1427e838321ca0bd458144fd8d0a3afc75d916e88d32ec41c190e505ea2cf20bccbc91d7e34b45dd8ebb0d0a05e40ae8a251b6a2d120bccc1f1a8616bc4ac895517761a141c187d3101a1dd43a8817909fe13f45e0838907220e4c8e6827f0c0e11a46a287f31db6091c1208217228d05e63428bbb07061f4c3ba8c1f062e350c2d790f9065a33cc09a8389144a0ce410a833302f2073c0e583b11d9a0ad47af4cf3862e0cb409a9211042a289265ed0d7246d310e049927c981f061c0ec4c078d5245ba3dbc693029e1eda5d0ca31179a35dc10a838317412f2618b8f470ab51ede2c187b69783482c6a24bbda1f20cb43f8c13506c11fb63f687f1102e1df4865921117752ee61f083df19791ede3db8568891b473c2464ba78706439490582f516b92e9605381d896a71f5c8f54a2d87062eca2e9c5ad100d105e26780e485670be45a985a307610aae2d7865705560acc20b8b508577118417c83830d0a1ac43a982bb01261fcc40687d90ba618641e98a2d16a52e8e17c83831dbd2e863e987751db52d462d7861c8fbb1f7491b4afb8d5243d494847dd8ea61f7220ec38305f2107257ad1950cb51f2e1c182f921821f2c1d44a3fa4f2196a517c6ab0d52) (ReplayFast.packedGroup 6 0x10c194830f0d1a0e2c35088151026207c3b188070eb21df485f8bc7076a179c78e82c9045a042417e808286e71a341b94f43a1f20df44fe41558afa05542bb40a193460282174c6810c1244dc1744f3f8d5a3cde1c092529e5f191c2ff4f2b803645fa1a8c61321650ba6174835104d502ce02580b29e3f3c7c75a4f2586320ca278fca3913960bf451d8a390c161a9c40d86d714163c7c50a84cd0cb53c7e2dc860b1e3e24bc50f4f1f8a2a158278ec315062e27ac4fe80eb86fa03aa69acd35005d3c6e34a86470c0139962848ba6920b095c48248879e36221c7324f1b9e3609dc13a901e9e37404c13c90409d7309cc73c40b188aa3ae2022c04501613c6690992929e2713dc9284ed5838206dc76a4f0988de0f4206cc0d900e11bf60ef80e70df93c1e17382a49e0b1a4412b85e69e0342fc1c5916a9dff409477dd07704e64132778c6870fa53b167628f1b03723c82773c2771de10d3e138826d069e44da772c23905393b7e7ac84451ea53ade11c910a822b04540b341ad835a026600c8098978f0c3c1b644b983f206b204cc02b082100ee01d809880ff03d403f423384660b8c135443d85ba0c22089c113178d0f1e25c83c70879360622a86109a170f0477345219a16357c76d8d8080af015c02c83408107148404146cd86823adc02b86cc9db711cc2be42eb85d609c2768c13d065d3b362c185a69d931a1491486630cc224f25dfcbbf0a9d0f3e33d85790afa0f3c7734eb7867a0d040f481569d6311e42bb47e987021f4a12ac7e904a91c761878381237e0e2c38e916506d93abe3418ead870a4982384c7090c3528762ca91a68533446c2b4428d8d0a2872145c2cb051507be14c828d004903e60f7808d01f2456237bc0550ded3a6689b826e912f023c04582bf112d0ede25683b70845056e0f5815a9d073fa47f185311ec5262e2dd862c930b17048eb417180be4b5c0b88f2b02de3c620b8c16d02e23db24c0c8e111b2155442944fb81fa13ec29c497b9f1e3fdc74c49778326458a494c0e30b512416187833c8887110c85948e58d2e018c02f85090b2a153a0b5c16d02d63972452c30d0da107760ee88a4908b48b435047dd862e43e431ec32d03060d822f3c30f07160cf212acb5104fe0b020eec1dd0c6a2614741898a83bb018403181dd0e8a25dc4c2898b0fba241447241dd930a0bf405e80cd061221144bd8eaf04aa262c30886890d42206c36b81dc84ab262c4bd8985017a0334184806105fa410c31b8981130a25ec0008929017a033418482fd1d5e3ab44bb85bb08aa177a0eec00105fa3abc031805f00ba014c12a85e720e63a147c0908708b236ac22a863d21063f8c83d80e303ba05bc01b91388bcf179c32b4eaf80c6018484790850bce4102756c06300ba1734005860f10a20f4c261845e8fbb261417e80bd019a0c242e6806106621f744c08ead25ba183c8204ead80c601842e0873a8fbb0cc4741806300c2017431b897b0fba1cec1b0867d1d53060c196490580c6018402f869d1d46182433e835d07121a9c40f853b0efa241417e837d07513a8e31a8e838d4e0bf49044e7b87fe49d22c7c3850b1d39be05584a09cdb00b490c414b80ae052a733c6a924e53986342926483cb015c8a941db83b60792713c0571dfd388e223803700dd385e34287d29c171a1478e4e07809e43fc0a34dfd841636d203cc04700f137ee79786a09bcb21445854de385fa4392207c04f081d374e8b98b0a9b6b13c4090851b223a14ca6b1c2110b4d353631684c70c11304e046808b1825351e0458091094134e604680910af934d618f8a2281d70e2c1d440b181d602c2693c5bd07f2176249cc40b1271141e28185070365348e2df85da99e707bc0d94321864206ca34fc69f1e1132f618a91f699073c4c72792d91c2d30561fc85050a511c1e34d8706982702ec0628e7a976b02445da4c07834604c40eb43038176031c1814727834a1c9a602c509252d2f2616d82e10c592f1e0fa8164978b0c5c1954bc186fe494a5dfc1f50226058a5dec1f703652ed61e0802e976712042de83c10bbd2ec617282a4974f0f3423d4ba187063ab25bac2e904d92cfe223827c967b0c5494b44af895e35346964b03834215e2516c21522e51f763ee8e61202e4032511c69f0e0d27662ed867d0b7a16fc1968979826200ba4bac319063600ba49cc3f912710c7e18f8974892f013424b4347868e1a02462c54b0a7e1a023eec8c50fb925d6190802e92d340ec2988f7492b33a142988e2e92ab3e1429890849297000444e493f85d609b2001c059000524e60a188da83e707cc73b48eb899616a246fc32f065a0c541b048db8fee0cb418c802e918b09e41398e6a917f0e2c1be8640917b050c197421b8342086c0e948bb9d3641dc13b904c916f07640eb821b03652086055849e8fe304d419747ed992e42fc61847dda072405c74047c1809e103c18a83c48f6f05844a7476d89de320a088c4cf2115043e08781110d01087610e876c83e707cc0e947a783aa05f40eb47a3993649dc58d47519bca4752393c5110af11c8627884f88e231a6c30046f18b5e4a2a310c27f08c21882352c5af0c351a8e1f08e008c2f0cb43f883288c0f1a14930456584861fca26dc3e109b514d62d7893889f33bec40744db87be32fa25ac693233112be27884f71a49))) (q (q (ReplayFast.packedGroup 6 0x1b62050c3e101411bbe761925289d71f54341928b0cd21f4a1d2c3a509d518fe37786a685e70bcc31f86568677084419d4fef85da130c32d465f8b5a3d5432f8f7a9fdb1a148ea4fe987163f6a7f3c693084216b412b85ee9c871a1417e8e429ee7053c7b94fe58d2224127eec26704793f6e187911e9f8b1a1c30f44f9832613e27e1d2090d413f062dc892e9def1a1c77b43b58b5a0ed26f1c3851bc53efe1c2880a9f7b0df49294e8f84ae417251cca391d1d2c0e23986310c5e19ec35b85768b2f165c5814fbb8c8e46b27dcc6850d0e33127bbc5c10b8a0a923a3c47302aa14440a3804f00964a1a043c0870e8d288e0278a229cd73f447bb816f1cd53ed617e90769f63064c5e341c38f861ef441387cd0386169a7d5d12306793e8e1c486c295eb084457a4fa18d5a0c3c4034f4f8b2a14244544cf98ff61f8c1da4bb99e9e19ec76d46739772332c1ee8cf88bf316b4347867285d717e41754f9f87f61782530c38306fa29827cec38707022e524c9c6871325006e00d8029028d3e6e09f813102091fa635687e8885312c429884289f33085462a453f8a7e129c85b41f183e2088c06083a09d2b0a0474a4f97901619a42e74569920a15a41da4e4d8c3a490c1b542b7862a32f415b48898f3e177a299c381111214ca724c10d035d02be02580ae9b830c3419646dd9b820cb213ac38b217e1b741d64015805a0a7415182e7002906060c08e491c9a09d47e74e4984f209cc72541819f8a392413b8fc280f3060403c4f95852a0b127c9c4cf0ca93e3e09f898e9f1b0e2c10586409f1725d41964f7b87c2173a203c4070a513de633490d88bbb16e430585dc86af0c541af83569ee71a9c0b9871510393dc61af91a09edb10cc9614f13870a0df45494ef78242187a3dbc59f0f6d3ba65f08bd3099e2eb2156c2ad1dfa3ba41548ef6897b07e425e4321863a0c826d8c5c10b7618326d7c2150b4d1c3e6d78db10e1d1236232848d1e253d7e18d813106593d7631b86549eaf19e48ed445388a614a27aac4ef07c214627a9c019026203b27a8c145131d3d3e23986309e9b0514196461984160be47f28fed0c323f6a390c02f218605e2250c499094203c607880ac856b1aac3438720856312a40f686f2855b0ab483382b1203d0ab615a82ad202920c622f85608def01345da425f866e097a2a5c037088e01c202ac0550de6458437b914f0dbe45a40028073029e097a29fc44500e11106253844110610d1e2dd85de82cb05ec0b281630a7e152c1a344b781f612da7a5c379054912de17084b69e93389c2114117822e480a132d13f04c93d1e220919a9e030df47804f4384720a92373c6530dcd01c60718070813f027c0ec4f398d523ce22a3c5470a7a1a0279cc6ab0d5a324a797c2311b1d0cee1c2833a8beb0e142fa4011a2aa389c00884229e3f409482682751d350dee1bd81f706ed3b9e77e8ee71c1926c64d88215041629524d8c9cb042226c207acf411c4a09dc79c407981ea01e278ec38506fa2a2a531c383070a298a755c44508823aaa03dc04900f53bd610885329c3b140470e4edd826a39f276bc37d061e0e2c91a40e58d520392756c4cf0b513a8e1bf828105f23c020e2c6830416209c39181c49c5b432c88b90be92170a04048808b011e023404a8ef51dae11940c9890a9c5710146a349038d561ab448146d986fa1b6249dc6851275388e140863720d118ce048808f0c65387e33c867d0bfd367e8b290be94733fbc0b78f8694570e0435682111c85063e0c78191228d289e75383fb1a8d06f60de8edc9447149c2094a1f811e023485d4a158d2a170479741098b72042220fc405083e24ba505c6951c55276e16282c70dc6463a4ddc02b0a1e12e62be84b90aed25be04780912325218e162882381de02ba3f3c6a924a51e5e1f092908e73038c8d545698db61f9a1b3c3670ad11c468b891308d9f038c71145d58d3a0d722e8c711109210cc309444b8b8218b21dac69112dd0dce2e082d78c8e18b2164c37d071642fc1d4827f1b3d09f61c5814d8d5a0df4872406785da0952021c06706c2010a033cf1f1466272c342886303ba053412189db062a237c51d811d00ce289c34586a1102a09f450f87f7028a050c736802f137638b41338503257628ac14886ab0fd227f213eca2704f71a2c3674067939628e451d88df10c6077413d8a1f1d46019a13dc31525321fdc0a2810480cf09ec0218f1f1466272c0a6824313b6237c342869504fa28dc9498a0b08660b24284859504c21b0c033894e859309ec78f8a330d0a272c0a6824313b6237c13e8a372526282c219929107c228541e986a914760c5443181dd0592170c2e282d7005e04c475689ba85af012c09f82c5058e0b6c152919f06120e6419c882309390b2634a868114461a7c70f802f009620fa13ec31510c607742e0862d052a46b46028a230d3e0a4c4fe8461145600bc356837d027e203c39c89ba84f7112c51d414d9e3e28cc4e58a3b029a28e417e8f1f1466178c22585d50ba2198c350881b0e861b5c13e827b0cae196c0718e2305ae12ac36f87970c89010e0218a3a821308cc3044083848648da021c083008628dc32385c10c5a1a3413f86a1102a1d8c85f90f913f9010e87c8043010746844f5404393fa3d0c78f8a330b5e1aa451c86850bc60dcc3ec92910ba2) (ReplayFast.packedGroup 6 0xeaa0f5c25900c6018402f805d044e220c7b28ff31fa2393c1c288430f15000e15781cd04b2032c05e806300c2017c02e8835044a214c7b28ff31fa2393c34690cb066e20cc40f84b103d61df400183ae855f073412c805904020844157855510a61a3486588150f5a0d6408e8bc510aa0df4165435984b24934472885e855f017c02e885d1106088e09a818a839b145402f805d0a56434427788150f5a146c08e81cd0402062c2ad41cd89de434440a87ad0a364404020811d103a1f44295851504b2032c05e805f00ba0cd42d482af0d9e1b842ad91410316088c0da84f3024a03f407f8ecf039a3d6a19ac60510650b2e472885f0d56494a157c06300be017471885311d25096602c833504b20d6415782cb1e922372165c84100be017496580611cd610fc865881d103e1f443be85cd096216dc47281dd128a08542c38f651c9e16a419b80e305960eba2e6d0cb103a1f446d781dc855f0d6412c8f23023a0abc0ee87691b5d16de0b4855a8a5f0c5c15942af82d20cd42ad858106b20964791811d00be018c34b854f09da0aba165c2cb04ee01521acc259019a032c02f805d234243e447a83a112220e2c51c433582d2032c05e822500b2018402f805d1e464b2c2a8814303ba08547b2833512ca053c29888f512f60d5435f92c6866b017c0ee82151eca017496580611cd60cd47a486050d4220743e888e110ee14c489a4335829e0cdc44183850c810166030805f00ba00043e3833507a60d642978059077204f42eb8857070a082c7358f652342236419b864080b314bc08e87c7000220f4031806100be01742db81dd0ed2173442b81350bae08446b18f651fe63f4472791a10b5212c40f583b3006e236407180588b9b05a42b04359819602f41ac82248773050c933852886b3032c05e85cd000223643e3868d06b2080406580bd00c6017c0ee8223106616048b6867f0cf20ee21acc201066a0f4c3e3800106b223642a990cb03ba247c3ff881d0a061f44766892286b30cd41e9806100be0d642a987ff819602f471946c184b6169a19acf49066917362728222866b000419a892b0f8e236434686a1103a1f442e682010d8205f43ff855303ba247c76689230a0614a420289151d5a24ca3ffc7c70002236434686a1102a1eb480f85b68d833a842e6c05f00ba14bc2e685b70a4e04f474887ff10ad1736297811d0f8e000446c868d0d4220543d680db0a3a248c27788e5123d14be02f805d0d810cd600088d90f8e017c02e80230b9a0cd4511852f04021b060c58c8310ad14be0008bc5117e23da19ad0210b6e000406580bd00be01747488335123e154c42b82250ffd0cd63e3800111b21a34030904500be3e2419b90910d42204c19a8063212a37b434185310a5e4264368800b0d821afc2d58609125940863e3800111b21a3428a87c700021a8440a87ad203f036c49188e50ab138ce71982229f6f04749264f498d324b1a2eac06100be0d8418a85d49d671ae48eb4e1f8d0a1c2a302c68b0d1a23822ccc59903c1110e1bf838114e902de05b8ebd088642d2244c67d0cf219fc30284891c3d3aae315863105ce3b9205bc0b71d563aca77ecefd189e133c62e4efd8996134c6374905a1e62322243c637090e1952008c38b120a48cc898400d802200347a44ba78d0215bc25d8ba683733fac77e81b91f6d4076808901785ea0bf45f04d358d0a1a1c69e469f85fa0be4526405b8766016a259c69f1a69016e02d84b322bd405634085118a22143c0174cbd989a0e2c65843cd879a32f208dc67b0235404e2d086c2a0232db417c8afc9ff7467c06a8ffaa01f1494877422d845a0b44144500d8d5a1ba2801d08b0a62420a0f4c5c9052618b20acc1e9066e056412f4487890e186a770d1071dc222a2373c4ab0dcd3fee07d84e8895b12b48c883b6951f0f845478f7a9fef02ac41f4fab8b5a4a2a7d4c29304793d1e1ba83fb87f618426dacfab075508361068db49e37064c3b04eb983261572739c6850fd139b695e8f049cbf15747d48f049c4f1a1457d476187161d842ae4e158d0a3682607cbc9233d2f1e3058eb4946f38547014755859603a436782770ea926ee52e82fd15d126e61f08ca6907332a40058ca48533064c2788299178d046e08d8104900b1ab40cf455d87162f1a260cef10f9a1a1c1ed84cb132616a40e0928480ff01fc25144bf842a082c54a448d813214a221cc0990971104641c8ad3041628da1a9cd8b04222ba21a1c9b9042a2a9a192d28d0643151418fd17d23c90b5633e86790cfe08e42ae8f070c0104be18c812e8277160c267848c825f018c2a985570872032409784bf098219e433f86c30276101c2a9855721e610e425f91e701a6030c06a867f00c614a409d840b05a904ee06980d501920c9418f83a0825f04bc09d802e85ab155c2938411009201348fe832106860d4c3d382230315097e16a825e8f2311bc4dd427984f23ae2256c4ad25e5116e2538f4681b3170478d40318062036203cc45b00f1009e0138e6c8dd31a2492945738d0e2012252c6ab094913863418e72897b04dc60742ab8d520aaa214c5bd1cbd027604e84e084bb0efc1e4852880db15cc25e40598a620164036842904ae09748a6406d8f22389c374825300d919de02683c1092a10421acc67706b120e610a88389d871a1451546d98d5a)) (q (ReplayFast.packedGroup 6 0x54e4a581510aa222820a8c0090006018402f884f11464b54456887306c243441c28315103e1df41d5812587121a641ae405580c6018402f805d1b86372c6de80551b45044633f852881bf22b400180090baa0e241b0884f0a76226c1be92a703b901be103805a8047183c443400d8d12008a004c00306be0004004800d1269008e31b8fc2801b00340048001126623643468169019a02f4030805d113a0c2417e8023110e184403786351f8501be03180610e89008e0008933113a1a34031806100ba008c00b84130c2641fc84290411d1637ec25382570e7100360048001001a24ca02cc6ab10150036000800911b2227486582fd027a207c3be898f01d623da004c00d0012155c440838500b2255c346806100ba22840ee822704220604176878a801b00240f5800d0012016409a898f0aae23fc865837d07161b52006c0090aae228417e895280130164006800900de04d44c7868d0d42207c3be88150ec6037c381889b0592225206fc81f0efa20543b182fd05ea243c16488cc80e7061c8f7406f84b20022029c0ab058d0026006805902d2000c06780cd017a01cc277806f026a22b418488ab21a2205440e81870f5a1f440ee91e90a3201040048383112a47bc44f84e704ee119a004c1dd21a2207c3be815910261ed4349852b036a000406780cb00c6017c02e80530f160ea410b838b0722226c00492d112b21684744406f80e6003402c80cd017a0c240da816900060004030805f00ba04d406f82571eea39a479981510066049438281870dca07747e7821700dd037e06680bd061213bc34981b502d2000c00080530222432c0c388151026207440f81dd0f5a1ed43e8877d23d2146402080df04a6054c0ac8009042e24a2004c00900dd05661c98209075d054e020869300c6017c02e8e851c5e25640a89105024a3c0c22040098dbe1b848a08125001213ec2c486f281bf018c030805f00ba40ec73489691f9e037c8d584a72209044609a8003019a02f418481b502d20004030805f00ba061c0888f751cd23f3c79981510066037c3804111819a02f4184800100c6017c02e81111c5e3c447b18f810066037c0378f850dbe116422a87871f0611047bf411184a609440ee80cd017a0c240da800100c601740a98151066e04447f18f3d1d0a085c0198700822307744d6884b019a02f4184852b019e032c029853102b2085c0f283a917420df4469891123de4b444a084e70b4204420f2c4ef0eea1dec3d687d10a3247a42d28041076613248a341598b4e096c1d7407380e615544b24073801a01640b4800300c2017c34685550306061c86581dd12c6205440d881f0faa1b5c3be807312be37ec26184cf126e07948f7895d060223048f583830776494c12083a91baa05646df41e580b201843ca83011182483496d8dd480e7018c030807312ba182c3998603126e18d432c40738e9e37fc49b91ef03b2228c62188c0801b01640f2800d00e608bc2aa8882845f0e1434682af0f1501ce00681e500b2432c40f877d03ba01cc1c28dba80e7089c86588150f5a07748f4910100820f4c40e87d110261ed440d86d709de14ac346868702d2000406780cb106e22342a1807308b209dc419910509f614dc10b8209076608bc2d082cb08ce222c883887c8597195c31b863b00b508be030805d00a6379c744903f045e47fc367427780c6017c2c08e830b46400c7c1407383ba018c02f805d08be130c4aa85a4801b079402c82cb070a1a340b480030002017c02e8053030e432c0ee8815103a1c7c3e882112386358c32085a909520e4c1c880e90de6003436f83371c5209dc03942cb90e60bf444642af8422077212cc9ad05fa22b20f2c6870006150c44889ad115a0e1417e818703ba1bec1d881cd9b8e20ba006d0cb103a1f44000806300c2017c32088330f1616a47b08fd507260e4425880e90a6200320bec449220101660b4800303ba01640be852b0aae060c47a88dd21a21a2c27781cd102a204c40e87ad0f6a1f44880804103ca0cd429c8d6309f608248a241e583ba434440a87ad2202207c3be881d0fa2205c34586830b12160c2c588e303ca21dc96888d70d5a0df440541e5907605a4030805f00ba0e14108811f0f1616a41d580e9059a22640f2917305fa38a43aa8f60839b05f48f487b3103a434447a417d82d200044c040599b56000e12c800302fa216c02c8551019605f405e822504b2000c42d886f10ba434440a8f490ec6214c0e6814303a62f140c6885504470df42ae41cd84b205f443781dd10ba434440e87d10d160734426417d80060abc0ee835506b2250c34590d1103a1f440be8881039b08440e68d6282fb017c02e82231286434440f877d040205f42728bc511ba0b2c47f43598aaa01621aac55700b10abe001805903d7155c4ab418b8b5a48fa001c00304b221bc0f58059019a032c031805f00ba077415784e5026a062c5e282010aaa24441d0896506fa3e1c84983ab0a621b02157c1dd0006096443781eb00b2017c02e8891044e1bec1c2855503160eac4b2811d0d8907ae065806100be0e241aa88f5071624445e28339023a04d40c68e49112223944b281dd1236163a001c1dd1e92000a0e6c063044e3fcc02f8f650a6207aa001c059039a0abc00185550c0a238419a86a1103e1df40f58135178a2404165c37d0716) (ReplayFast.packedGroup 6 0x334c3548cd9124a248406586610d5e337406786a1102a206c40f874f0dae1df402e8db123ae2e6417c90c104060ea473184c909b2077c10882d90dea18b4376827f0fe600ec15c405d8cc21a8440f877d0d56249449086ad0d5e038c66b8b2905fa0ea41d88deb00ba0cc412b83a31bb1038e06f86ab0d523364065898517320be41828dea81bf1aac66e86ab0c6a336c067c6610d563f0c17e8b28819b20047c940cb81961ab458882010d5a03347cc89f6819b033409a86ab0d5a314c06681d90126317c3548c5b0d5e13843a98c5518ba214417e8efd23de2c0c5c0827f057103363568c550d5a2a2c10880cb8d5a317462f86610d5e1e2c17e8b10817b1f346b140718b5220048604063a25216a2030c001092621a4148851080bf33cc0ec405d83be3f0c6fd82d90956039c1cb40558d56438201bc001027e25e201ac0f70bd100ce330866b108900c62778fc4804313bc7d0401782220cb2009c1430222476a004c3810531001e1878253072a0cf2001c4f11ded000600180170002002400385d50712178c1b08331019a02f4031806100421f1c22a860b13320c244d682fd0026234c5d087cb04861dd480c901b20161d3c220856504ca1e3a009c0010006008400389ad05fa033405e830900120d8434e806300c2004c3bc86d70cae18d4304853b1eee0b02009c0010006008400389ad05fa00242ea8389002600cc1d740218006002400385d507121a9c40f877d00624a941d7837d00020bf4001800906c214ec48740078006002400b8361019a02f41848d810c1e00840038037118d001e0108003134a1a9c40f877d000200241b0831500c2017c0034021819a02f4184801700063604307803500aa00241b08315019e018402f83470ca204940668021053e000417e800300120d8429d805d11a626a4711891080bb000417e86a7001a207c465877d17410156001800906c200de1a38036806b033405e8309000600241b08347006a00de160853b0dc500d600189ad0d4e207c3be800100120d8418a806100be001c46640318066004a00bc0cd017a0c2400b401fa56a070477340178026000400480cb017a018402e81dd044a085495a4013800600241b0853b10aa0df4356801310ca181c43740138012000c42b801306c214ec42a886f11ca217c0ee88df023a2f1c4339131102a1c7c3d68ef5249a1e62009c00910de002442e80030002018402f90d106c2207c18a853b0d321df442a835d06fa0e241d482fd10d9001e0928ba080030024000884e800b18dc7774001803e22b44a580df0012032c05e81dd044a085400084c308b2001c2a88005023a16a43e78769102e44c44a6400580ba0012003c00103ba08540658009017a089400f80171296033c2ad812b08a6228c009850302a100060ee82150196002405e8225003e005c000812b000e004e031805d0f723952003c1dd042a000400480170256228c00f80cb0ab639dc05e82251296033c02e853102e216842b8852908aa00160b58f2c800300dc0ee82150196002405e8225129601740008e5308aa3972000c52b006e077410a80cb001202f4112801f002e06d400080cf00c605b4002872f0e621e1c38b86e10062001c79490011ffe3b8c1db81cf200e3eb495981e302060152003c52b0002018c0388007006a3f242538422800b14ac01b81dd042a032c00480bd044a038c00080fd0202004c00282290a7e3f2a080c1dd0196002405e8225042a00dc080894b1f8e11547e6410181c607740658009017a089410a80371296154407e852b115a037c01a8249049a002c213894d1b9a36e207ec94b00c63ff422a9004806f077410a80cb001202f411280e3003e22b4031805d0d4e207c3be80371caa40042a586df0dc245243988fc90452092412f9210806f22b4001805d07a61a9c40e87d10e2a077410a80cb001202f4112801f006e39640bb811d01fa040422d878d21f636bc1de815a8203033c065805d0a5614c42ad90c51cb500de1d983d303ba08540658009017a089400f80170002033c0b680370202156c09585291e52140c29f81518b4214c40b84101806e0ecc45686a7103a1f440ee8215000214ac29f85a881c7007c00b80090002032c05e806300c201740ee8225042a3f54725816d1e42038c7eb81011fa600dc1d9853f0a5604ae0a1855a8203032c00480bd044a01844a584551fb1038e0658009017a0894030894b08b23f6202ac5630335007e019806100be007c00480cb017a08947b0401f81be229c00f8033842a077200fc009019602f4031805f003e08947b4401f915a1a24350881d0e2a05cc0ba80330012032c05e85e5003e08944a580090002017c7b7845908aa3dac7b383b30a7e14ac2ad401f8066047445686a110261a0c00b81b51296002400080cb017a017c28a82251b7a3dbc22c84551ed614a403884ed0dc21b448a081010255005e456894b02a207744398211070a154406580bd0012087c06f8001002e007c344878b0d42205440e881f0e3e1f443be91c31ac616a41d584a901d20b340f6805524a5007e43381211299005e4a5815103ba21cc10883850012007c00b8551028e14ac06580bd043e0004031806100be01747878e111e423c9c0a987691ac616a425880e302b20a2c36384250f161a34131415984220e1434486a1254a205440c871f0b1d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9418b8f8f0f0239bc9558ff6837700041c18ebf062e06ec5cd8b9909e2087c5b88e451c8e0a6c0d1879b014e037c259421f9d7e2e64278868d007621120b8c559081a138c0b881dd00aa3afc0ba86ff196905c66748ce719be05c465b42099d9a16343e741ed9e2e1a820f5c317052a239c581837b1c920cb20f1c00f19ce337c5548cb703a308441c28416837f003c18b81bb173e0e0c785861e837702ac7c78295180e473406f8eb282e3133c4288b2c82d71a5c19240f9831a098202ac1bb00aa3ee40df81d102e233c4666800f06fa33843e9880b0d621f343d7875301f216042ca8cd124ca16946b191e9220208042618ab1023a0f4c0ec910723de024c6778b9f0502476207ccce103c6300c07c8b9f0d32003c0b5837d07121b0c31a87fc81f333340f18c030d320df4007880f0fbe459440587af03d633442848f4f04c215dc677818d08c216bc30d86350d860e241b686710a32146c1e980f883d7003c666880b0f5e13bc8f49101023a0f4c0f58ab11dee4a3c50941eba3de1c4c1008df881f304740078389073a03e46d08ab081f3000405591ef0e2639bc07c81d683c70df4007880f22ca0c3c2ae90bf031a09fc130857917723344276853519dd05c60b881ba83bb32fc678810119c2133c1a841d183763ee400781d1199a0df493041d1837e06ec007837d03a233c433986ee83a306ec1be80551f72003c40587af03ba32fc0808ce106b63d542308a1d19a106fe0e881bb98ae317462f8c511f72003c0dd81bf17c6078c78e926083c7315400784e513ee3e643539261102a20741c189a30fa22e040e1c3d30efe16a20dfcc51001e1a34350881518aa494c4d1920d1e3a0f4c5c0871309860e941b741bb98ae317c6288175189d06a61c483a6832f02ac73781d708c2395a0bfc5c11a9905762c1817f249a449c3d581bb02b905fe0df81c31da504261c58da080ab01547dc810918a1056e0c08ccc821306a4666405582b6015466e819717f20df418a800f0ebe0cb202acfb9021201540ad81e306fa33bc00786b10ed607ac0bf8c0283d70c3c1c590bf0aba08ec13f8193173e2ac40f2c0ab0589078e0ad837d03bb3ee40c040678dae019c32b41d186fa0706007819f19d1056e0848fb902b501560848fb902b6015466e81a986fa06020cbc37d024b003c92a40559f72042402a8124832b003c0cf4181801e498202ac00f02b601541be817f904e1ecc926811d007d03ee3898e6f00a603ec43c415185fa2cca02ac4f1001e05441be86b10ed6015400790bf04fe49541b98cea80ab003c358876b17fa300c34a85c11f76191c316846104fe01542c086c30712494c333836a82a313c400785ad02a20c3c348837d21b9054600781511805056e0078c5318be13c49308f1d07062e04055879b18a9049666a8c5706fa05fc5fd815b19c600047dd846d08c2191c2e0862d0d3213c4007812500aa187c700818d0326160408e83d315521b0c1cf92051d3e074a0adcc5706fa056c674417f99ce33a4007830f0d1a0e2c9058b9d0d420df440a881f0ec61df41b6836b0752064c13f82ed25022aa2084c109197e313c0b8c00f06fa067a084c1091f72003c0b88cc118a224746648ccb12323314666846502fe331c34a846506fa203c57d85b312761eec8b283d707ca0a1414186350c7206040ca841b0ad619c42c08fa306d906560ca8197228d060626882ff23a905fe39a8cca82e33ee4084817102fe3ee4007837d101a202c3ec881707c24a447bd91e319dd05fe6728ce719aa1194278800f06fa106c406880b104e06340c987a10f5e1f445548cdf249a3ab48e2811d0402024c0e8417198b6315c629815989e21f6a095d2010d0104260b88108824b191c2e0880f0f7646dc230862a821304ac0ac810902b204941f0800f02fe335c278837d1b6505fe007815282e3184c0b841759bfe497a0b8ca1502db43a47dd4109999a0424663415b8d12056a0accc5702b231420b5c00f2415056e007925282b3317c4d08c5882a70df470f41518d123ef2095ccbf189e042465c412598ae33a467181098d12003c7de40fd87c21c2a067c32305360dda065d27b068d01c61088070801f1aa400780cf19921aa46778483019500ee08e898e801f03f42dd803b0196049434a86471192262c00785950ade43cc340831d0211049607e81118b76042e30885da8203333426d8ce881fb00ec07e8595019e156207ec0cf007603f4007c6950c8e003c36140fd8c1a15642b08697251a05ec6f840e380021444758802e819f033c4c780ca819f033c09e855e81bf00043b740cf827a00ec0658f51000209840d485950356479c34b924f0a060c5c1b192ab251a00bc08582391c89003e06780cb062e00ec35a800f0b821a0428485030ab1003e07180cf01960e6c1cc838904e218441ba861101960c5c33086af01fa1a846f8881f06c20cb43be817f07520bb413c800f01be2cc207ec6110cc23de46ec8b2d17f6095c67140e3819e032c1cd839901c619d434a86bd04e233ac6018cf11666475c12b82fd060a3752071c0cf01960c5c1cc8389007619b433086af180633c459982fd07521ddc3ae833d049e095c67586470b820364340873b0c26142448240df85f22bba067c6a919da33bc3548389165e198435782fd1c2501767c7806080771aac66d80df0d56) (ReplayFast.packedGroup 6 0x30646058e05187511b6344846c89770e141c18a6e896f050c1dc832b096710041f881ec86c70d8c28487271c6912c6194832f027e07b2253c38306fa2dba24dc2110db1099618c826489271a6c7b64255861e095223dc21122e511b6345868d184511ae1fc83190645119e4c790f908b704f41b0445386fa0e0c5c944498912049a213c6ad0d5232b20e0c30f038110961c0837f1499108e1be83831719106e1408e2c88271ab43548b9087cb0fdc2ec43d7858a0b0407780ae877b192423d43b7a44e0eda18ec69907323914913831c821f043c0a3421d843a07621cac5bd07290ede13682dd05810e9e06080d509cd0e6e19181e2872f057c1ae43958b7e0c8a1a7c2dd069d0dee888810e86f30e0c1c28a6c86ef160c1c2926486031ab4180436b8a02153a0f0c1e1097607fa1b1c5090b2d06b64cf81ad03c107fe2818154824b0494340416182c207fa1afc38515210d66281868086af0e0c5c54027803a009a191c14506450d561c28a6086a319ec2a685fe868700dc0ec43358cf617f42a743258862180a0d8c10d03610abe35682ae864704cc017431d863a0de4089835c86031aa465142ff8422082216fc3851de10b2e2858252858704340a342b787a6004a157c37f1c2d0a7e23c862a83830a040e0429584720a8a145c211012a1c3a142c58309ee445212ac2810d9105460c984f702a1070623284f703261ea42b641a98326251a0cac4652445054624d924a81bb064c06e40558a02094a026c055001e01341c281510aa606546788469199d065602a81510aa601340e083850d0a003c93088270fa620346708cd10fa21dd410884170bea499410183b11d9a32fc2c08b9f05da194c12a8cdc82a301340e08151035233c41c2819483530e14342800f24c21f4c3588a1319c21dd410585f50762194c0d4404d82a201540268283827a263a026c04d15620704353881d0fa220543ea8aaf10f6054402a8aa70abe0d0c7568501154216a418b8f4d098622142d585cf07a61fdc24c825301be11845558735155909de34a81050d0107060268aa9070a070212ac503115209546774151809a3c740e08283009a07043428277032a33c4670815114550a0e342800f24c2317a13bc685001e4984558416b8b2a05aa138c6950c8e1b0a0fcc59d01ad017e02f81d683e7069c4b38599120e13120d0c143178905067f78712809b013474b8054822f0e2c10a92bd1fb5013602a925700aa050c02681170cfe04641958eed03e5045e02a8143009a1604007852908d607e40a08685022e13941388c5f19e23384601838b24d232fc0d0920b173d09c602a814309ca14a41e986a7001620543b191db065e3bb4309818d09122ff42ae8c58822f050c08b91da828301340fc80550286160462b8ce919ce337c3538815103a1d8c3e88467196e05040bc81ed065609c42728eed17f606342ae427199be16046d78a0c83f307e41be8c5e83f309c402a81430a5211ac1e9800f0d4e20543ea800b065a173c18a86630c2612247de8c58822f07cc2af81f9022d09c61be8c56845f191c1504225815622da0d0d1ef015608043d3818d0ec101ee1408f00809b01540a1827100aa3d5c02a804d0cfe476a026c0550506050c29491db06320c6c03d8ed1097a01341178277017e489203dc22503424ab403d41a18d860b8417382c080f7015411282830c26050c29486c30aa601ec061864906123d0c160407b843a074c04f818d01ae0c2403d81a1110e2cac5998b29128e2c9a141c14311bd089602a8225028609c627288de844b01540a1827107420b9416f8225050619fc2838eed06550a0e0a182710a520b048ed8319063609dc0268279897a3b4213bc143045e087c74e91e70365089602a814304e20e840608e77044a141c0ec85290cee479c3fb8bbc84e307dc746426580360cb2000c0012029098e00085108237000408d425f800212ca12dc0011f1509660008888820b0004082425380020d8a127c0011f35093600082b68493000437b4241800212da117c0010e4108a6000879e843b000410e42278002276210fc001176907b6000897483d7000449c41e38002236a093c001024d07760008e3c838b00043d2415b800249fa013c001004d035e00080d6805f000401741258002430a07dc001219901567dc812500aa2a8c1c2815a80ab015466280fb184e015207dcccb199a330c50482150d4e205440e881f0faa1f443be8ead040632cc5cb80ab01f63e5466440fba5220f4c07d41bf8422080a0ddc2fd03570e140c0c20b076105c62e38f30824b07740b8855900aa3ee40928cf119c2003c55883851de21dd435882110d2e17d49328581030206a61088385001e0c5c1018b9f05860a5413f828d19dd060631a865303521b0a092c1710ab201540078181155e0e140928c010732391c1ab818d142204840e241819f7206040b8855900aa0e140d581bf14f106ae0008171070a432c40d868d00aa0c5c43d81bb14c607742ac81eb155a07b403384ed09e218d431b8aa5155616540d58261236a0d8c90d80a90589077667481711552156402a8fb9001e3efc40b90cb17f606fe1cc83570ac106ee7dc817103c6138c20681dd030205d41c28aa082e305c475385590376015475f8cdd09e21a5c7dc81bf043d06ee0b88ea70ab23ee4007926100aa3afc34b81bb043f)) (q (ReplayFast.packedGroup 6 0xfb424285150ba9041e1b080eb0d1a1a8440f877d103a1c5440d86d7102a1fac3ea86a9246e4a448e4823f048a43e4083814905fa21440d586570c7618e492a837d0496237c25f8a9507b2047426c814b02e5041e1b0868d0d4220543ea923721f24a441e980eb103e1df440987b50d52052417e81070dc212fc1d841078a7e041c2a8804c8293432492a40eb844226c47fc86130c1e117422c845508a2178c7278ff51fe23fcc2a591970881015e34686a110361f94354836100ae22f40a480eb1482106c5198a21029e21444df925309a602ac2618a3d06fa0134247849f0e261a544ff84ed07820ff460381dc81d71a3435088150fd61aa427f80eb0d7e111c92a40eb8d1a1a8440f877d0dea0bf442880eb13fa133c4fc41498d52494c1be84ff1389015e37785610dde1bb434686a110261d6440a87eb0faa1aa41b08683087e0fbc012841b0b5e48dc94891c9029208fc12283d30c2e237c33f830d0cfa047402b85a1100e1b7c24283e9182612c421583d108c211bc8dc85cd171207841b282fd02990fbe37786ed0d1a1a841b08543029e304c37d885109861c4c1f784b08df702ac40e87d11a7635f424782151b5e13c445f85811ad60174652414f8d1a1a8440f877d0d520d840a782fd10a203ac37d86ff89fe31a237dc4cf09fe32622ffccf5099e34ba0a7c68d0d4220743e88715102a1eb44ca8d7d033e0df4652814f1789150e34686a1103a1f44409881b0fca20543f587ad0d521a0c35f84ff11be047437a82fd10a226fc37d80a10c92493492985ff06fa31ac2a18c648df71a0c13e86f798c2133c63b46f5833e1bce1be85e5014231ba377c36111791bb635486ed004a1aec92a46ed8d1a1bb45ab8215117e13fc58e46ed8d4220543f586a90d7e13fc929837d0dcf2c540508b1285d30ba436146e587f207b235dc37d07062bb220dc68d0d42207c3be88150ec600942c386bb08362e3458e8a2d19311b8e389821f10411b86865881f0efa204c3ac868d071622fc2f383a904e626c22d0c6a90b42495236fc68d0d521b5405086c524a91b56354817724a905060a080528da31a34350881f0efa00943688a47195a361c10a88be8da3186c346925b172228045d18c9c8d9f4444442437b86f6051a0e1c1c319451b2e35492548d93133424846c789a63d72362c37d07062e0a2ead0cb103a1f4440a92550baa15e47568570829f04740a746c188c2287220dc41b07164a9c5e746bb93ba38644ff41f98b3e07e2159c31700ba1aec1594227a4b2176c33e82268d7f16bc70783d30c411af6906819f06fa2e1a35aceaf158d17ae1c2838314cd089e77c8226895b12b42f546af870a0df453b441f870a0e0c52f4395925e38ac1ca841e8d3b263c636469b842a2b52336c7f704b2177c33e8f4c873749646938d230bc2102c1cd45bd90c219b22d1c67f0b450cd633a833486a31a6c1a8411786fa045a1f2c37d1cbd0176935805c80231a2400841c587ca07120f5c1eb002514163058e50896f495c25b44938c16124a1e1c3c3201d0f962de83e4831f1a0c69a41798a0a05e2042c085031d13e635684f88cef1a147cb45338d5a14ca2b4c6910ad119ce1be8f8c859f0b3c373428d8d520a3213ac37d04e917e634285f884b3496412c462183ca1884737466d937a08545674667950208544da4659809e46721afc37d06bd111e1c1837d13a505de1c1837d1709041e329838506fa12fc54a8a770d4e1a3440e8e0f0e2a1f441e985a9088e041c08e81768ca70e141be89b68c9316bc32441c386fa32742f48a0102ea268c10a81c318d917fe1be87d5191227ec6398c85252208546ff83d30b521dfc631453f870a0df454a8a77152226dc77984bf1e2614fc7b941eba4ae07aa2d0c3550bfe383c1e980130b5e1a844098759102a129c357868307060df42d08b870c9313bc30fc8a51e29186e1c1837d172118161c1838514c918061c1838514e117fe345868d06fa2fa22fec5250142092a2fac37d18d917a61be8c7c8bcb0df463f45d79c1e0df42eb45d9870a0df454d4525870a0df4546447d870a2aca0f0c19f00663aea069c1ff08fa034c8f081e0882b3ce40cf4401878a013c20a43f181a606b2092c6950249049e20083f10fee12cc0f18525024d103e34083c50a4a103a2ebc3df07ba31822eacd3b05be2b722e6cd73185e325420d8bca824b041409245bf8afe142412941dd943e07722dbc67f02f2168e18c8323080e07b22d0cb85175e3fa44ea45438d2a10cc28485428b3b1ab435484131b6e2a6c04a8c6c884b1094527838715d916661c28ac6832f0f4c0cb4061a5a225b410080a50b4e1604030459786fa0e1454b414f948234ec0a7924d1d7e35aa2c6cda50d01162e0128452829f08542d381730b02053c02e8d1f249a35222c3c025084515e61c28ab68ae30e14567456f8b8610b41f7850f1e11000634a8000850f124c1438e508abb1a542ae43c989e2399a07dc02d079203ea15cc3891e8a0ae22b5c68d16091596244842d03d9135e26b86808abb193c30045438b2a2efc8f2453f823a267a29dc2111d5914e62198d230b721b2c249453786fa134229ac6891875144609c898e89f713ec52c450787060df45c744fb812a2cda0decec51daa06f47d344f38d5a1aa459044d189a2494a26dc46d24a51346332868d0d12) (ReplayFast.packedGroup 6 0xd7c0d5c1ab22010b4e34686a1102a1eb43548511131e0474096825907a6147c365838508fa2afc52982b70d690ace3549255056600941be83830d8a1aec5c5858b056f133c42842b3800e04d40758057051301f42ac40eb80ae1aa434680eb04a20a242cb925485131aa42fe925284a30204003418383060ca2115cf190de22aca075c0eb0d95081e8e486a523720b4c11540eb89fe0df402b868d01d632646348219194903ae1be86f301d631dc0bcc0a118cd03ae1be86a110262054354868303861bdc267864918c5015e003868d00ae07ac3f3813d0292119c1aa4057800e04f402b85570d961a341c280eb159e2aa41038adc80af001c09e925700ae05e42d191da80e7495c09e81790b4601cc8b640578d96001c3468557027a015c00b83d30d422054026837d0f3a22f427f84bd194a31a404986c8848b03047a5419d833a470210cc4cf038501461fe8050840f134c0e1c3a51bf506ee92c92c906520fcc20181ec835747a40d0c3d3023a1b720cdc511131e04740a5c12d0a3e0f4c12c4149a4b219b41968c15081607b2075ce0f07a6005a040c98f030643e203ed2591ebe0cb433e831902b6177a037c0ab0f3501ae2d1832a80af0adc707404387fe19b2003c043000e2c2c4f886a7103e1df402b8b7b22e6085461a40578086001c02b8bf306fa201202bc043000e27c458586a7103e1df402b8a8503560bf462440578086001c35388150f5a0d845e281a1023a306c92682b31859001e02183610d1a1a8440f877d00ae273400389df17420e2c87c8a00800f010c02b89cd06c2001c27e8a01082222fa003c2a710d61a34350881f0efa204c3ac88150f7a1d8c0da90f914020df4187838b044622fc2f38e2d000e0cfc1d481db04a209fc144810305da0bec3a4874b2502021c386871b0e5a28640ab819b0432118c85e405780ae1a34350881f0efa010c27e806b0bb201bc1c5867307520bf4572406f953606ec656406b964219cc52c405780ae010c368405d9742275c1d440578d1a1a8440f877d102a1eb43b1804306c2015c03288df259243e4164811d07a6016628f8c7c80af010c03e86ef00b20174055868d00ae2d6c6bd868d0156015c34686a1103e1df440a87d51306361c4bf82fd10a21e2c1d48fc3098612ac1c887130dfa0f4c3b88dad0c8901763468b431a820bf43c582151a65016634686a1103e1df440b868300ba2d846c8805905fa35a492a806f0751017634686a1102a01740358dff1a320bf43c582151a1901ae34686a1102e01aa03ec68d0d420d8445e836100860df440e87d1102a43e40e1406f871214bc180406b8d0634cc02c8215254e34ac45f83890a5e31f202ecb431bfe2cda02bd2530cd61e6a021c6a90086015c02e8bab13a10176021805713861aa41b089f300ba3abc4da405d85fa00344f7885100ba27b45e389eb09a6279202ec6a7102a1fac3ea85af25220f4c45e862113d237fc4f340578086015c03586a7103e1df402e806f05ea45cc0d5866680df297c0dd8b7c80d7015c02186a906c20174182806f175622cc5be84b105fa3ed4006801d16f2182c5b8807d00d63a02037c05d0d5222f45d583050d4e207c3be881b0dae20543ea88b116fa2ddc5b982fd1f6a009494892930cae00343098451094e18ec037907280bb1a9c40f877d161a2bac1018215160d015e02b804306c2077402dd0f90d5d015e1b0805700ca052202bc04306c21bbc353881d0fa220543d686a900ae305c619819f1b5e0df42c08bef00ba2f147db8c2a80af1a9c40a87eb0faa1aa42d7929107a643e4310819f06fa2f9c6ff8be480871aa4341868d0d42205c021805701d63efc354920d1365015e021805706c2081c0758365060a1a34350881f0efa206c36b87e50d52091417e89bf1f6a195c0a5863b0102016a1b2c361060a1a34350881f0efa206c36b87e5102a1d8c3548221048a0bf44df8fb50356195c0a58fe10c76016c10a85b90c1629ac2af8e191c3a0c5c25f42458d1a1a8440f877d1362080c7578a4c846b16e470e4213930e470c4474207808603ac3fa81dd8d52067a075c04300ae0d84075817391be1964964414f84161a6a075d25911be01a6964846b0651010e02b80eb00d2010c3468025088e1f9a021c68d0d42206c3f28361029e26fc428806502e6077402184cf09a6281c42c81e1a5920fdc258417389861e540b981070ab5077651a84d3141d05ce51a84cf142d053e34686a110361b5c35489cb029e196c1d29252829f130c26784d313921e544e340818c161582034c0eb0d1a1a8440a876306c201a44f08e19004a280a034c68d0d42207c3be88150ec643e41648a0280b71844040843f08ba114422a8e8120e641c4034805a82970e4c10383ae81d703ac02b868d0d42207c3be881b0dae1f941b0814b060a05cc0ee82fd137e3ed432b86350c7615842ad84510a0a10fc22a814f20e60204838806f842601bc1d841dd81d6015c0a580250d1a1aec3f341738b161b2a0a7c0250a0e15843058493050e08d430b414b86c2052692c92c909620fcc2b0403580a600d40f241078c1614e2075c05706c201961dc925707f212c202bc6a906c2015c03290f90ca64952032c36100ae03ac11086a9020e16f47fc86130c1e117422c845108aa10fc2f18e4f1fea3fcc7f8806508820ecc3c4878507d6))) (q (q (ReplayFast.packedGroup 6 0x3c09386830fd205040408c6c82830034030868d0d42205440b8007001e049c1c292550cd21a0c3f487d504a231f47bd8ca2824f1f5455d8adb158a0f840938677023a263c2ec400f82820b4c09e868d0d422054341800f0fd21a72007c385027a1a34350881d0fa220543ea881724aa065c4cf855707a6003c0f94197931e3ce20a0c2831536176492e400f842223ac00741278faa1eb42e7866f0a390186006868d000e1a8440a8763026a018405581d7031a088c0d0807323de080440e87d1102a049c0a0898f194632742d487831345049e8f782010156075c40e87d1024e065c4be8c89007232720cbc1a1015620543de87d5102e069c0e184f1032e07ca0d3cd610072352a093cd211a663b3409341418aa6263c63e412798fa069c695406180c2001c0938553001a1a343508815026a207c3be87ad0ec605041f6819b0592036c6494141840e05049294061801a018400381270aa633dc688868d0d42205494485551975018600381270aa6003434686a1102a04d43ea881700c235ec69983e103e5081e35682071d7501860938007001a1a343508135103a1f4410b80a1132201840cf82191b21085e2a9868d026a263c10b42079d7e31f2093c127040e0034003868d0d42207c3be88150f5a1d8c0cd81ab05923222103c127001a081c67e868d0d4220543d691e9007617d492d8c6c840f049c34686a1103a1f4440a87ad001a081c05089911aa647a408e80611b22086423442079a9e3d546bd4061860201845174127801a001c09382d31a6633dc6a084cf10a22d0a093c68d0d4220743e8800d000e049c4a88d331a4204d41038061042f31f42f4925a840f3aec2348141931e17a2093c00d000e04dc92b801707a605046868d111a322cdc0058d1510a2049c10b4141800e04dc00b83d30d1a1a8440a87d5102e00340a081f39af619dc196837d062e32720a0c007026e00343468207000e04dc350881524a605040f9420786fa08644c78cac83e70c040f98a2e828313ac091c5570099015e0a089a2807313bc247400d86ae001c02b8039040e048c006425386aa494a006c5530d1a1a8440a86a907d2094c16f869f001a37ec9298383097629ac39984d314c5094e34686a904a50d5e01c820702460eba103c6a924aa048c0038057040e154c1f4835706f1094e3fa9252840f001c02b868d024600942a986a90daa495435088150fd61f54341837d0706108c45a8e0f246e094c1f383d909e213d45c486c1040d048e34686a1102a1eb401c8057000e048c2a983ef034208f41d243ef824600e4143c007026a0682091c057000e0fbc12885530d52048c92a868d050e165a091c6a90496495204dc12301350fbe01c80570d1a1a8440a8763000e08ac0558c27026a075c0c68223194a326458e885109a60d920c1d259027204b412c83f703da060a1f4c6a90bd649521d2c14b04961f9a0d0c32d034219f48c3414b823a04e40a541a1a4b20cb412d867d0c4d036e92681a101b50d5e34682879e320d92129c5af0d52201c1868f1484571a8440a87eb0d7d085e269804c82830f4c0a041c389e201ba0ccc60b050d03ae1be8356812f0e2c6ce85e680731aa43468039074a00e4354802524aa1a341be83830d8a2e2c10c84528073432c40f877d102a1eb43b186a90d1a001c07580390592494c1698385012e066429283eb08f90666169821921920fac2cc4097957e0fac54a40398d521a3492980eb00ae432c4098759102a1a34003838507de025c28880390d1a025c18b8a1f0a5605a42bc887f14a211f47079217047e3c541f383d909da19c427a832d0d9a04b412b8253157100e634682a7219620743e888150f5a1e743ea81690aaa0e140cc857103322b0455484cb11d60f6c24882170072147a0ccc22b01422a8a04bc5fd0b2d00e628c8039012e13d441640eb80ae432c40f877d102a1eb43b1868d000e154c09a80eb07da01f419682c909fe19f42ef83d3082a066406d8c53192a32340e184cd18c906662f286f7038631da075c6a924aa001c02b8553219620543de87ad0d1a05a41be83e90dfe06641be81b501fe03ac75f8d5d169e0adc6b540eb86fa03ac0f3c219193106665a08d3b0bfe214207fc4f1249a036c76584650ace010407f81e703310fbe2a9800687db04d4196867d0bbe0c6403e87f124b2154c50e83c1239643c41a143e9800e154c27f85d706cb155402642d3827a0522123c193044503ae3798ca480af015c00380eb05a60fa41b2824706aa1b2a123c00700ae03ac16983e906ca1a34354824724a50fae50f898f023a04e4096851f04521ca2123c68d0d4220543d68385070617ac1238a6886cb1a3435088150f5a08f41b287e6847b496418b8511131e04b412c822907ee00bc14882c1058a08f4077843c87d31aa4346808107d2165c92943e98d1a1a8440988150d521a0c92a824b0c920d7a000c5b900010ece30b867d06360c642ef83f7081200ba169c00705a603ac15983af8d1a1aa492980250d1a1a8440d87e506fa0e0c35d8b8b0b1621444df84d3171e1ccc5c042d3800e015c07582b30d1a1aa492980250d1a1a8440988150d521a0c0bb85870c921af2159c135006a47ba075c00700ae03ac15982d30d1a1aa41d2d253070a0e0c3028a6b149a0adc53942d38d1a1a8440a87ad0d520b4c92983658496) (ReplayFast.packedGroup 6 0x153a165c6850a650ae675380de8563110c7ce8a9e84e713046c540b784e602da157c131027e0c9c1148680850f15044ad91e685071074015848084e7149c703425185ba4ab205cc0b916d508f60a28054845b4024222900482fb3a9471d8e251c1a39740be91ae81eb1704115401f803e03d2115c707059600ba10cc5c11c39085e24c91dd016d081e0f98ebd215642347ac8fa50e82418a0eec42509e607720f9c1f30996134c59c41f396ba133459a41dd855a067c57e406ba4ae01ac1dc40cf819e00920edccf1197e133c670417d9c760cdc73c40e982fa02441e080e883af08cc175898a81d307b407441c7a1e617dc46441c385ce0a720dec62d0c5e024406f41ab84ae06f20d3c04f021d0676498891711f222e443d890b124d066e015801d028d065e08e83270b19064631b86568297138c0a581c482fb013c197408189a602020abcb4b08422da2035c52707ea01aa0a5c0bb019213a20a0d295065d04de7398418824f19f41e840e986460caa05ccb3b08ca2d5204dc2811775002656f8ca7188200246b640819e6a196a039c5b10c6e15a2037c6ad07023f1202dccf91f2501662d68a8e80af1cd424386370959003602981e505b63d0a003c00d00b200e45428007186a084402b805b072a306c3538815103e1eb43be806f1ba62dea037c14b0341016e006805b00b2001c01c8a85070a30f4353819f102a1ab4330808117e5016e0068059186a001c01c8a850422015c61e805b183612141538211070a23a447686a7254a205440e881f07121c7c3e8877d0b52169c1d882cd01d20ac4375806f031a0ce47398bf280b730d42a98c250aae1a2c5ff86a1103a1f442d484d31891015e006805900722a1461a8211181a1a9c40e87d11d5a312201cc00d00b200e405c8025100a2fca01cc03900b2003402d8287181900e60068059000e00e461285531836016c6068c49187a015c5bd80b91d92090c58540578d4e205440d86d700ad00e60068059186a1a2c350881700b63034003868300e600e40128bf30d5a02e44054039815604dc01c4073801a016461a868b0d42205402d8c0d000e30f40398b7b004a0abc5f94073815601cc01cc0391835016e0068059189230d42678de480b30034003805900b6026c05c81dc81371aa40d08135047a1abc0cf406f8422163c04d81c680b7077402c800d000e02e4093805b070a0df454084ff17d9016e0a0806f0d5e0c5c754805a80df04d403781c30cca08ac615837d12fa2fba0a0c38506fa29f427f8be6817302e420f4127800e01640398126826f101409b8e6f0e2630544cf8e7080b3077435388150f5a050402c800d000e055c20f86af03360e1453e4157902a1eb40a08059001a001c05c84ff06fa2f9c06d81ab17d60fb45f4414183ba0164006800702820b4c20f4141801a001c09b814901710166354819f00b200340a0838514f62a0c0ba8a7c82830164093c00d08ce1aba02cc05903b902e601284a680b300341be805909fe01765f38bef02ea2f9202cc007001a04d42a9801707a61a9c40a87d5252230846198c09187e1a2c10c403b87160172007c2571ba90036007800d0172180402c80070076049c1ca868d0d4220543d6814107d634ca0a0c3950d1a1a8440f877d102a1eb41f58ac5176e11ec5a1403b801e003405c86010076049e92a868d0d42207c3be86ad08262a6c64e821122e62c8201dc68d001a1a8440f877d102a1d3c00780b90c024954233812700762b4c5ad8d0d17420bd404a82b880771a34350881f0efa205438f803b028200cc5624141842245cc27d81c8824f1a34350881d0fa22f445388ba904223ab45ee40b9801e0034012861b00b202e451383b281731a34350881b0dae495401286ad082632746368cad00c3133c86040598d1a1a8440f877d001e0034003806100b22b6c5ea8d7b042245cc5b0405981720162081c2111011016630080588173180434686a1102a020670582830172090c0408b42817302045db40618d1a1a8440f877d102a1d8c007800d000e04d4012806119462f541c5822312c24842030c00d001e009430d80598d1a1a8440a8e0b24a61ab420982431641003e006868d000e003c03082d3034208f408e812d027209641e986a1102a207c3b187ad0efa0b2402c406180c20a9c006800702d209442ec812702061a34350881f0efa204c3ac88150f5a1d8c05c8d33193a0c3c1c58223217e179c19f83ab03b6064411681b70e9247a426f40b98d1a1a8440f877d103a1f4440a87ad0e3e08448e183b10c820e4c1c8838b194631f448485a9106603a415884a90dd602e438d87c5028216443558606828308442d4817d23d23b34245811f0339040e2ec868d0d42204c3ac88150ec62a6c356830f0716088c85f85e708d20cfc0ed8103045a1dcc0ab41278d1a1a8440f877d102a1d8c09e8557009a049c0a082c91939050634686a1103a1f4410888bf0b52134c65641278bb21a34350881f0efa204c3ac8adb1536296400b838b0bce0f4c1d48273242902062419252801f0184006868d000e1a8440a881f0ec61eb43be800f024e0b240408cf707d631b2040c007001a018434686a1102a1d8c40f877d059205041c292550d1a1a8440a8763103e1df4164881d0fa2020464e82111d5a109a0a0c0811535049e00680610d1a1a8440a8817000e)) (q (ReplayFast.packedGroup 6 0xf6e64f838b186d062e342818a82030f6c0804273809a103430684e304e60f6c1fb90b9216516861f08c1084e71034271860d07b637cc85990b907ea2ba41398d1c859719a4165459999562b8c6ab8d71188e345c0e08bda8b2332641088a968b1f32ac6458c71194e197c64045699aae34fc7aa8d168acf32ac5718d711d72311a195c32b1a391296653838b1881121e1aa8d131b26329c56f8d6d07e2064c23284a48823364c6538c411dae2f5a1f8c4111b250fbe2ab850307e2267a0ffcd13194e2b7c6208d7f1ada2f5c04a83ee81a7034c6d381fe8517088429b811d06aa02cc243828a832b05441aa82211e7211740ca8685101e15a42b387df0e1e025468e8d1718e23a5468d448788ce0d5424384fc8a8329ec1c58a8c887f13ec6cf880e85971aac356866b0722319421f8c748417224c4388913133a25cc10582ca877b06f41de863082b331c46578c9702b23202031cd13148631046bf8ca71b2a133c1c5821506fa018a28eca1b148a289450283e102a5143668e83f71a8a1a8c6bb448d9ada329c69e84f10a810b7e27d84090d0a0b7a204c4fb09d61f4c22e8e4083030ebc27d82df0d0a1f4c28e84eb0eea06021d4c5010aa2123219fc50d0d9d07de0fb821507523612101c3fd1052080c65e41f7867e29120aac5090b2a09840aa91e103ee188c8da43078176031c18384088b1b307c6928c81022e34da2c3c30f0ed617e22bccc4d17c232c470c8d9a8ae3267c259855e8ad311745658ad7108e2b322b3cbc3179a211c5e9446996fe11a45e9454b8d5a36822a1cd0f18e2304408b8cfe8517278c50d89c1051628ea243c6850406385c105875b15122b2c7f48a9e88af366c68e8c4d1ab62f845748d77038232c216fc5bd0a65016673a818f05be01642d7837d0fa6202c40783f90ff21ebc3ef8f2f08ae121c67d454186fa3f1202cccab18e20164640453fa4b208a20cacd131ada35546c981951afd0fe670f83f88a731a14358880d0ed61f64202928b1f5616bc6cb45378d5a1aa465740e597be3ba40728bd2839b11740e645359b36389c6ca45339ada2b7c6538f1b188113ae51d89c109d63682297c28104e914ae5028a4b13c627d47518a488813031c064889310e223544d589af0ca218620e4c4fb0d621c9428e81c908ba102228eca9f08862a2228ac6750d6618aa288cca1071630e227dc38506fa2a7a212c4fb241610944144505899e0cea27fd24507063ba227eccb1149631346ad81171b150a7614e910b01a20354325901289f7080c22e84ea89eb1ac43a9876b23b22e5485f8b7e84071ac4414877d04062e541c58b7e88cf119c6bf4299997a0a62275ca05071627d2212c42513c512765748cbd1d8d0af615e8629093912661ee86310c5a00741de40ad907e012c07880ad0932030c3ab44e988163a1a26fc04b028d1316341882724a61c8c3d986650d12131214fc1bd011e037c14f802e87670ecc19144d38f92203a223d24f088d132e26584230722067a265c4cb0cc61984344850707d5132e3509229102a1f5421191eb0a0d131628d8ac31a5231ec77a8d3088d71984356846b1949130e2638372897f12ec1aa819e89771aac35684ad0e223242231c22308c642fa256c6ad0d560e1c5c48a93037e3232254c6ab0d5a19841c884a798ea028463240718d561ab41c38b8918ca2a4c64684cf00e1128e1c58c32893f494c92a868917e1124664c8d63152d120e280832702660514241448f8aa205aa245c53524a5120e06f888489031aac335851b18e911f6356853688e30c3c2d68f3a88d731bc0508c7e88d32e544f181171785119e5218c41194e045c6aa446384fe06345dc445d8416085456b44599dbe389222bd24d0a3e0f84684444781be0d62164cc810592307a222c1931add110e1be84418fa61ac43ba876b059110fe1f0873d1ef5000e0018bda839b080c17c81cc87070e0c3fe443d86fa320221cc37d195d109e6a18bbb1902386460f4425841629d220fd0e5029a0e1454f441da416365220dc2f91e0110665218d3d1ada329c6fe8ade874b092c1d285968813084451d43f187e210e21fec3830811062e406818b07f9104e6d3802e8817102c3724411994e0a045eb43f19c72342c1f884c4880b101463841b3817e06ca204c37d172910166088bad1c32346a1fec50707f3389c6cb409b9a86026c64041278cfe049a1fbc37d19610de676e8c12802b171c00a8378830b01140c281d887eb34dc6a284cf19f50fbe0c9871c87bf3a94855844521510f7643182c087b70f741ed8d3c838718c40e1862a87b70f6c1ef8d1287bb0f741ef8cfa83b742e40ed43ed868e087c75543a582ea149218bc31703da00541d243eb8d0a24f21f4c02b08f212e21e0d23723d6365a0a8ca49138228a45188a051486286c0a889e2877338247e243b388f207fa004c0091a790ebe35586ad192d0ea68f58d7e874b19f41bc81ec87231aac3568c8e870f1aac3568c94853335146268ae91aee0a64658437988e218c21abcd4701bd0b7e16f8d1a867f47ac52143399a7649346b5400395c6291469f8d71070e000a19bcd1d1b2a366402c8d4486570f846a240798da601e422b84a286030cd4115416f9d363fe40b78f9085d7133c8ea420d95d235146bb8cb1149608346c542df9a86365c02c8d9285bb13bc3ed42cd88a2) (ReplayFast.packedGroup 6 0x123464a433d88da1a8440a88130ec61d6419e838304463c140c98ad087073c146af433d991a2a5417fc6ab070a181a145c28b064e2c6458b82ff149d0c9e356837d0c0d0a2e3418b4d16362d1c5ac91310d5613dc23841c3803e062c0d4c46d0b2e06a40e1828b064e0c3c2c8864085170a2c61943278b2e0c9c35088130eb20cf412b864315b10c9e6bc80111931070e23681bd03860a2e5418c2b05fe30820e1c6a110261d640e1828b0716321a145c81d0fa2160c1c584908387359c7828c8e83532d3c52b8b1d169206a45ab418b85a60d84329832880e301c4614868f188d01c634886931aad01865bf8bdb0d2218ba00fc63b0cfe19e474c8061003e01c40038319054619fc0c587911a72168c19d418b800e09d4342860f0a6e0d542f18567073e176441382430f862c945a5897714b901c600f835500c218ec18c867d0cf200540e1809108e6168c14e862d031e18d425f83af0b0e0e0c2b3401f803e001c29b806106aa09d42cc8685031614e440783d3009a459420283e1084e267c2ab828a803f018431d867f0cf23a6418d83050c1e01c425c8091003e18041938eff04a5180600f860f06aa11b46f89252864f0c641d9832e803f0c9c00f836080e301841aa807103fe1762030c63b00c2176e33e83ff8bb60fec2ef40618c760fb41ff8061000e14421ffc67f0b3234e4205899f064e0ffa2ccc0070382166430043ed86360c6433e86790cfe0dd41a383ed08061842329c96f08160d1a324c4ef19fd00ce35686a9006631f2322c2f51455144620d807b0d0e144231ec26f03ae348a31dc63d06510ffe182813d07fe001c0a7c53709fa11a40a782f91bb50ffe1ba834707fe1842300c0071896180457345eb8bd62b2231ccb9317b23c145be40dd939e03745af4109972a1ab408446319afe084456f462f96fe2f6c5ca8fa10fc226fa2f3cb7f17b62f4c2f38bac8b330ac422b85990b6218dc3148b7f17a6016c5d6459985621662314c2f70c6e195c3fc87fb0fd61f8c74a89bf17ed070615881c084a72d1459d8b6916ca197c5a5407188da01c412946199bb614422cdc2fd1bb907060e08afc89e72dac7138b6482130d545bf8b9514ea04245e9446396ca2d2c5928b3b168a13bc3568e04822b45f42be857b0b36045203dca7505ea01ea21fcc391b0a0f946504061800e13cc21f8afc803f007c307830508e618a40308619031e18ac20e820308c60d4c12182fd172a29d45158bd28c53183c182846d0c52094c315c6ad1bd60bf417a8b928c33140c25c818900521862314c46d0c1e0c1412986ad1bd62c8c17c8aec803f183c1828355003e0184313818f0b1e1ab43e9880b083a1d6c3eb87af0ad23c141dd8b7e80c32d7c5b28a5d164a4044761401f8c1e0c141aa868308da1a8440a8061003e189c3e9846b0d3e37aa313c557133e0624795861984de221a00fc683060a0d5400f87d308d60bf46f5401f8aae267c0c381891e5649ec137801e80c311b4350881b0dae2054341860f00c218643f4862196262c7458a8b1f0cbe2c5a30cc3550aae013427181f31bee494a19dc41b0bea1a1c19d8511800e14dc1018353042214446f1460d9e8e0d1a19dc9bb0bf1025617e809504220cec1d883f5099e1dd434387e918e102565e98c391b0a025468746058c0a0dd2030ca5114b629540308a4c8c0b36041a3442199562fdc64584211d1d0dde5aa8b5f16ca29745a5868504220dda03dca9f151201ec57341c196aa2dac52e8b4b161e2c940e08b3a8c0332bc6ba85e91b2d159e2fb8afc887f2dac5a28b0f164a0a04343843e83ff0ebc1aa81ff0d0a1ac410186db0ed608442b38a5d153e3c1454445fd88da1a8492988150d5619a435683910faa31d47bd8c64853335dc14c8e7f1b1517e65648a9f15121a1c13e45f796fe2f6c5ca8a750bd22f322facb5f168a297459290110d0e28aa04ac257012a3baa2f5cd2d183e34fc5a28c810bd3064c1f245e78c6e16c402d45e396aa30c46b88c97179a35d412b8281206d03765aa8b4b161e297406e8b248bb30ebc6a88d6509ee30e46c28ca11afe1a44187926c83572d7c61c8d8503562b5a066c0cd1d59123617e878a851b3f141468d4287e30ebc246427595be36545eb83f11afe329c620821105f209d22ebcc3922c630a220ecbd7094a10722a1c543143515ce34984ef0b5e15ca2eaccaf1492356462581171b11128e26180d8837b128c64c40cf943e263c7c78131006e033c14d86b90379173602f832c83ef0ff40fb441b9902307c5dd8d450136106a11dccb117c232f411d8d9a8b1b1b6c2fc43b9875e0ee218bc58d1449017e33f86790cfa0c6c18b8eab014e11cc02f40099ada355400485831afd0e7e1d7880d0d621f643b5839e89372b8c6ab8d7112ee3612231c18f06aa20343ec85cd0d621dac231849b23d6366224dd1eb15c6311c5ed8d8507160be424d44639882118c20845cd995647ac6534587875e36646ad8cb11a8a365462685bd09de161a2decae9196232f46268fb11aed0e7e2b3839f23d62b7a004c4a500110e7e2b391eb194e31041238d6c82c3035c0fc839f02c1104e2508d470825169e0c78355075e10640018b531015072633e862703d906061d7818103920bb44d3440d95ce32bc6ba8d431bfa29220a7c35509d6080c212814e83ef20343ec81f70405)))) (q (q (q (ReplayFast.packedGroup 6 0xc141b0814e81bb047c09785370562037409c817304ea1a1440791650b7a048c29b82b10d0a20343a187d902120bdc121926f167e47520b9c0dd02720c1429b82b1072a115c17e85570293138c0ed8750827314dc0e0839506ed0376182853705620d8427e846901ba0bdc6ed8424826f0c1457e8b6b164a29748088b550502064c7d9412f800e047e00486470d2a170426186090946047c2288612823f23240bf8e7b21e501a66458caf194e320416e8c70803f31c455e8d170bd23422004c009000e01c429b84fb00d2007c08b812f031e01bc3e987f9023e311c6258c4d05fa064208fc0070a6e13ec04b811e825f001c27d81170a6e0204090812d183e30e45448c4d18221a1c1088416825b001c29b84fb023e11043438ac91a8a34dc1fa82fd15e9048692c81a1027204b412c83fb0389047e6408687023d045e038853716d62da45878b2516962d142d8830f09de1a1c86e408186c205ca034c00900d2007c0248071022e01bc0908c4717ee2a246258c4d0c6e0202090c06f0d0a13ec29b811f012f1a143e9880b0eb61dd43eb80970781047e29b8cab195e32c426989be80df01bc653411789f601245af84f3161e2c945a583d3022e005c09e89ce81030bf409b40739e4a09ba037cd931b2a363c62084a500e501a60048006809349640a482d306c201a2018cc1f188e008607e8c1080130204356802100e200240248605031e00c46208c1f1852311c54484ef0b5a0e04037828521b900c6356818f061e00c458181a909f609fc0c683710ed61ac208acb6507ca363a018c30f0d5a063c12981150062047c1c08acb15c6197c55e411f901a202c3ec87af0ad216b49368f7b0c9100c63568d7f132e2b7c6c78d5513363654689838109de133c6d9841724d200c486e91d507aa0f8c102820f0b12047c2da82f1228d045618786ad031e34fc69b8ac91a4a0fd469e85ad04ae0e043f4882521ba1d6c29683408103002402480210c0a183c0c78cab164a2fdc6458ca71902163c2d6825709de11cc58181a9022a13ec11991f11efa376419990508043012400486050102008423686a1102a1eb43b1817d02422c0c0d486af04fe06341b88671061a3c32090c6ad08da062c097402181020c3c2368049001218140c786a1102a1d8c0908021160609fc0d4818d06e20c9c2cb41a988e63b6c2bd867b0d6e25c2010c6a110261d6440a8f3f035237fc55a8021157106a652b8f0515b100862d6802082433cfc529801115850206236801f00920024302808100ba2f9c0db8bec8103012400f800908da181435080810242205454b8a951bfe06dc5464121803e01240048605010211b4350881b0fca20543d681a9036e048413d8c871bfe318a0dbc6a1103a1f44581848d011e0a4c31f83d3250e3b8405482628243048408e846d0d4220540db832f0c1e0e9426881870422373a0dbc9ff1bfe27e20d4cb1b1936321464c82570b5a47a47aa85ed023a319c31a832d0cfa25c2040c46d0d42206c3f2860f18f22c5463d82570b5a17b431a81e904de37640e140098092007c12480810012063c0ae84af00e20ebc0d48acd14ba2b5c5658ae31512160c2d6830f1f421fbc936875b0f7e0d9c7f241a9875e0e040d4875b0fc206dc6148c31054e30e20dbc38100e20ebc18781b705160ad49368d56856b0ebc0388381061e06dc153d0df12ed0a2e1878b5f1b0a354412b85ad0bde0d042989114836f49b46b841a980e21ef424d85ad1f4230a46188977187105761d7818f153e325c6458ca7194232042c1815d077239840db82b48103007c1248081064e06a2124c60d037908b6278876c81030204306804908da06a43508815045a09242d6828b0d5632341c18b1885171eb4341860706be13bc8f48807050b04746e0424999220bfc54c422d98ea1aac0e1c24b0c0d0206024801f010206f692c85bb068e0dd424c86110526056c20181bb07e60d84096825a835b2cec55e81ab8716378a0c5c6ad02fa028479b8a7a82fb1ab479b8a7c825f2a0c1c0848a81d31aac34186a1102a03a427880a1100e16b463540e98d5631ec1cf8c7281030e942fe4049857619fc33c8e9906360c64186801f0316185415381c30ac6493c1f483b30972005c0f685a30ae204bc124860f07a612cc074804909c60b1c162804d030e05ec22c82ed05b60c2413f80bf035a45441d0858107be05f411681bd0d4e06ac040849c837b205440e87630fa206f47108525050a0dc40db8540850b3bf42d241bd90361b5c40a87d5037a0f6c6d6865b099a14820e1c2bb061a007c0c581c3075e01c427d84270b0e0a2c3428285185230c46238a8909ee25dc2d69112850b0a14038847109b614e2142c071161e0a145aa428b9ada0a2c5b2458789f601c41d78cab192e322c65384f724d9109e2138ca08acf08844d88fae891b165c6528b1d0b22123229ccacb15c613dc2c68f0489b7064c248c2110ec10a163428b69169629742d6828488e30c3c6b88acd16aa095c1c582111b69109e6b28b5f15ae064c21f42bb857604f4196433d9ada2d94653828b95be363c2f48c408387007c0c581c305161abc23686a1102a0cf435584da867b29fc7398bea851711b4145832706790e7e27b85d2867b11b419e838308da1a8440987b510361f9417f8a9115323bcc7f38123136d0e0e5498f130422) (ReplayFast.packedGroup 6 0x2434b8647008a262c46480670c1101ee00880090d2e001c2e08647008a18242e8898b1192019e00f804980920b941d080bf0612019c29e8eb680cf177c24a82c6809310d432386330b8209c42a681c91109011632382330895007e21b85c11cca43a44428595063609c490d82608023004427d80950022011400f807b09f6012429b814f01b601bc34281c3101a019c31b8441188d036e5b48b6b16ca18dc3428067101901ee065812101010126004801f002213ec7a7860d084e0ebc19e86850d62053c3b581bf05fa01ec51585f8803f004427d80450012012417e801f0c0a14dc065812d183e304461c868705d5032e02186110735007e17e84fb003e2fdc6088c410d5a1a148ea84cf1871007e30782fd003e123c0c782730aaa0d846f88408803f13ec21383af067a007c2678fec8093004427d804500122da45878b2514ba2cec1c5830f009218145b58b5f0b6218dc726821104fe0b1416080ef05da204418486d905c23742024ca5d164a1ab45b484fb16ca1a1440780fd22ca2d1424781b68023002400380492192032c06d84851e9e183403d8011188a2fd44778a8711e230dc61f8c2f183a1a24898821109e228dc3c592a5103a20cc17d82ef071e1f442c284dd0b51004634686a1102a204c3b187590022040c7828223088a2b82081c68d0d42205438f8213103e1df440e87d110361f943d68c9f19522a744868c7f192a08441da84f11c0619041d885a907260b3a008cd8d0022329206dc049000e002430290c901b649543748c4481b70e1c247846a8197012459186ad161a2d9c86480070c0a36a45b1407b8c1a183c34b80da809301ec003868300121a5c17e80491e9e183430780db0196067c2cb8f1304961abc1be838509e21a348658a99102a204c2d6861e81971aac3568deb17d60e8c06540db8aa614042a883611d32050478f4049800e002402486050c1e0e940cf84a91be20d842aa816a809301ec003804500121a5c280848f1d3206f430780db0d5e20140248bea81b70bf4341868d219637ec40b80cb24aa3efc292837d099e2a52065c6ab0d5a376412b8c9080f7001c341800900f6032c7a780da819701ec06581031612403457f410380f61a348659253103a1ab43e88b1b0a76293a06dc0db0d5a046a065c07b16262cd45288103160101ee1be8385149d0116022800700f62f846268cb116da0d4c6cd82f50a5d01ee0048045000e057418282fd0a2201ec2a983610c3101161aa8139008a025665e8d99189a32c45b683531cd9011609c815d001201147a785f705ee02540c085f8812b04e40ae8009008a3d3c2fb82f7075e154c06e82de808b04e40ae82fd001205f42fc830506aa1a5c0c085091d32025402280cb0045060621385eb075e0844343820282fb04e4004848f01ba07fc213415d860a2d7c5878b2514ba40441c582110db237140f88dde827304e40ae868306aa05f43bb880b0d5a327c5c9847b153905f634188170eba44c431c8d8319521914570415d86aa2c8c5ae8b0d0206296a09cc35500121a5c09c84bf0a1216540cf83050c56166c308836102f60b3209ec0db0d5a1a0c08dc80b102e49548988b0881bb16ec4b784e91056154430840db96320126355849e801306a427d81a90092002406d818f01ba14dc0c8814f0d621df408d8cbd06a60eaa08dc537031e0bf42fc8a2b0179037634a85c10c8e18b4119817d0ab1036e02480db001102f65af8c391a6e1a1c0d54049835213ec0d480dd009200240b98537017a1a540a7811b0d0a04f45748d8b197a368209ec0090d2a03740d480bd02e6012429b814f02361a1492785030386389c1e987f7133e12e409e814508c20d842d9832904fe07b43c883dc8237493c28180491afe2b7c6208467027a12441f785b71da2101c0c6835902f6046a0a7cb25153e32846588ca70422390a05ec1a909f600240d48181017a12bc1d7829901b6063c407814f0f760bf42fc81c50356064c2eb40db978e156205eca9f19163284640815d192e160c06d87ad017906060d484fb030106fe58781b714b906060d4800901ba05cc0df804903821a141d786b10ed616f40e18e2707a6005c08e813d030107165aa81ab1861070e5738b6b0356312a0e0cd7f15be310426d8d6c837f06a400480dd02e601241d78bf7191632bc64b8ca70d2613dc34285af1c4e43741e9830d002e116c19441b7848e2d520d6cc7302ea318a0d4c009000e05ce34a85c10c8e18b4119817301b106460c7853716d62c3c5928b4b168a2d942d7830f0969053e5af8b4b14ba053c5aa418b8bba182c2b2417f8d1615aa0bec0d90213114430440dd81ba00240be81090675053e2c184f882130374004817d06aa1a542e086470986128c304814f0c1610b4227818f005225c4231810919622ba465e854b1b1504260c7830502120bdc0bf86ad1bc232044dc8c7082ff063c08482f706aa203420e91d50fb20fd493783e118e206b460840298b821a5416b829d052e3b94014851282fb1a5400385c10c8e130c25181738c1211440a7c1c70c2504e61aa819f09c21ab43be8aed163606fc527412f86aa067c270877d0959048e5f08cb115d2366c6bb828103260bd47d9411f8b5e090c1f540dd823e04bc004869501ba140c9278123027a267c09c83ef0f22101c0f14139a49e16e420583588247)) (q (ReplayFast.packedGroup 6 0xbf41fe8203101e203410087590dae076432b80930c6a18dc27a827f1316008203ec07d00160ebc0088009016a01fc0798d1d1a8a36541f080e881e7063c17e806501e60df46388cab1942329c1f080f681e7063c03290e5094a00c41c58c7101fa32aa03fc18f00fe2d9205ac60f075e04d42a9801707a602d4074c3f71b32387c6ca40b5875e02d417e80f301d20df46388cab1942329c07bc4cf147e36b2074c3af01d21762079c6851bd231046c783a304ae375a074d0e523aa1294267870b1a2d02d65b48b2502a62d9202dc4ff0d0e197460f8b451a6e34fc02d8cfa80fb0024008813500fa002c03180b480fb0cb403e867d021502d61d783fd010a01ac033807b00e61a1c40784ff0eb218dc010c021195d019e6558c471a7e019c5ed4085996231345b68cbd1b322f845d091231fc901ee2dd83fd075e01cc3438203101e13fc10087bb22ca18d4464862d08c209fc27a87ed012613c476c856c80e7320460f8bbb07ea0e2c3e5406b961e2c945a28afd00cf0e2c343920a80c707ac004405f996231341f28d98801700240088135000e002c19681351cfa0c6c112805e80bb04d473e85b70659012607587d30d561ab4646400b800e002c020c6950b82003e323804502da1822005c0110012003c00584a9033e0df4024805d0d1a1a8440a881b0f5a1b5c02080390dce0bf46fd86f725120d92020c68d06fa0124310885105fa1bdc7e1822d0956211428c8041007205e405084a701d206b41ec84d918d623ec47e894704120c4c18882f3016900e61be81e718d1002e2a9846d026a005c00586ad1f79002e1e986a1102a1f5441c800b05fa37ec01c85571df900e664d8dad1931002e58e800b163d003e0048011026a001c01c83050c7a018c033819f0d561ab41c38b8905f232440078bea80cf03ac36282b708a5018e35d813c807301f4088402198963c146cb401180ce3ce4004803906c2004434a86ef00c600840c78c130ab601ec29583fd082201ac10a820280d736245e9811f16bd008600486ef06c21ccc753802080c7002400886ef0d2a019c01c836100c6304c2b08073096210cc2e1806b0a160a0c22a83d080e70c5c2ea854308ce12bc3ed406b8b8603ec3408489085a0efc080909a80cb320413e8c1e80c7002400886ef06c2304c010c4b10ab600b40cc85608023002403380391e720d8403980110c1e37bc0108c1300c6156c34b806500d601ee258850b001901ae1b0860f1bde0c1477d81f680cb2da45878b25168a2d545b5830f06fa0f22031c36100d500861b080110012019c01c860f1bde3ce445e806300fe143417e815906fa05341fc91d5071608c401083f4802300241b0801106f20782008c06700120d84032803901f2106c343852b00e63ce400880f30d2e439c14a8283010a080c10a807a81e70d8400480650ab5019e05e869706c2002403385c10c8e01143048633086a12c2033c0090dde0d840338c13020604b40c7860f18260ebc1b080630a1a147403f82fd20ee12c401585c717920c2405f80f701e6058c0b7407f96d22c9459d8b4506fa03f2033c361001201cc09c81030c1e019c1bc8129060a22ec8ba918900fd019e1b0800900e6040c30786ef028211f403341418012040c09c86ef06c201cc307847d10a201743d184cf24ee31aa09cc36100121bbc081811b06f204b60948015802a12c2094c0ab096200b4015801d0b8e1b8c60782c6823711f4083cb13162a05d458e4103817a1a5c1b085bb21ce03e41f68680817b002405e855a81f306ec3089270817b0d8425b855e812b31c464b87b118bd02166388cab164a2fdc64b8caf04ae1194824407b987236146878d651b122f4c12b8465050240d2033cca9164649dc5fa404998de32940ba8c7e803f18dc23284cf0e11004629b8b69161e2c945b58b4516aa02e457e86910b621a1c27882548013002400880672192021403390c9001201ec0048011003e16e434b80070c8e01147dd898b0092182200fc06721920044004801f010b02040038537197a2ba46ca86851b42362a00fc06721920044004801f000e01ee6268cb115d2362c248818d032609846bb401f8b721a5c32380451316232400f860880cf0254242807b00ce002400880810a6e13ec0a78103031e070c3e986b10eea1fe4392876b01f20bf42fc81ab017a23cc6208c1f0422047c1d68e271186475432b838d071e0f9c1ec823f099213640948085238103e658781bf01f2088a081c4fb0aa615441b082210c2637bc7fc845d09d50256033807b00120044040853709f6053c04a818f1016070c3eb810305fa17e40d58c1118821e5c60f410394ba2cec0e88b5e812b0024008807b00ce020434b80950b2a0a1c190836a812b13ec04a86850c6214ca04ac4fb0a6e053c04a82fd0fa61fe432d855103b502565878a5d16ca2d7c1c58e148103170432380450ba1019e03d8067002202540818fc10a2206840c180808207025417e807b00ce14dc00885b909f6002408181070bbe49640ed84e90cb647543fc88030d0e1d8c3be82c882070bf428883050a6e16e427d8e1d063206640a440db8a6e4394343841a812b01ec0338537002216e427d809502ba177c0d08fc107a604744c98b44812b019c03d8a5d115e14dc00885b909f6002459d8b5f020e177c59984e909822d12033c0110b72) (ReplayFast.packedGroup 6 0x7b40c38ba4800b0024000800b017a04d473e80050c2e16dc2ac81351cfa15bc0f680a700ea0142002c0090002001415980bc800b00140038537001202f409a8e7d0002185c2db85db00c20212002c00100120de40028361026a1732002c37900290006004800b00fa000434b8509143a165413080050026256c2a7817b0fe1004e1b991f104e100160058009000201f409a821b0c2e1fc433e85550b2a1c9c34b81652519000600f800900fa00040028013002e007434a8559026a39f430b867f0cfa122416a842d0862096c052821d057e09442ae401f800a156422a8451001201f40058001000a004c00b801d0d2a007c09a8e7d0436185c3f8867f0cfa0c640c38eed013e0764052802f07a211d403680d70c9e0ba200ec007003a01a429b818f00e201bc1be80970061005e004800b00fa000400f81351cfa005c30b8fbb0c8e0c6423b844b053e0a3c052821c803f04d473e8020802f0004009860f000a005c004801f00f9008601581a51dda12c200fc1350c2e1fc404d867d030e2f2404f8308802f046c1294013800a002403e8001026a0a22002c009001601f400081351cfa155c28182d3002e184c04c8f2b000a00bc10f825d0aee15f42c0818d00fe001c29b84490c260134271826f010e1a14009842106fa017c21f81db24d2418c60882571a2d004e0f981572169001605282788003007c00980010009007629b808116490016003818f08220ff429b81910d621df401d40018012024c009800b00fa04d473e8559000a062c2ee8000800b002403e8135030a0c14049801f000e004c1fe826f022e001402288ba800b007c00380090016004c1fe8117005201f409a8e7d012602542ac815b0a6e11440208045096245b400e8127061a19e4076806d031a016c31a86c307120db43b287670eba1b5c010805f000a019a02dc00707fa14dc02d805e808b001c02083fd0a6e3bb420d818d0d0e01ac40782f722ca475420284cf087d004e005800900fa04d410d809502ce155c28188bd0a5212f40c48497002603bc06080c3074211340f5804d1e5609ac30b81350c26122404d8206803f01ec031800900fa156400f86950b82191c25180450211007e182860f003e026e30b87f1068a0624443401f84a6007c083407b80c60024005807d012601ea04ac1a51ea501ee09a8e7d00f6156477681a502b60d1a049c3190c2d018e004800b060a01f409a821b0aae140c45e8529031205ec27184bd002603041d080630c26013479584a304de189c1034081961e2cec5b28b4b168a2dac18783e10ae5006600c8b510bfd01fe07186b7053d007e0bf86ad1782007a03ec00906c222f400583790962156c34b859506c610ac2b0407b8b7612c423c850f0a2a3aaa039cafd16da0aac5b44065968a2eec6a1837f023d00a60148b9480bb1fac3e986870cba350c04d861c80832f842f38bde805332c46558629195d004e9128012803f2be457880a115e5006669984cf19ed00465908b1f16262c6c58c85b1003d003e65583bb1729002e0048011026a010473e801900820024008800f00160ebc1fe805d031e00a420887d3101e1dd48b28065007700ec035ccb1189a0c3c11d403b87fa0bf4035803b023e2dfc1c580da807700ec625406b972a047c6574065961e2c9457e8e1916d50106004801100fa003c005806b00fe010403283f71b2a0cac29a406585fa01941be843918e232846408ca7099e28fc3cb406585fa063c1d78169036a01cc0c783af104e1ecc40787bb00ca020403d8c708103063c032814d094a0e2c2d0407f831e0ebc5b68b2516762d145af8b6506fa0f84231835b010202e2035c00b0012004403e800f026a154c0b9801707a601ac03f83af196231346bb83f71b2a366c6ad830f0d0a16bc4a4407f875e01fc03986851afe35b46898d550276364a03fc37d087231c46508c970276322a039c2fd00e6129487240739c4e475468d84cf1b1101ae5b68b3b16be2d545a5813b16d500a6007807d0d2a1704323804501b202043048613085a00a2007c0090022002c03e869503d6003c3998135034201ac03983fd0b720ebc20d86870fa6203c10187f922ca08040e9855900fe15e41fe80090d2a07ac17e80db071238fc361407f8b3e046409540738012004409a800f1cfa06842e6406b875e01ac5b6400f8016002403e85b903d60ebc0398bc7001e2ecc03f80931b3634746bb8d8b1a8a1ec4678409389c6076c17e865b0dae024c3438df51a5a33ec2328d4281270ebc406806506fa10e404a8ca080ff2c3c5928b450d0e110a007c695001d01ce00583fd001207ac1d7807316da32f46a28be10d0e386a039c00b001200440f583af026a05a403582fd00e501ee64b80ff195d01ce1fe83af036a01cc03d868701b613fc40791d50406077c16c916501ce12ac20284cf131a262439f407d80160024008807d00fe0174049818f196231345b68d771b3235146ca8f050d2213c42d68fa10eb5024e02e81351cfa0ebc0308019844a0064015825a810f329c08a8c4080c3063c307830507fa107403580670406203417e85ad1c3e08043ec86d71e82019487291d507d607641dd865705e6145c0ef80e7047e024c46880610956021c27a407f8012004403e800b075e0e540908135060a0214035806705fa01fc3438de9183e106c0eb896a80ff))) (q (q (ReplayFast.packedGroup 6 0x40058003000e237c00a831524b246841a6801b0056099c1348301007e07e200dc00123420d2492c826704d21a6418a82a51eee191c07a827100a22cf41a881f9013a184a004c01b0006002c00080090002002c001800711be005400d84c703620dcc011401b80020c1400384c711be000c133800b062a00f494c83230be60884046808b055a225c43a88cf05fa06e200ac699062a16e411a804480131a6401340078036000492c8007002a237c00580030042158401d8009086600b433d87b70c06193c06b831504ca00a4018802e807700b433d80150002002c001801b11be001c010856108660c54132802924b246842f8802f007644ec2a291b480771a641ae894f073a00c40fc402f802a000400580030036237c0038021062a099401482c0805b0054000800b0006006c46f800700420c5413280290d32043c015c04b058900a634c8bb1054a0d7406080d101aa057c26f89da80370054001800b00021a6400d80278a12165418f847e8037002c0018007004200740d8801500360a8c011cf39031e0d5440687d9025e106409b805b01061032010c5c10c8e174200ac0010006002c18a92990b8a00547a687f724b2049200ac0010016000c18a92990b8a140410c8007007a1a6414a801d028a0c8c05d830300ee004c2a886128027022c01540078016000418a8003046a16e434c80450039000e0098007000609941db400380060d540098007244e002c182860f11be047400d826d16ea24fc06091b51c6e1654156805b09761312009c0070016123c0008699062a002c94c823704da031c46f83b70fee0514191822907961544016860f252a013427180b6800f000418a800b11be008400d80070336004c2e5869906f6012c00a88c506ba2ec41624013802a0084003800124b2237c00583150ac2004c2f08f9f009e0b0c01140138442006c0cd91a10d320c5405884510bbe19ec3db91e10046009c16280a9002608a41ce8396804f1a6418a8bb1072e00ea011c01b00460f5c5d882db1e95008e00d82c7058202bc5d882448043001c000801511be002c011860f028a04cc28085270aa200ec94a804d07ba0b047fd8216800f000400a91a124b2237c00583150906019c46f81b10002005492c91a10016120c110801b062a05c42b0800700420b140548013073a017a010c007002a000492c800b2342237c24186990082183c2b081b10442063c00d831502e20a3c00982c705da1c648cf8021009e069c02f85ab0712009c27d83af21c9009e1e9811d0d4e20543ea87ad0a3e092c2e783910fa5008622f82bd0a8d004e05480a3005e05840fc842f0df1001e00a800124b2002c8d088df09061a64020860f0442006c18a8171023a10041658013000e0b1a009c043023a0b2c2b0860f031e0bb438c801f08be15241ae8389033e107a003c0430096001c02f83890042004a00ac00106aa237c0058699062a009c001805d0336006c1bd82a30b96011c602801503623ce4014405d804e002c000831500060cfc307830506aa237c198848f0a0215440d8803b04424a5400a89b1026e159c72e8fdf1fb23fac7e680e106d20b441548793254e2bda001c0270002237c0058699062a01842b08003180a14242ca815506420b347cf400391be009c030801b05460d540d88f39025e04dc106840d0006405c31b865700ba1fe2030c00b00020c5494c848f026605142a88395045210a494a8611033a052c05b40278002237c005831500c2183c031802700cf30143a38154804f009c09784190bea090c02d4063862a05c494c8133028a15442e480df21ee0ae494a804d087602ec27380b680c3002c000869901ba010202fc69906ba15140af91b5005e192c91d405b979a2e545dd805b13c5009e26585a68017000434c88df0016287c18a831d004e0e64723811306ba099c191855a80b737f453a40518b823eec5d38270808b069c2ef4043874a13ea020c5bb034e0d1a01fc2c1006303bc162400b8ab6002c46f8001028a04cc01892590a460932018c8df00160004018814502661a6418a85270a46351c34080df00761a6418a91a105820b141a780ef061203441ce929e8063000418a869911be04cc0a2800b0a461a0401883dd00771a6418a8239244e2ec478386c303fa0d72018d25901bd008e0a2813300021a6418a80cb0a7e010c12c8fc1081d002e00088df028a04cc34c83150a4e148c34080230b82282c7608125052a104c005402b855a221c44b400ba49e02341aa800a8047000418a88df0a46051409980230c1e00ac018855f00f2237a018c00111be148c011831502660514182860f0d3200ac293868106ae0a542af84a108260f1c11b845f002a03c40ee402d8a4e148c3408357015a00b4209402b81660d5408e869900561674069819f032900ae34c868106aa037c2238903033e082a011c00104420c5434c88df0a461a040a281330b7608a414a8091249e04bc183400b860a0884097800b090e05440918685039a008a014c19f026d008e22e80e480430e940cf401f874e467a00ec03f0001005e2e084d704e1005618280228027063c59d8b65168a29745af83e1042237246d0400b96762db452e8b5f20221412004c64d064900063ee8000800f07ec4118886800b096429f83f302150006004807d001600140008a1d08de15fc09a86170fe2) (ReplayFast.packedGroup 5 0x24009860f002a001c0008315065a476c19484e50d32100400783cf039e0b1c38c801f0ab6158450e895b08bd00260098015000e000c0008315065a04748ed8017002216ac0138f39033e1a9c40a881b0f5a1f9436b800923d2147c28d924d0cca006c05080390671006e3f58d011a0e340c682928900ad005e02981e505b60c248cf87371041004600083150d32004c00a8003065a047419491db004e3ce40cf86a7102a1eb40cb80098bca004417e8008802b000c0038001062a0cb409f813124b2037c00b800300020c541968131027e001c92c80df001605c412f829303ca0ef2009c0070006000418a832d027e04c4194822701620962008c36f06fa1bda004c37d0021001e004800300020c5419691db09ca1a64182801b0c1e001c009867b052a005480e855b0b2a47948d281cf1fd60ab44f1821517a500562d58563023a1a9c40a881b0faa1eb43f587e50dae00cc0cf858b0c3603ac0bb85070846173c36391e90029004e003800f8002000c18a91db09ca004a003c0090036000c000831523b6063c196811d1e72001c2d5802307fa0fc4413880d07d61ecc3ec8029001e090c032924d179900a60398b6a804f0fc402c833680471a9c40a881b0fca1b5c3f587ad0faa3ce40cf80490b16186c0bb8507084647a492686c70b9e00563448056800f000c00d8001062a1a6434084ed00123ce48ed818f065a0474194801507fa001a00dc00100060c5419691db0652139434c801b18260abc284855a803700040018315065a04fc09884e50036304c114401b87fe000c000831523b6002434c868109da3ce4196811d0652139400a83fd1f8a289469b8d451a7e33ec6a182150c6e033200bcc05001500260018001062a476c2728009065a04c409f8c1301be004e602855a801300041828003062a0cb409f84e50c0a183c004800300020c548ed8605031e0cb409f8131023a1a6406f868109da005c1fe83af000f0fc40038012802f000418a869900060cb4098813f01be0ca48ed80158d4e20543d6811d032e05dc0cf86ad0901004e7e28b4480130314004400b8002000c272831523b6156a004c08f0176031c064929d00ee004a003cfc5101a34fc8f68bba800700047b880030002391450f8e470732002c34c8315000e04340048017047a46840a3804b002a0b8c1a68089003606bc60285950669006e05f8309058d005600380030002391c086800b062a287c004823d028e013c02580470d320e641ae872b03ea301428485950e9a158426a85fb0be2117c12082c68013391472383990d320c54913835d0e5630142ca874d05ce189418585930ca1001e4c780038012)) (q (ReplayFast.packedGroup 4 0x247c78291020a0494115855a801300947dd83cd019d001e000800309ca304c0018007000a000418a800901560074098813f04ee00d402981e50016075416d83090b7e06ca005c0ab006a014c0f281d505b6467c38988210aea0f0a004c0030002001418a800b007a003400e813f049e00dc13b8001000a099c95d822f0a7a2122003c0070006007409881430022002a003c00100061394609800b000a000c00e824f000200240078315007a00dc13385d10c6a12c47d48f391fba09fc09f813104ee13b408e8699002600541f8828d087210f42d78a8f000d005620a86a7102a206c3d687eb0dae065c2f280190ca9003e18a8ef9001d004e0a181eb1e9a0ea402a40118006001400084e50d320c542df8509180a28742ca813f0c4646d423f834b22550026004800100061394609400f9d8216e42ef921f1d690036000800309ca04c446f40098002001418a800b007a000c8ed801d049e00dc1338009004217441508fdc8013099c34c84930f82177a003c37d18e100160008699062a000c19680071c8e072c50f81cf1c8a139418e8009004a0a441a183c5079607bc09f813123b60ca416380050e32467c30788308013287c14d81710685001e00a80070002000c34c8009001e00d4029800d03ca02ac16d81d5233e15d4410400f8006) (ReplayFast.packedGroup 0 0x1062a000c2728005000e287c7238e450346))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29040 : (runProg 6 (evenMask 217) (s29040,get4 s29040 0) p29040).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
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
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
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
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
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
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6523 := (m.poolC false [23, 46] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h28 h32 h46 h52 h54 h64 h82 h84 h90 h94 h108 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u96 := (R u32 Z1606 32)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u63 := (R u127 Z3211 127)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have good : Claims4 f s29040 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3831,Z7469,(R u1 Z4 1)⟩,⟨Z758,Z4822,Z758,Z758⟩,⟨Z1753,(R Z5451 u120 120),Z1753,Z1753⟩,⟨Z2661,Z6720,Z2661,Z2661⟩⟩,⟨⟨Z194,Z4082,Z7712,Z194⟩,⟨Z1032,(R Z4959 u112 112),Z1032,Z1032⟩,⟨Z1922,(R Z5549 u124 124),Z1922,Z1922⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6829 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u1 Z395 1),Z4386,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1205,(R Z5091 u84 84),Z1205,Z1205⟩,⟨(R u121 Z2112 121),Z5726,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3413,(R Z6996 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u108 Z587 108),(R Z4658 u112 112),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u62 Z1510 62),Z5223,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2401,(R Z5843 u112 112),Z2401,Z2401⟩,⟨Z3627,Z7241,Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3866,(R (R Z7524 u28 28) u82 82),(R u65 Z26 65)⟩,⟨(R (R Z807 u96 96) u112 112),Z4862,(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨Z1773,Z5475,Z1773,Z1773⟩,⟨(R Z2744 u54 54),Z6743,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨Z288,(R Z4150 u84 84),(R Z7751 u28 28),Z288⟩,⟨Z1073,Z4991,Z1073,Z1073⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z5570 u112 112) u124 124),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z6849,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z453,Z4481,Z453,Z453⟩,⟨(R u121 Z1277 121),(R Z5111 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2164 108),Z5757,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3454,Z7069,Z3454,Z3454⟩⟩,⟨⟨Z629,(R Z4698 u120 120),Z629,Z629⟩,⟨(R Z1600 u96 96),Z5258,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R Z2449 u112 112),Z5969,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3675,Z7278,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3935,(R Z7586 u52 52),(R u1 Z44 1)⟩,⟨Z871,(R Z4891 u120 120),Z871,Z871⟩,⟨Z1819,(R Z5497 u124 124),Z1819,Z1819⟩,⟨(R Z2849 u63 63),Z6771,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 Z321 71),Z4218,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),Z5015,(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,⟨(R u71 Z2022 71),Z5664,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 Z3257 127),(R Z6881 u52 52),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z484,(R Z4546 u124 124),Z484,Z484⟩,⟨(R Z1365 u28 28),(R Z5151 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 Z2220 108),(R Z5783 u120 120),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3505,(R Z7126 u52 52),Z3505,Z3505⟩⟩,⟨⟨Z663,(R Z4749 u124 124),Z663,Z663⟩,⟨(R u65 Z1692 65),(R Z5282 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2544 121),Z6271,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3738,Z7380,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4022 u112 112),Z7624,(R u71 (R u65 Z126 65) 71)⟩,⟨Z940,Z4923,Z940,Z940⟩,⟨Z1871,Z5532,Z1871,Z1871⟩,⟨(R u57 Z2938 57),(R (R Z6796 u28 28) u82 82),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4334,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1165 71),(R Z5048 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2069,(R (R Z5691 u112 112) u124 124),Z2069,Z2069⟩,⟨Z3352,Z6939,Z3352,Z3352⟩⟩,⟨⟨Z538,Z4603,Z538,Z538⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R Z5179 u84 84),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨(R (R (R u108 Z2294 108) u112 112) u124 124),(R Z5819 u112 112),(R (R (R u108 Z2294 108) u112 112) u124 124),(R (R (R u108 Z2294 108) u112 112) u124 124)⟩,⟨Z3589,Z7189,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z714 7),(R Z4781 u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1729,(R (R Z5310 u120 120) u124 124),Z1729,Z1729⟩,⟨(R (R (R Z2612 u82 82) u118 118) u122 122),Z6503,(R (R (R Z2612 u82 82) u118 118) u122 122),(R (R (R Z2612 u82 82) u118 118) u122 122)⟩,⟨Z3786,(R Z7434 u28 28),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3837,(R Z7481 u52 52),(R u1 Z12 1)⟩,⟨(R u32 Z768 32),Z4839,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1757,Z5458,Z1757,Z1757⟩,⟨Z2665,Z6726,Z2665,Z2665⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4103,Z7718,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1046,(R Z4964 u124 124),Z1046,Z1046⟩,⟨Z1928,Z5555,Z1928,Z1928⟩,⟨(R u57 Z3020 57),Z6836,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4405,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R Z5097 u84 84),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R u121 Z2121 121),(R Z5730 u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3422,Z7019,Z3422,Z3422⟩⟩,⟨⟨(R u108 Z592 108),(R (R Z4665 u112 112) u124 124),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1553,Z5227,Z1553,Z1553⟩,⟨Z2406,(R (R Z5848 u112 112) u124 124),Z2406,Z2406⟩,⟨Z3644,(R Z7249 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,(R Z7539 u82 82),(R u65 Z31 65)⟩,⟨(R u1 Z814 1),(R Z4874 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1791,(R Z5479 u124 124),Z1791,Z1791⟩,⟨Z2764,Z6749,Z2764,Z2764⟩⟩,⟨⟨Z292,(R Z4171 u84 84),(R Z7780 u52 52),Z292⟩,⟨Z1077,Z4996,Z1077,Z1077⟩,⟨(R u7 Z1986 7),(R Z5578 u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6860,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4486 u112 112),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R Z5130 u84 84),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5763,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3470,Z7077,Z3470,Z3470⟩⟩,⟨⟨Z641,(R Z4714 u124 124),Z641,Z641⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),Z5264,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z5991 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3696,Z7298,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3963 u120 120),(R Z7591 u28 28),(R u65 Z65 65)⟩,⟨(R Z885 u26 26),(R Z4899 u124 124),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5503 u120 120),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u127 Z2865 127),(R Z6779 u82 82),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z326 71),Z4235,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1132 7),(R Z5019 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2038,Z5668,Z2038,Z2038⟩,⟨Z3319,Z6894,Z3319,Z3319⟩⟩,⟨⟨Z493,(R Z4562 u112 112),Z493,Z493⟩,⟨Z1372,(R Z5159 u84 84),Z1372,Z1372⟩,⟨(R u108 Z2224 108),Z5790,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3521,Z7145,Z3521,Z3521⟩⟩,⟨⟨(R Z678 u46 46),(R Z4757 u84 84),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u65 Z1700 65),Z5288,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2551 121),Z6319,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3757,(R Z7404 u82 82),Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z158,Z4031,Z7642,Z158⟩,⟨Z961,Z4928,Z961,Z961⟩,⟨Z1885,Z5536,Z1885,Z1885⟩,⟨(R u57 Z2942 57),Z6807,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4353,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1172 71),(R (R Z5054 u120 120) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z5696 u124 124),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨Z3359,(R (R Z6957 u52 52) u82 82),Z3359,Z3359⟩⟩,⟨⟨Z546,(R Z4622 u112 112),Z546,Z546⟩,⟨Z1461,(R (R Z5185 u84 84) u124 124),Z1461,Z1461⟩,⟨(R Z2318 u46 46),Z5824,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3595,Z7195,Z3595,Z3595⟩⟩,⟨⟨(R u7 Z722 7),Z4803,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1734,Z5422,Z1734,Z1734⟩,⟨Z2633,(R Z6525 u52 52),Z2633,Z2633⟩,⟨Z3801,Z7441,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3854,(R Z7496 u82 82),(R u1 Z16 1)⟩,⟨(R u32 Z774 32),(R Z4846 u120 120),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1761,(R Z5462 u124 124),Z1761,Z1761⟩,⟨(R (R (R Z2717 u84 84) u120 120) u124 124),Z6733,(R (R (R Z2717 u84 84) u120 120) u124 124),(R (R (R Z2717 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4114 u124 124),(R Z7733 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1054,Z4970,Z1054,Z1054⟩,⟨(R (R Z1950 u46 46) u54 54),Z5561,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z3033 57),(R Z6840 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4414 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1250 57),(R Z5103 u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2128 121),Z5739,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3428,Z7042,Z3428,Z3428⟩⟩,⟨⟨Z605,Z4680,Z605,Z605⟩,⟨(R u32 Z1558 32),Z5231,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R Z2427 u63 63),(R Z5857 u120 120),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3651,(R (R Z7255 u28 28) u52 52),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3879,(R Z7549 u82 82),(R u1 Z36 1)⟩,⟨(R u1 Z827 1),(R Z4881 u124 124),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1797,(R Z5486 u124 124),Z1797,Z1797⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6754 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z296,Z4195,(R Z7801 u52 52),Z296⟩,⟨Z1082,(R Z5000 u124 124),Z1082,Z1082⟩,⟨(R u7 Z1995 7),(R (R Z5584 u120 120) u124 124),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),Z6866,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨(R u90 Z472 90),Z4500,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1341,(R (R Z5135 u84 84) u120 120),Z1341,Z1341⟩,⟨Z2207,(R Z5769 u112 112),Z2207,Z2207⟩,⟨Z3489,(R Z7090 u82 82),Z3489,Z3489⟩⟩,⟨⟨Z650,(R Z4733 u84 84),Z650,Z650⟩,⟨(R (R u32 (R Z1632 u28 28) 32) u64 64),Z5269,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R u32 (R Z1632 u28 28) 32) u64 64)⟩,⟨(R u57 Z2518 57),Z6043,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3712,Z7325,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3982,(R Z7603 u52 52),(R Z87 u82 82)⟩,⟨Z919,(R Z4910 u84 84),Z919,Z919⟩,⟨(R u108 Z1852 108),Z5522,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R Z2874 u120 120),Z6784,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4245 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),(R Z5037 u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2046,(R Z5678 u124 124),Z2046,Z2046⟩,⟨Z3327,Z6910,Z3327,Z3327⟩⟩,⟨⟨Z509,Z4576,Z509,Z509⟩,⟨Z1378,(R Z5168 u84 84),Z1378,Z1378⟩,⟨(R u108 Z2270 108),(R (R Z5800 u112 112) u124 124),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3531,Z7155,Z3531,Z3531⟩⟩,⟨⟨(R Z699 u94 94),Z4769,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1706,(R Z5294 u112 112),Z1706,Z1706⟩,⟨(R (R Z2582 u52 52) u54 54),Z6345,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3762,(R Z7413 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z164,(R Z4044 u124 124),(R Z7689 u28 28),Z164⟩,⟨(R Z968 u84 84),Z4933,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1903,(R Z5540 u124 124),Z1903,Z1903⟩,⟨(R u57 Z2947 57),Z6811,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4359 u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1189,(R Z5062 u84 84),Z1189,Z1189⟩,⟨(R u57 Z2089 57),(R (R Z5705 u120 120) u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3380,(R Z6969 u52 52),Z3380,Z3380⟩⟩,⟨⟨Z557,(R Z4638 u120 120),Z557,Z557⟩,⟨Z1472,Z5210,Z1472,Z1472⟩,⟨Z2334,(R Z5830 u124 124),Z2334,Z2334⟩,⟨Z3613,(R Z7208 u82 82),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z739 71),Z4809,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1740,Z5426,Z1740,Z1740⟩,⟨Z2640,(R (R Z6563 u28 28) u52 52),Z2640,Z2640⟩,⟨Z3809,(R Z7445 u28 28),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R Z7514 u82 82),(R u65 Z21 65)⟩,⟨Z780,Z4855,Z780,Z780⟩,⟨Z1767,Z5468,Z1767,Z1767⟩,⟨Z2735,Z6739,Z2735,Z2735⟩⟩,⟨⟨Z269,(R Z4130 u84 84),(R Z7745 u28 28),Z269⟩,⟨Z1064,Z4974,Z1064,Z1064⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5566 u112 112),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z6845 u28 28),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u65 Z431 65),Z4473,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5107 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5747 u120 120),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3445,Z7050,Z3445,Z3445⟩⟩,⟨⟨Z620,(R Z4686 u124 124),Z620,Z620⟩,⟨(R u127 Z1592 127),Z5250,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u127 Z2441 127),(R (R Z5866 u120 120) u124 124),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3663,Z7272,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3903 u84 84),(R Z7578 u28 28),(R u1 Z40 1)⟩,⟨(R u65 Z854 65),(R (R Z4886 u112 112) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1813,(R (R Z5492 u112 112) u124 124),Z1813,Z1813⟩,⟨Z2828,Z6761,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z317 7),Z4208,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1100 u54 54),Z5007,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u71 Z2016 71),Z5658,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u128 (R u127 Z3246 127) 128),(R Z6872 u52 52),(R u128 (R u127 Z3246 127) 128),(R u128 (R u127 Z3246 127) 128)⟩⟩,⟨⟨(R u90 Z480 90),Z4522,(R u90 Z480 90),(R u90 Z480 90)⟩,⟨Z1360,(R (R Z5145 u84 84) u120 120),Z1360,Z1360⟩,⟨(R Z2212 u44 44),Z5775,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3498,(R Z7105 u52 52),Z3498,Z3498⟩⟩,⟨⟨Z654,Z4739,Z654,Z654⟩,⟨(R u1 Z1674 1),(R Z5274 u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2535 121),Z6149,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3722,(R Z7355 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4004,Z7613,(R u7 (R u1 Z100 1) 7)⟩,⟨Z928,(R Z4917 u84 84),Z928,Z928⟩,⟨(R u108 Z1861 108),Z5527,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6788,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4322,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1149 7),Z5042,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2050,Z5683,Z2050,Z2050⟩,⟨Z3337,Z6923,Z3337,Z3337⟩⟩,⟨⟨Z518,(R Z4583 u124 124),Z518,Z518⟩,⟨Z1391,(R (R Z5173 u84 84) u112 112),Z1391,Z1391⟩,⟨(R (R (R u108 Z2289 108) u112 112) u124 124),(R Z5812 u124 124),(R (R (R u108 Z2289 108) u112 112) u124 124),(R (R (R u108 Z2289 108) u112 112) u124 124)⟩,⟨Z3572,(R Z7165 u52 52),Z3572,Z3572⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4776,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1720,(R Z5304 u120 120),Z1720,Z1720⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z6443 u52 52),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3780,(R Z7421 u52 52),Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z189,Z4074,Z7698,Z189⟩,⟨Z982,Z4954,Z982,Z982⟩,⟨Z1914,Z5545,Z1914,Z1914⟩,⟨(R u121 Z2957 121),(R Z6816 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4376,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u32 Z1197 32),(R Z5067 u84 84),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u57 Z2097 57),(R Z5714 u120 120),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3386,(R Z6982 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z575,(R Z4651 u112 112),Z575,Z575⟩,⟨(R (R Z1496 u94 94) u125 125),Z5217,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5838 u112 112),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3617,Z7220,Z3617,Z3617⟩⟩,⟨⟨(R u71 Z746 71),Z4815,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1746,Z5446,Z1746,Z1746⟩,⟨Z2646,Z6713,Z2646,Z2646⟩,⟨Z3827,(R (R Z7451 u28 28) u52 52),Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3832,Z7471,(R u1 Z5 1)⟩,⟨(R u32 Z761 32),(R Z4823 u120 120),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨Z1754,(R Z5452 u124 124),Z1754,Z1754⟩,⟨Z2662,(R Z6721 u28 28),Z2662,Z2662⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4086,Z7713,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1038,Z4960,Z1038,Z1038⟩,⟨Z1923,Z5551,Z1923,Z1923⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6831,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4392,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5092 u84 84),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u121 Z2115 121),Z5727,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3415,Z7002,Z3415,Z3415⟩⟩,⟨⟨(R u108 Z588 108),(R Z4659 u112 112),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u62 (R u32 Z1515 32) 62),Z5224,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨Z2402,(R (R Z5844 u112 112) u120 120),Z2402,Z2402⟩,⟨Z3632,Z7243,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3868,(R (R Z7526 u28 28) u82 82),(R u65 Z27 65)⟩,⟨(R (R Z808 u96 96) u112 112),Z4864,(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1787,Z5476,Z1787,Z1787⟩,⟨Z2757,Z6745,Z2757,Z2757⟩⟩,⟨⟨Z289,(R Z4154 u84 84),(R Z7754 u28 28),Z289⟩,⟨Z1074,Z4992,Z1074,Z1074⟩,⟨(R (R Z1976 u110 110) u118 118),Z5573,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6851,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z458,Z4482,Z458,Z458⟩,⟨(R u121 Z1279 121),(R (R Z5112 u84 84) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 Z2166 108),(R Z5758 u120 120),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3456,(R Z7072 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z631,(R Z4699 u120 120),Z631,Z631⟩,⟨(R u32 Z1614 32),Z5259,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2463,Z5971,Z2463,Z2463⟩,⟨Z3677,Z7284,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3939,Z7587,(R u1 Z45 1)⟩,⟨Z877,(R Z4892 u124 124),Z877,Z877⟩,⟨Z1822,Z5499,Z1822,Z1822⟩,⟨(R Z2850 u63 63),Z6772,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z322 71),Z4222,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5016,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2030,(R Z5665 u112 112),Z2030,Z2030⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z6883 u52 52),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u90 Z485 90),Z4554,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1368,(R Z5153 u84 84),Z1368,Z1368⟩,⟨(R u108 Z2221 108),(R Z5784 u124 124),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3512,(R Z7130 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z664,(R Z4753 u84 84),Z664,Z664⟩,⟨(R u65 Z1694 65),(R Z5283 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2547 121),Z6299,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3739,(R Z7398 u82 82),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4024 u112 112),(R Z7625 u52 52),(R u71 (R u65 Z127 65) 71)⟩,⟨Z941,Z4925,Z941,Z941⟩,⟨Z1873,Z5533,Z1873,Z1873⟩,⟨(R u57 Z2939 57),(R Z6799 u82 82),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4338,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1167 71),(R Z5049 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2077 u112 112) u120 120),Z5693,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨Z3353,Z6941,Z3353,Z3353⟩⟩,⟨⟨Z540,(R Z4610 u120 120),Z540,Z540⟩,⟨Z1447,(R (R Z5180 u84 84) u120 120),Z1447,Z1447⟩,⟨Z2295,(R (R Z5820 u112 112) u120 120),Z2295,Z2295⟩,⟨Z3591,Z7191,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z716 7),(R Z4782 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1730,Z5419,Z1730,Z1730⟩,⟨Z2613,Z6509,Z2613,Z2613⟩,⟨Z3787,Z7437,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3839,(R Z7490 u82 82),(R u1 Z13 1)⟩,⟨(R u32 Z770 32),(R Z4842 u112 112),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1758,Z5459,Z1758,Z1758⟩,⟨Z2695,Z6728,Z2695,Z2695⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4106,Z7724,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1049,Z4967,Z1049,Z1049⟩,⟨Z1937,(R Z5557 u124 124),Z1937,Z1937⟩,⟨(R u57 Z3021 57),(R Z6837 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4408,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R Z5098 u84 84),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨(R u121 Z2123 121),(R Z5733 u112 112),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3424,Z7028,Z3424,Z3424⟩⟩,⟨⟨Z593,(R (R Z4666 u112 112) u124 124),Z593,Z593⟩,⟨(R u32 Z1554 32),(R Z5228 u112 112),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2408,(R (R (R Z5850 u112 112) u120 120) u124 124),Z2408,Z2408⟩,⟨Z3645,(R Z7250 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3876,(R Z7541 u82 82),(R u65 Z32 65)⟩,⟨(R u1 Z817 1),(R Z4876 u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1793,Z5482,Z1793,Z1793⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6750 u82 82),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z293,(R (R Z4178 u84 84) u120 120),(R Z7789 u52 52),Z293⟩,⟨Z1078,Z4997,Z1078,Z1078⟩,⟨(R u7 Z1987 7),(R Z5579 u124 124),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6861 u52 52),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z465 u26 26),Z4490,(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5131 u84 84) u112 112),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2189,Z5764,Z2189,Z2189⟩,⟨Z3471,Z7079,Z3471,Z3471⟩⟩,⟨⟨Z644,(R Z4716 u124 124),Z644,Z644⟩,⟨(R (R u32 (R Z1629 u28 28) 32) u64 64),(R Z5265 u120 120),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R u32 (R Z1629 u28 28) 32) u64 64)⟩,⟨Z2507,Z6001,Z2507,Z2507⟩,⟨Z3707,Z7300,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3967 u124 124),(R Z7592 u28 28),(R u65 Z66 65)⟩,⟨Z887,(R (R Z4901 u120 120) u124 124),Z887,Z887⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5504 u124 124),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u127 Z2866 127),Z6780,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z327 71),Z4238,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1135 7),(R Z5027 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2041,(R Z5669 u120 120),Z2041,Z2041⟩,⟨Z3321,Z6896,Z3321,Z3321⟩⟩,⟨⟨Z496,(R Z4563 u112 112),Z496,Z496⟩,⟨Z1373,(R (R Z5163 u84 84) u124 124),Z1373,Z1373⟩,⟨(R u108 Z2225 108),Z5792,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3522,Z7147,Z3522,Z3522⟩⟩,⟨⟨Z679,(R (R Z4761 u84 84) u112 112),Z679,Z679⟩,⟨(R u65 Z1701 65),(R Z5289 u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2556,Z6323,Z2556,Z2556⟩,⟨Z3758,(R Z7406 u82 82),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z161,Z4033,(R Z7645 u28 28),Z161⟩,⟨(R Z964 u84 84),(R Z4930 u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1893,Z5537,Z1893,Z1893⟩,⟨(R u57 Z2943 57),(R Z6808 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4354,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1174 71),(R Z5058 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z5700 u124 124),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨Z3372,Z6960,Z3372,Z3372⟩⟩,⟨⟨Z547,(R Z4623 u112 112),Z547,Z547⟩,⟨Z1469,(R (R Z5188 u84 84) u124 124),Z1469,Z1469⟩,⟨(R Z2319 u46 46),(R Z5825 u120 120),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3596,Z7197,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z723 7),(R Z4806 u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1735,Z5423,Z1735,Z1735⟩,⟨(R Z2634 u52 52),(R Z6527 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3803,(R Z7442 u52 52),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3858,(R (R Z7499 u52 52) u82 82),(R u1 Z17 1)⟩,⟨(R u32 Z775 32),(R Z4847 u124 124),(R u32 Z775 32),(R u32 Z775 32)⟩,⟨Z1762,Z5465,Z1762,Z1762⟩,⟨(R (R (R Z2718 u84 84) u120 120) u124 124),Z6735,(R (R (R Z2718 u84 84) u120 120) u124 124),(R (R (R Z2718 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z247,(R Z4116 u124 124),(R Z7734 u28 28),Z247⟩,⟨Z1056,Z4971,Z1056,Z1056⟩,⟨Z1951,Z5562,Z1951,Z1951⟩,⟨(R u57 Z3034 57),(R Z6841 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4416 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1251 57),(R Z5104 u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2131,(R Z5741 u124 124),Z2131,Z2131⟩,⟨Z3430,(R Z7043 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z609,(R Z4682 u120 120),Z609,Z609⟩,⟨(R u32 Z1559 32),(R Z5232 u120 120),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2438,(R Z5858 u124 124),Z2438,Z2438⟩,⟨Z3656,Z7260,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,(R (R Z7550 u52 52) u82 82),(R u1 Z37 1)⟩,⟨(R u65 Z849 65),(R Z4883 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1799,(R Z5488 u112 112),Z1799,Z1799⟩,⟨(R Z2771 u125 125),Z6756,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z298,Z4196,(R Z7810 u52 52),Z298⟩,⟨Z1087,Z5002,Z1087,Z1087⟩,⟨(R u7 Z1996 7),Z5653,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u128 (R u127 Z3242 127) 128),(R Z6867 u52 52),(R u128 (R u127 Z3242 127) 128),(R u128 (R u127 Z3242 127) 128)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4502 u120 120),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1353,(R (R Z5136 u84 84) u124 124),Z1353,Z1353⟩,⟨Z2208,(R Z5770 u112 112),Z2208,Z2208⟩,⟨Z3491,Z7096,Z3491,Z3491⟩⟩,⟨⟨Z651,Z4734,Z651,Z651⟩,⟨(R u1 Z1663 1),(R Z5270 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2521 57),Z6073,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3713,Z7332,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z88,Z3990,Z7605,Z88⟩,⟨Z922,(R Z4911 u84 84),Z922,Z922⟩,⟨(R u108 Z1855 108),Z5524,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2888,Z6785,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z331 71),(R Z4246 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1145 7),(R Z5038 u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2047,(R Z5680 u112 112),Z2047,Z2047⟩,⟨Z3328,Z6912,Z3328,Z3328⟩⟩,⟨⟨Z512,(R Z4578 u120 120),Z512,Z512⟩,⟨Z1379,(R (R Z5169 u84 84) u120 120),Z1379,Z1379⟩,⟨(R u108 Z2272 108),Z5803,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3534,(R Z7156 u52 52),Z3534,Z3534⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4770,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1712,(R (R Z5296 u112 112) u124 124),Z1712,Z1712⟩,⟨(R Z2585 u54 54),Z6405,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3763,Z7415,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z166,(R Z4050 u84 84),(R Z7690 u28 28),Z166⟩,⟨Z971,(R Z4934 u120 120),Z971,Z971⟩,⟨Z1905,Z5542,Z1905,Z1905⟩,⟨(R u57 Z2948 57),Z6812,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4361 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u32 Z1191 32),(R Z5063 u84 84),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u57 Z2091 57),Z5709,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3382,Z6975,Z3382,Z3382⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4644 u124 124),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1485,Z5212,Z1485,Z1485⟩,⟨Z2336,(R Z5832 u120 120),Z2336,Z2336⟩,⟨Z3614,(R Z7210 u82 82),Z3614,Z3614⟩⟩,⟨⟨(R u71 Z740 71),(R Z4810 u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1741,Z5427,Z1741,Z1741⟩,⟨Z2643,(R Z6623 u52 52),Z2643,Z2643⟩,⟨Z3818,(R Z7446 u28 28),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3862,(R Z7515 u82 82),(R u65 Z22 65)⟩,⟨Z785,(R Z4857 u124 124),Z785,Z785⟩,⟨Z1768,Z5469,Z1768,Z1768⟩,⟨(R Z2740 u54 54),Z6740,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨Z270,(R Z4134 u84 84),(R (R Z7746 u28 28) u52 52),Z270⟩,⟨Z1067,Z4975,Z1067,Z1067⟩,⟨(R Z1972 u110 110),(R Z5567 u112 112),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z3058 121),(R (R Z6846 u28 28) u52 52),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z436,Z4474,Z436,Z436⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5108 u84 84) u112 112),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5748 u124 124),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3446,Z7055,Z3446,Z3446⟩⟩,⟨⟨Z621,(R Z4687 u124 124),Z621,Z621⟩,⟨(R u127 Z1594 127),(R Z5251 u112 112),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u127 Z2443 127),(R (R Z5869 u120 120) u124 124),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3665,Z7273,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3915,Z7581,(R u1 Z41 1)⟩,⟨(R u65 Z856 65),(R (R Z4887 u112 112) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1814,Z5494,Z1814,Z1814⟩,⟨Z2829,(R Z6762 u52 52),Z2829,Z2829⟩⟩,⟨⟨(R u71 Z318 71),Z4210,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1102 u54 54),Z5008,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u71 Z2018 71),Z5659,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u128 (R u127 Z3247 127) 128),Z6875,(R u128 (R u127 Z3247 127) 128),(R u128 (R u127 Z3247 127) 128)⟩⟩,⟨⟨Z481,(R Z4526 u112 112),Z481,Z481⟩,⟨Z1361,(R (R Z5146 u84 84) u124 124),Z1361,Z1361⟩,⟨(R u108 Z2216 108),(R Z5776 u120 120),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3500,Z7111,Z3500,Z3500⟩⟩,⟨⟨Z655,(R Z4744 u112 112),Z655,Z655⟩,⟨(R u1 Z1675 1),(R Z5275 u124 124),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2538 121),Z6151,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3733,Z7370,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4010,Z7615,(R u7 (R u1 Z101 1) 7)⟩,⟨Z932,(R (R Z4918 u84 84) u120 120),Z932,Z932⟩,⟨(R u108 Z1862 108),Z5528,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6790,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4329,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1158 71),Z5043,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2052,(R Z5684 u120 120),Z2052,Z2052⟩,⟨Z3339,Z6925,Z3339,Z3339⟩⟩,⟨⟨Z519,(R Z4594 u112 112),Z519,Z519⟩,⟨Z1392,(R (R Z5174 u84 84) u112 112),Z1392,Z1392⟩,⟨(R (R (R u108 Z2291 108) u112 112) u124 124),(R (R Z5814 u120 120) u124 124),(R (R (R u108 Z2291 108) u112 112) u124 124),(R (R (R u108 Z2291 108) u112 112) u124 124)⟩,⟨Z3574,(R Z7178 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z707 7),(R Z4777 u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1723,(R Z5305 u124 124),Z1723,Z1723⟩,⟨(R (R (R Z2608 u82 82) u118 118) u122 122),(R Z6493 u28 28),(R (R (R Z2608 u82 82) u118 118) u122 122),(R (R (R Z2608 u82 82) u118 118) u122 122)⟩,⟨Z3782,Z7423,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4076,Z7705,(R Z190 u84 84)⟩,⟨(R (R Z992 u28 28) u52 52),Z4955,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1919,Z5546,Z1919,Z1919⟩,⟨(R u121 Z2961 121),Z6821,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4377,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u32 Z1199 32),(R Z5069 u84 84),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u57 Z2099 57),(R Z5715 u124 124),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3388,Z6985,Z3388,Z3388⟩⟩,⟨⟨(R u108 Z582 108),(R Z4654 u112 112),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5218,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5839 u112 112),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3618,Z7222,Z3618,Z3618⟩⟩,⟨⟨(R u71 Z748 71),Z4817,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1750,Z5448,Z1750,Z1750⟩,⟨Z2651,Z6715,Z2651,Z2651⟩,⟨Z3828,Z7454,Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3833,(R Z7472 u52 52),(R u1 Z6 1)⟩,⟨Z762,(R Z4824 u124 124),Z762,Z762⟩,⟨Z1755,Z5454,Z1755,Z1755⟩,⟨Z2663,Z6723,Z2663,Z2663⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4094 u112 112),(R Z7716 u52 52),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1041,Z4962,Z1041,Z1041⟩,⟨Z1924,(R Z5552 u112 112),Z1924,Z1924⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6832,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4394 u112 112),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R Z5093 u84 84),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R u121 Z2117 121),Z5728,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3417,Z7004,Z3417,Z3417⟩⟩,⟨⟨(R u108 Z590 108),(R (R Z4662 u112 112) u120 120),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u62 (R u32 Z1516 32) 62),Z5225,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨Z2403,(R (R Z5845 u112 112) u124 124),Z2403,Z2403⟩,⟨Z3633,(R Z7246 u52 52),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3873,(R (R (R Z7529 u28 28) u52 52) u82 82),(R u65 Z29 65)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z4866 u124 124),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1788,Z5477,Z1788,Z1788⟩,⟨Z2758,(R Z6746 u52 52),Z2758,Z2758⟩⟩,⟨⟨Z290,(R (R Z4162 u84 84) u112 112),Z7776,Z290⟩,⟨Z1075,Z4994,Z1075,Z1075⟩,⟨(R u7 Z1981 7),(R Z5574 u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6854 u52 52),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R Z461 u26 26),Z4483,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u121 Z1280 121),(R (R Z5113 u84 84) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2171,(R Z5759 u124 124),Z2171,Z2171⟩,⟨Z3458,Z7073,Z3458,Z3458⟩⟩,⟨⟨Z632,(R Z4702 u124 124),Z632,Z632⟩,⟨(R u32 Z1620 32),Z5260,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5987,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3679,(R Z7285 u52 52),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3947 u112 112),(R Z7589 u28 28),(R u65 Z62 65)⟩,⟨Z880,(R Z4896 u124 124),Z880,Z880⟩,⟨Z1825,(R Z5500 u120 120),Z1825,Z1825⟩,⟨(R Z2851 u63 63),Z6774,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4226 u112 112),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),Z5017,(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨Z2035,Z5666,Z2035,Z2035⟩,⟨Z3317,Z6888,Z3317,Z3317⟩⟩,⟨⟨(R u90 Z486 90),Z4558,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1369,(R (R Z5155 u84 84) u124 124),Z1369,Z1369⟩,⟨(R u108 Z2222 108),(R (R Z5786 u120 120) u124 124),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3517,(R Z7132 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R Z675 u46 46),(R Z4754 u84 84),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u65 Z1695 65),(R Z5285 u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2548 121),Z6305,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3754,(R Z7400 u82 82),Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z155,Z4026,Z7636,Z155⟩,⟨Z943,Z4926,Z943,Z943⟩,⟨Z1879,Z5534,Z1879,Z1879⟩,⟨(R u57 Z2940 57),(R (R Z6804 u52 52) u82 82),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4342 u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1169 71),(R Z5051 u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2078 u112 112),Z5694,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3355,(R Z6952 u82 82),Z3355,Z3355⟩⟩,⟨⟨Z541,(R Z4614 u124 124),Z541,Z541⟩,⟨Z1449,(R (R Z5181 u84 84) u124 124),Z1449,Z1449⟩,⟨Z2306,(R (R Z5821 u112 112) u124 124),Z2306,Z2306⟩,⟨Z3593,(R Z7192 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z719 7),Z4801,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1731,Z5420,Z1731,Z1731⟩,⟨Z2629,Z6513,Z2629,Z2629⟩,⟨Z3789,Z7438,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3840,(R (R Z7491 u28 28) u82 82),(R u1 Z14 1)⟩,⟨Z771,Z4843,Z771,Z771⟩,⟨Z1759,Z5460,Z1759,Z1759⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z6729 u52 52),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4110 u120 120),(R Z7725 u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1051,Z4968,Z1051,Z1051⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5559 u112 112),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z3022 57),Z6838,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4409 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,(R (R Z5099 u84 84) u120 120),Z1235,Z1235⟩,⟨(R u121 Z2125 121),(R Z5734 u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3425,Z7030,Z3425,Z3425⟩⟩,⟨⟨Z599,(R (R Z4667 u112 112) u124 124),Z599,Z599⟩,⟨(R u32 Z1555 32),Z5229,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2423,(R Z5854 u120 120),Z2423,Z2423⟩,⟨Z3647,(R Z7252 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3877,(R Z7546 u82 82),(R u65 Z33 65)⟩,⟨(R u1 Z823 1),Z4877,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1794,Z5484,Z1794,Z1794⟩,⟨(R (R Z2767 u118 118) u125 125),Z6751,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z294,(R (R Z4182 u84 84) u124 124),Z7798,Z294⟩,⟨Z1079,Z4998,Z1079,Z1079⟩,⟨(R u7 Z1990 7),(R Z5581 u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6863,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u90 Z469 90),Z4494,(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R Z5132 u84 84),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨Z2202,(R Z5766 u124 124),Z2202,Z2202⟩,⟨Z3472,(R Z7080 u52 52),Z3472,Z3472⟩⟩,⟨⟨Z646,(R (R Z4722 u120 120) u124 124),Z646,Z646⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5266 u124 124),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u57 Z2509 57),Z6003,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3708,Z7302,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3974,(R (R Z7595 u28 28) u52 52),(R u65 Z68 65)⟩,⟨(R Z888 u26 26),(R Z4904 u84 84),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u108 Z1846 108),(R (R Z5506 u120 120) u124 124),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u127 Z2868 127),Z6782,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4242 u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1137 7),(R Z5034 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2042,(R Z5670 u124 124),Z2042,Z2042⟩,⟨Z3323,Z6902,Z3323,Z3323⟩⟩,⟨⟨Z499,Z4570,Z499,Z499⟩,⟨Z1375,(R (R Z5165 u84 84) u112 112),Z1375,Z1375⟩,⟨Z2226,(R Z5794 u124 124),Z2226,Z2226⟩,⟨Z3524,Z7152,Z3524,Z3524⟩⟩,⟨⟨Z680,(R Z4764 u84 84),Z680,Z680⟩,⟨(R u65 Z1703 65),(R Z5290 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,Z6331,Z2560,Z2560⟩,⟨Z3759,(R (R Z7409 u52 52) u82 82),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z162,(R Z4038 u120 120),Z7667,Z162⟩,⟨(R Z966 u84 84),Z4931,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1900,Z5538,Z1900,Z1900⟩,⟨(R u57 Z2944 57),Z6809,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4355,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1182,(R Z5059 u84 84),Z1182,Z1182⟩,⟨Z2083,(R Z5702 u120 120),Z2083,Z2083⟩,⟨Z3373,Z6964,Z3373,Z3373⟩⟩,⟨⟨Z548,Z4631,Z548,Z548⟩,⟨Z1470,(R (R (R Z5190 u84 84) u120 120) u124 124),Z1470,Z1470⟩,⟨(R Z2320 u46 46),(R Z5826 u124 124),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3609,Z7199,Z3609,Z3609⟩⟩,⟨⟨(R u7 Z725 7),Z4807,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1736,(R Z5424 u112 112),Z1736,Z1736⟩,⟨(R Z2635 u52 52),(R Z6539 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3805,Z7443,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3859,(R (R Z7510 u52 52) u82 82),(R u1 Z18 1)⟩,⟨(R u32 Z777 32),(R Z4852 u112 112),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1763,(R Z5466 u112 112),Z1763,Z1763⟩,⟨Z2719,Z6737,Z2719,Z2719⟩⟩,⟨⟨Z267,(R Z4122 u84 84),(R Z7741 u28 28),Z267⟩,⟨Z1058,(R Z4972 u112 112),Z1058,Z1058⟩,⟨Z1957,(R Z5563 u120 120),Z1957,Z1957⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z6842 u28 28),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u65 Z428 65),Z4470,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5105 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2136,Z5743,Z2136,Z2136⟩,⟨Z3437,Z7046,Z3437,Z3437⟩⟩,⟨⟨Z615,(R Z4684 u120 120),Z615,Z615⟩,⟨Z1564,(R Z5233 u124 124),Z1564,Z1564⟩,⟨(R u127 Z2439 127),(R (R Z5860 u120 120) u124 124),(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3658,Z7265,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3895,Z7572,(R u1 Z38 1)⟩,⟨(R u65 Z851 65),(R Z4884 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1805,(R Z5490 u112 112),Z1805,Z1805⟩,⟨Z2825,Z6757,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z314 7),Z4197,(R Z7825 u52 52),(R u7 Z314 7)⟩,⟨Z1088,Z5003,Z1088,Z1088⟩,⟨(R u71 Z2007 71),Z5655,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u128 (R u127 Z3244 127) 128),Z6868,(R u128 (R u127 Z3244 127) 128),(R u128 (R u127 Z3244 127) 128)⟩⟩,⟨⟨(R u90 Z478 90),(R Z4506 u124 124),(R u90 Z478 90),(R u90 Z478 90)⟩,⟨Z1355,(R (R Z5141 u84 84) u112 112),Z1355,Z1355⟩,⟨Z2209,(R (R Z5771 u112 112) u120 120),Z2209,Z2209⟩,⟨Z3493,Z7100,Z3493,Z3493⟩⟩,⟨⟨Z652,Z4736,Z652,Z652⟩,⟨(R u1 Z1668 1),Z5271,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2522 57),Z6075,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3716,Z7346,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3994,Z7607,(R u7 (R u1 Z89 1) 7)⟩,⟨Z924,(R (R Z4914 u84 84) u112 112),Z924,Z924⟩,⟨(R u108 Z1858 108),(R Z5525 u112 112),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6786,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4248 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1146 7),(R (R Z5039 u112 112) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2048,Z5681,Z2048,Z2048⟩,⟨Z3333,Z6919,Z3333,Z3333⟩⟩,⟨⟨Z514,(R Z4581 u124 124),Z514,Z514⟩,⟨Z1388,(R (R Z5170 u84 84) u124 124),Z1388,Z1388⟩,⟨(R u108 Z2277 108),(R Z5805 u124 124),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3547,Z7157,Z3547,Z3547⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4774,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1717,Z5299,Z1717,Z1717⟩,⟨(R (R Z2586 u52 52) u54 54),Z6407,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3776,Z7416,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z182,Z4056,(R Z7692 u28 28),Z182⟩,⟨Z973,(R Z4935 u124 124),Z973,Z973⟩,⟨Z1908,Z5543,Z1908,Z1908⟩,⟨(R u121 Z2955 121),Z6813,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4362 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u32 Z1193 32),(R Z5065 u84 84),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u57 Z2093 57),Z5711,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3384,Z6976,Z3384,Z3384⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4649 u112 112),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1487,(R Z5215 u112 112),Z1487,Z1487⟩,⟨Z2339,(R Z5833 u124 124),Z2339,Z2339⟩,⟨Z3615,Z7216,Z3615,Z3615⟩⟩,⟨⟨(R u71 Z742 71),(R Z4811 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1743,(R Z5428 u120 120),Z1743,Z1743⟩,⟨Z2644,Z6653,Z2644,Z2644⟩,⟨Z3823,(R Z7448 u28 28),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3863,(R Z7517 u82 82),(R u65 Z23 65)⟩,⟨Z795,Z4860,Z795,Z795⟩,⟨Z1770,(R Z5470 u120 120),Z1770,Z1770⟩,⟨(R Z2741 u54 54),Z6741,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨Z286,(R Z4142 u84 84),(R Z7748 u28 28),Z286⟩,⟨Z1070,(R Z4976 u120 120),Z1070,Z1070⟩,⟨(R Z1973 u118 118),(R Z5568 u112 112),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z3059 121),(R Z6847 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z440,Z4475,Z440,Z440⟩,⟨(R u121 Z1274 121),(R Z5109 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2161 u46 46),(R (R Z5750 u120 120) u124 124),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3451,Z7059,Z3451,Z3451⟩⟩,⟨⟨Z625,(R Z4688 u124 124),Z625,Z625⟩,⟨(R u127 Z1597 127),Z5252,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u127 Z2444 127),Z5957,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3672,Z7275,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3927,Z7583,(R u1 Z42 1)⟩,⟨(R Z859 u82 82),Z4889,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1817,Z5495,Z1817,Z1817⟩,⟨Z2831,Z6764,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z319 71),Z4213,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1105,(R Z5010 u124 124),Z1105,Z1105⟩,⟨(R u71 Z2019 71),(R Z5660 u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 Z3255 127),(R Z6876 u52 52),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u90 Z482 90),Z4535,(R u90 Z482 90),(R u90 Z482 90)⟩,⟨(R Z1363 u28 28),(R Z5149 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2217 108),(R Z5777 u124 124),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3501,Z7121,Z3501,Z3501⟩⟩,⟨⟨Z657,Z4745,Z657,Z657⟩,⟨Z1680,Z5277,Z1680,Z1680⟩,⟨(R u121 Z2541 121),Z6175,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3735,Z7377,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4014,(R Z7616 u52 52),(R u71 (R u65 Z115 65) 71)⟩,⟨Z935,(R (R Z4919 u84 84) u124 124),Z935,Z935⟩,⟨(R u108 Z1864 108),(R Z5529 u120 120),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u57 Z2935 57),(R Z6791 u52 52),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4330,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1161 71),(R Z5044 u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2053,(R Z5685 u124 124),Z2053,Z2053⟩,⟨Z3341,Z6933,Z3341,Z3341⟩⟩,⟨⟨Z529,Z4598,Z529,Z529⟩,⟨Z1393,(R (R (R Z5175 u84 84) u112 112) u120 120),Z1393,Z1393⟩,⟨(R (R u108 Z2292 108) u124 124),(R Z5817 u112 112),(R (R u108 Z2292 108) u124 124),(R (R u108 Z2292 108) u124 124)⟩,⟨Z3575,Z7181,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z710 7),Z4778,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1724,(R Z5307 u120 120),Z1724,Z1724⟩,⟨(R (R Z2610 u82 82) u122 122),(R Z6495 u28 28),(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩,⟨Z3783,Z7427,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4078,Z7707,(R Z191 u84 84)⟩,⟨(R (R Z996 u28 28) u52 52),Z4956,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1920,Z5547,Z1920,Z1920⟩,⟨(R u121 Z2962 121),Z6822,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4379,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1200 32),(R (R Z5071 u84 84) u124 124),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u57 Z2100 57),Z5721,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3390,(R Z6990 u52 52),Z3390,Z3390⟩⟩,⟨⟨(R u108 Z585 108),(R Z4655 u112 112),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u62 (R u32 Z1504 32) 62),(R Z5219 u120 120),(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z5840 u112 112) u120 120),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3619,(R Z7225 u52 52),Z3619,Z3619⟩⟩,⟨⟨(R u71 Z749 71),(R Z4819 u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1751,Z5449,Z1751,Z1751⟩,⟨Z2655,Z6716,Z2655,Z2655⟩,⟨Z3829,Z7461,Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3835,Z7474,(R u1 Z7 1)⟩,⟨(R u32 Z764 32),Z4838,(R u32 Z764 32),(R u32 Z764 32)⟩,⟨Z1756,Z5456,Z1756,Z1756⟩,⟨Z2664,Z6724,Z2664,Z2664⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4098,Z7717,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1044,(R Z4963 u120 120),Z1044,Z1044⟩,⟨Z1925,Z5553,Z1925,Z1925⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6834,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z402 1),Z4403,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5095 u84 84) u112 112),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u121 Z2119 121),(R Z5729 u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3418,Z7017,Z3418,Z3418⟩⟩,⟨⟨(R u108 Z591 108),(R (R Z4663 u112 112) u120 120),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u62 Z1520 62),Z5226,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2405,(R (R Z5847 u112 112) u120 120),Z2405,Z2405⟩,⟨Z3642,(R Z7248 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3874,(R Z7532 u82 82),(R u65 Z30 65)⟩,⟨(R (R Z810 u96 96) u112 112),(R Z4869 u112 112),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1790,(R Z5478 u120 120),Z1790,Z1790⟩,⟨Z2761,Z6747,Z2761,Z2761⟩⟩,⟨⟨Z291,(R Z4170 u84 84),Z7777,Z291⟩,⟨Z1076,(R Z4995 u112 112),Z1076,Z1076⟩,⟨(R u7 Z1984 7),(R Z5575 u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z6858,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z462,Z4484,Z462,Z462⟩,⟨(R u90 Z1317 90),(R Z5129 u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u108 Z2177 108),Z5762,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3469,Z7075,Z3469,Z3469⟩⟩,⟨⟨Z635,(R Z4703 u124 124),Z635,Z635⟩,⟨(R u32 (R Z1627 u28 28) 32),Z5263,(R u32 (R Z1627 u28 28) 32),(R u32 (R Z1627 u28 28) 32)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z5989 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3689,Z7294,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3955,(R Z7590 u28 28),(R u65 Z63 65)⟩,⟨Z883,(R Z4898 u120 120),Z883,Z883⟩,⟨Z1831,(R Z5501 u124 124),Z1831,Z1831⟩,⟨(R u127 Z2862 127),(R Z6777 u52 52),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z325 71),Z4234,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),(R Z5018 u120 120),(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,⟨Z2036,Z5667,Z2036,Z2036⟩,⟨Z3318,Z6892,Z3318,Z3318⟩⟩,⟨⟨Z488,(R Z4561 u112 112),Z488,Z488⟩,⟨Z1370,(R (R Z5158 u84 84) u112 112),Z1370,Z1370⟩,⟨(R u108 Z2223 108),(R Z5789 u112 112),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3519,Z7138,Z3519,Z3519⟩⟩,⟨⟨(R Z676 u46 46),(R Z4756 u84 84),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u65 Z1698 65),Z5286,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2550 121),Z6307,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3756,(R Z7403 u82 82),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z156,Z4030,(R Z7641 u52 52),Z156⟩,⟨Z958,Z4927,Z958,Z958⟩,⟨Z1883,(R Z5535 u112 112),Z1883,Z1883⟩,⟨(R u57 Z2941 57),Z6806,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4351,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1171 71),(R Z5052 u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z5695 u120 120),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨Z3357,(R Z6954 u82 82),Z3357,Z3357⟩⟩,⟨⟨Z545,(R Z4621 u112 112),Z545,Z545⟩,⟨Z1450,(R (R Z5184 u84 84) u120 120),Z1450,Z1450⟩,⟨(R Z2316 u46 46),Z5823,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3594,Z7194,Z3594,Z3594⟩⟩,⟨⟨(R u7 Z720 7),Z4802,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1732,Z5421,Z1732,Z1732⟩,⟨Z2632,Z6523,Z2632,Z2632⟩,⟨Z3792,Z7439,Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3841,(R Z7494 u82 82),(R u1 Z15 1)⟩,⟨Z773,Z4844,Z773,Z773⟩,⟨Z1760,(R Z5461 u120 120),Z1760,Z1760⟩,⟨(R (R (R Z2714 u84 84) u120 120) u124 124),Z6731,(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4111 u120 120),(R Z7732 u52 52),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1053,Z4969,Z1053,Z1053⟩,⟨(R (R Z1948 u46 46) u54 54),Z5560,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z3032 57),(R Z6839 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4410 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),(R (R Z5100 u84 84) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2126 121),(R (R Z5736 u112 112) u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3427,Z7038,Z3427,Z3427⟩⟩,⟨⟨Z602,Z4675,Z602,Z602⟩,⟨(R u32 Z1556 32),Z5230,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R Z2426 u63 63),(R Z5855 u124 124),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3649,(R Z7254 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3878,(R Z7547 u82 82),(R u65 Z34 65)⟩,⟨(R u1 Z825 1),(R Z4880 u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1796,(R Z5485 u120 120),Z1796,Z1796⟩,⟨(R (R Z2769 u118 118) u125 125),Z6753,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z295,(R (R Z4184 u84 84) u124 124),Z7800,Z295⟩,⟨Z1081,(R Z4999 u120 120),Z1081,Z1081⟩,⟨(R u7 Z1993 7),(R Z5582 u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z3183 62),Z6864,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z470,Z4495,Z470,Z470⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R Z5134 u84 84),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨Z2204,(R Z5768 u112 112),Z2204,Z2204⟩,⟨Z3488,(R Z7088 u82 82),Z3488,Z3488⟩⟩,⟨⟨Z647,(R (R Z4724 u120 120) u124 124),Z647,Z647⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),Z5268,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨(R u57 Z2512 57),Z6041,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3710,(R Z7305 u52 52),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3978 u84 84),Z7598,(R u65 Z70 65)⟩,⟨Z917,(R Z4907 u84 84),Z917,Z917⟩,⟨Z1847,Z5521,Z1847,Z1847⟩,⟨(R u127 Z2869 127),(R Z6783 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4244 u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1139 7),(R Z5036 u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2044,(R Z5677 u120 120),Z2044,Z2044⟩,⟨Z3326,(R Z6907 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z503,Z4571,Z503,Z503⟩,⟨Z1376,(R Z5166 u84 84),Z1376,Z1376⟩,⟨Z2241,(R Z5798 u112 112),Z2241,Z2241⟩,⟨Z3528,Z7153,Z3528,Z3528⟩⟩,⟨⟨Z683,(R (R Z4766 u84 84) u124 124),Z683,Z683⟩,⟨(R u65 Z1704 65),(R Z5292 u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z6343 u52 52),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3760,Z7412,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z163,(R Z4042 u124 124),Z7668,Z163⟩,⟨(R Z967 u84 84),Z4932,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1902,(R Z5539 u120 120),Z1902,Z1902⟩,⟨(R u57 Z2945 57),Z6810,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4357 u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u32 Z1187 32),(R Z5061 u84 84),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u57 Z2086 57),(R Z5703 u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3375,Z6966,Z3375,Z3375⟩⟩,⟨⟨Z551,Z4634,Z551,Z551⟩,⟨Z1471,Z5208,Z1471,Z1471⟩,⟨Z2332,(R Z5829 u120 120),Z2332,Z2332⟩,⟨Z3610,(R Z7200 u52 52),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z733 71),Z4808,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1739,Z5425,Z1739,Z1739⟩,⟨(R Z2637 u52 52),(R (R Z6561 u28 28) u52 52),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3806,(R Z7444 u28 28),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,(R (R Z7512 u28 28) u82 82),(R u65 Z19 65)⟩,⟨(R u32 Z778 32),Z4854,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1764,Z5467,Z1764,Z1764⟩,⟨Z2731,(R Z6738 u28 28),Z2731,Z2731⟩⟩,⟨⟨Z268,(R Z4124 u84 84),(R Z7743 u28 28),Z268⟩,⟨Z1062,Z4973,Z1062,Z1062⟩,⟨Z1963,(R Z5564 u124 124),Z1963,Z1963⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z6843 u28 28),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u65 Z430 65),Z4472,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5106 u84 84),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2145,(R Z5745 u124 124),Z2145,Z2145⟩,⟨Z3441,Z7048,Z3441,Z3441⟩⟩,⟨⟨Z618,(R Z4685 u124 124),Z618,Z618⟩,⟨(R Z1579 u63 63),Z5248,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2440,(R Z5864 u124 124),Z2440,Z2440⟩,⟨Z3661,Z7267,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3899,(R Z7576 u52 52),(R u1 Z39 1)⟩,⟨(R u65 Z853 65),(R Z4885 u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1808,(R (R Z5491 u112 112) u120 120),Z1808,Z1808⟩,⟨Z2826,Z6759,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z315 7),Z4206,(R Z7830 u52 52),(R u7 Z315 7)⟩,⟨(R Z1098 u54 54),Z5006,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u71 Z2013 71),Z5657,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u128 (R u127 Z3245 127) 128),Z6869,(R u128 (R u127 Z3245 127) 128),(R u128 (R u127 Z3245 127) 128)⟩⟩,⟨⟨Z479,Z4518,Z479,Z479⟩,⟨Z1358,(R Z5144 u84 84),Z1358,Z1358⟩,⟨(R Z2210 u44 44),(R (R Z5772 u112 112) u124 124),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3495,Z7102,Z3495,Z3495⟩⟩,⟨⟨Z653,Z4737,Z653,Z653⟩,⟨(R u1 Z1672 1),Z5273,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2524 57),(R Z6095 u52 52),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3719,(R Z7351 u52 52),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4002,Z7612,(R u7 (R u1 Z99 1) 7)⟩,⟨Z926,(R Z4915 u84 84),Z926,Z926⟩,⟨(R u108 Z1859 108),Z5526,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6787,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),Z4314,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1148 7),(R (R Z5040 u112 112) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2049,Z5682,Z2049,Z2049⟩,⟨Z3335,Z6920,Z3335,Z3335⟩⟩,⟨⟨Z515,(R Z4582 u124 124),Z515,Z515⟩,⟨Z1390,(R (R Z5172 u84 84) u112 112),Z1390,Z1390⟩,⟨(R u108 Z2283 108),(R Z5809 u124 124),(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3550,Z7158,Z3550,Z3550⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4775,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1718,(R Z5301 u124 124),Z1718,Z1718⟩,⟨Z2589,(R Z6441 u52 52),Z2589,Z2589⟩,⟨Z3778,Z7418,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4062,(R (R Z7695 u28 28) u52 52),(R Z188 u84 84)⟩,⟨Z976,Z4952,Z976,Z976⟩,⟨Z1911,(R Z5544 u112 112),Z1911,Z1911⟩,⟨(R u121 Z2956 121),Z6815,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4374,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1195,(R (R Z5066 u84 84) u112 112),Z1195,Z1195⟩,⟨(R u57 Z2095 57),Z5713,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3385,(R Z6980 u52 52),Z3385,Z3385⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4650 u112 112),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5216,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z5835 u120 120) u124 124),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3616,(R Z7217 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u71 Z745 71),Z4814,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1744,(R Z5429 u124 124),Z1744,Z1744⟩,⟨Z2645,(R Z6683 u52 52),Z2645,Z2645⟩,⟨Z3825,(R Z7450 u28 28),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3864,(R (R Z7520 u52 52) u82 82),(R u65 Z25 65)⟩,⟨(R Z805 u96 96),(R Z4861 u112 112),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1771,(R Z5471 u124 124),Z1771,Z1771⟩,⟨(R Z2743 u54 54),Z6742,(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨Z287,(R Z4146 u84 84),(R Z7749 u28 28),Z287⟩,⟨Z1072,(R Z4977 u124 124),Z1072,Z1072⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5569 u112 112) u120 120),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u121 Z3060 121),Z6848,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z447,Z4478,Z447,Z447⟩,⟨(R u121 Z1276 121),(R Z5110 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2162 u44 44) u46 46),Z5755,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3452,Z7061,Z3452,Z3452⟩⟩,⟨⟨Z628,Z4695,Z628,Z628⟩,⟨(R u127 Z1598 127),(R Z5256 u124 124),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u127 Z2446 127),Z5959,(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3674,(R Z7276 u52 52),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3931,Z7585,(R u1 Z43 1)⟩,⟨Z868,Z4890,Z868,Z868⟩,⟨Z1818,(R Z5496 u120 120),Z1818,Z1818⟩,⟨Z2832,Z6766,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z320 71),Z4214,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1123 u82 82) u94 94),(R Z5014 u112 112),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R u71 Z2021 71),(R Z5661 u124 124),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u127 Z3256 127),Z6877,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4542 u120 120),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R Z1364 u28 28),(R (R Z5150 u84 84) u112 112),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2219 108),(R Z5781 u124 124),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3503,Z7123,Z3503,Z3503⟩⟩,⟨⟨Z658,Z4747,Z658,Z658⟩,⟨(R u65 Z1689 65),Z5279,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2542 121),Z6191,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3737,Z7378,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4018,Z7618,(R u71 (R u65 Z125 65) 71)⟩,⟨Z938,Z4922,Z938,Z938⟩,⟨Z1867,(R Z5530 u124 124),Z1867,Z1867⟩,⟨(R u57 Z2936 57),Z6792,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4331,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1163 71),(R Z5045 u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2054,(R Z5687 u112 112),Z2054,Z2054⟩,⟨Z3351,Z6937,Z3351,Z3351⟩⟩,⟨⟨Z535,Z4602,Z535,Z535⟩,⟨(R u90 Z1423 90),(R (R (R Z5176 u84 84) u112 112) u124 124),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R (R (R u108 Z2293 108) u112 112) u124 124),(R Z5818 u112 112),(R (R (R u108 Z2293 108) u112 112) u124 124),(R (R (R u108 Z2293 108) u112 112) u124 124)⟩,⟨Z3579,(R Z7188 u82 82),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z713 7),Z4780,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1726,(R Z5308 u124 124),Z1726,Z1726⟩,⟨(R (R (R Z2611 u82 82) u118 118) u122 122),Z6497,(R (R (R Z2611 u82 82) u118 118) u122 122),(R (R (R Z2611 u82 82) u118 118) u122 122)⟩,⟨Z3784,(R Z7432 u52 52),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4079,(R Z7710 u52 52),(R Z192 u84 84)⟩,⟨Z1023,Z4958,Z1023,Z1023⟩,⟨Z1921,(R Z5548 u120 120),Z1921,Z1921⟩,⟨(R u121 Z2963 121),Z6824,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4382,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1202 32),(R Z5088 u84 84),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u57 Z2102 57),(R Z5723 u124 124),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3412,(R Z6994 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z586,(R Z4657 u112 112),Z586,Z586⟩,⟨(R u62 Z1509 62),(R Z5220 u124 124),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2347 u125 125),(R (R Z5841 u112 112) u124 124),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3620,Z7240,Z3620,Z3620⟩⟩,⟨⟨Z754,Z4820,Z754,Z754⟩,⟨Z1752,Z5450,Z1752,Z1752⟩,⟨Z2660,Z6718,Z2660,Z2660⟩,⟨Z3830,Z7463,Z3830,Z3830⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29040 ok29040)
