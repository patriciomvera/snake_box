import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s30478 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375473) (lf 90117) (lf 90117)) (node (lf 2617548835) (lf 125354795368476) (lf 2617548835) (lf 2617548835)) (node (lf 954875284410613892) (lf 117655261151318) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407277777123) (lf 7010510426915794632724) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 614411) (lf 98965106982964) (lf 614411) (lf 614411)) (node (lf 127554691580040) (lf 8633913990591875072044) (lf 127554691580040) (lf 127554691580040)) (node (lf 59928820162573) (lf 972885279906660420) (lf 59928820162573) (lf 59928820162573)) (node (lf 131407411994831) (lf 792718200034066458) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 7674638256168252833928) (lf 1138800) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1450033) (lf 963869282746941492) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400632900) (lf 7010528434717234380808) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3383707) (lf 972886377069330468) (lf 3383707) (lf 3383707))) (node (node (lf 5972893705) (lf 8634112137980363456536) (lf 5972893705) (lf 5972893705)) (node (lf 94905178124558541550665770) (lf 126456320278586) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510321755) (lf 7231817308207136849932) (lf 6510321755) (lf 6510321755)) (node (lf 3359035) (lf 7674728344649111994430) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597573) (lf 3441021) (lf 1597573) (lf 1597573)) (node (lf 88255274414894044227608580) (lf 810740298346299432) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 5436399685) (lf 125351842578528) (lf 5436399685) (lf 5436399685)) (node (lf 8781695141208057757862) (lf 855771894291628054) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 112710479093893) (lf 954865384912748602) (lf 112710479093893) (lf 112710479093893)) (node (lf 102816082649251) (lf 116559775957036) (lf 102816082649251) (lf 102816082649251)) (node (lf 5436465223) (lf 6272523563778688778248) (lf 5436465223) (lf 5436465223)) (node (lf 1007735) (lf 1071944679626670112) (lf 1007735) (lf 1007735))) (node (node (lf 83418980840616371656237060) (lf 8486258962213521129496) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 97318323159184) (lf 1035926877858742324) (lf 97318323159184) (lf 97318323159184)) (node (lf 52232775721031) (lf 7674728314962298044424) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162391) (lf 8781505954281794551846) (lf 3162391) (lf 3162391))) (node (node (lf 102814874558611) (lf 6862963500321660567580) (lf 102814874558611) (lf 102814874558611)) (node (lf 499741) (lf 8634058123372137234508) (lf 499741) (lf 499741)) (node (lf 122610245099727) (lf 1044912086343516172) (lf 122610245099727) (lf 122610245099727)) (node (lf 3342663) (lf 8191327250706466537534) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630585349) (lf 10201653272) (lf 4630585349) (lf 4630585349)) (node (lf 8486285992611741450374) (lf 116559507521576) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047159889) (lf 74775045373960) (lf 7047159889) (lf 7047159889)) (node (lf 128108541542568) (lf 855780690384781334) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 81605370723245044590002182) (lf 116557561462868) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 33538393350157) (lf 1026915280557473836) (lf 33538393350157) (lf 33538393350157)) (node (lf 14966972615) (lf 936823494652641288) (lf 14966972615) (lf 14966972615)) (node (lf 958549) (lf 8560145022098342395936) (lf 958549) (lf 958549))) (node (node (lf 6641530511650192507012) (lf 8486313005409049673752) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3557187621) (lf 8486466144289054965814) (lf 3557187621) (lf 3557187621)) (node (lf 1108007568621101254) (lf 8560289124092278980616) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3490077) (lf 7231979454286396899370) (lf 3490077) (lf 3490077))) (node (node (lf 85837127663780156267462668) (lf 819740900531290140) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4228259873) (lf 13691125836) (lf 4228259873) (lf 4228259873)) (node (lf 6913040483) (lf 8560172032700990390284) (lf 6913040483) (lf 6913040483)) (node (lf 3490133) (lf 8781695121958818873412) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1630343) (lf 1053934681110429736) (lf 1630343) (lf 1630343)) (node (lf 26940786647049) (lf 11275206696) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410282221763) (lf 96765278027812) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315742821) (lf 1071965570347876374) (lf 7315742821) (lf 7315742821))) (node (node (lf 2214731785) (lf 126453166162016) (lf 2214731785) (lf 2214731785)) (node (lf 3154468903) (lf 102266661453876) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 747672307484622856) (lf 1728595) (lf 1728595)) (node (lf 1007723) (lf 972870983906312228) (lf 1007723) (lf 1007723))) (node (node (lf 1253401) (lf 8412670144302153367576) (lf 1253401) (lf 1253401)) (node (lf 135802505322663) (lf 12214730806) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311374647448) (lf 8191020978444014092300) (lf 119311374647448) (lf 119311374647448)) (node (lf 3244331) (lf 8781505959779352690736) (lf 3244331) (lf 3244331))) (node (node (lf 6375596059) (lf 954848889352650780) (lf 6375596059) (lf 6375596059)) (node (lf 14161633475) (lf 14227865684) (lf 14161633475) (lf 14161633475)) (node (lf 107598678058756990325784612) (lf 7969687075554907602964) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3375461) (lf 8191327260602071187536) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 548871) (lf 3482023) (lf 548871) (lf 548871)) (node (lf 12013854883) (lf 128653330300956) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 126458199326806) (lf 1630279) (lf 1630279)) (node (lf 131407277777095) (lf 8191147083631627206676) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1663115) (lf 98965375549492) (lf 1663115) (lf 1663115)) (node (lf 58827831894059) (lf 8043699245025388494892) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912724082885) (lf 1044943973456347206) (lf 114912724082885) (lf 114912724082885)) (node (lf 1076488969238724782) (lf 7969786158045244817434) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1812127763) (lf 6862891440528599253016) (lf 1812127763) (lf 1812127763)) (node (lf 7583703085) (lf 117659824472116) (lf 7583703085) (lf 7583703085)) (node (lf 102762974726248130400518164) (lf 7305703361494888349704) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3260681) (lf 1044953867785797668) (lf 3260681) (lf 3260681))) (node (node (lf 119307817394313) (lf 128653061865496) (lf 119307817394313) (lf 119307817394313)) (node (lf 105015911211163) (lf 8043735291414593568844) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321749) (lf 7969687071156861091852) (lf 6510321749) (lf 6510321749)) (node (lf 3309887) (lf 8781532989073698357310) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597575) (lf 3383707) (lf 1597575) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 98967321215016) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973352519) (lf 15435874400) (lf 5973352519) (lf 5973352519)) (node (lf 1908841) (lf 972865486348091414) (lf 1908841) (lf 1908841))) (node (node (lf 7526974222789667537028) (lf 12483354682) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8633859947400709554314) (lf 963864885774172204) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6375989323) (lf 7674476113383164837896) (lf 6375989323) (lf 6375989323)) (node (lf 811091) (lf 7969741125347505913888) (lf 811091) (lf 811091))) (node (node (lf 117108525670547) (lf 7527046284777389129752) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959873587) (lf 12080513076) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151174) (lf 7674737322161552801800) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293463) (lf 7969885243834116915238) (lf 3293463) (lf 3293463))) (node (node (lf 837755303000948874) (lf 8633850931400998748188) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1564735) (lf 1053954470105055308) (lf 1564735) (lf 1564735)) (node (lf 14967029966) (lf 7305676342096147333132) (lf 14967029966) (lf 14967029966)) (node (lf 3162443) (lf 8781695118660283990078) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10000343173) (lf 819740903416971292) (lf 10000343173) (lf 10000343173)) (node (lf 1384489) (lf 963862686750916648) (lf 1384489) (lf 1384489)) (node (lf 12101532535098593296452) (lf 936825696562053132) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 109412288176133265261609002) (lf 972881979022753814) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1695889) (lf 14228185172) (lf 1695889) (lf 1695889)) (node (lf 90673421238059478307602444) (lf 126455380754476) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1712209) (lf 5903651732698609958920) (lf 1712209) (lf 1712209)) (node (lf 7986667575) (lf 7969876233336327274528) (lf 7986667575) (lf 7986667575))) (node (node (lf 7822230220957683957892) (lf 819738702581776408) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93091568025196665124454420) (lf 981884781841825846) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5973401685) (lf 5682263784414951669772) (lf 5973401685) (lf 5973401685)) (node (lf 3244321) (lf 8191210146121038413866) (lf 3244321) (lf 3244321))) (node (node (lf 86322065875085) (lf 7527109337371195686940) (lf 86322065875085) (lf 86322065875085)) (node (lf 1441185969645944864) (lf 8634040113371674230868) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 15772459235) (lf 8781623033578455236620) (lf 15772459235) (lf 15772459235)) (node (lf 3424599) (lf 8191291226307494019142) (lf 3424599) (lf 3424599)))) (node (node (node (lf 84122371432581) (lf 810742500255236140) (lf 84122371432581) (lf 84122371432581)) (node (lf 57727112224777) (lf 7896017206044386557996) (lf 57727112224777) (lf 57727112224777)) (node (lf 129206509461699) (lf 936839990213214246) (lf 129206509461699) (lf 129206509461699)) (node (lf 7584194637) (lf 1044949469739221014) (lf 7584194637) (lf 7584194637))) (node (node (lf 5436088337) (lf 1035953267949748324) (lf 5436088337) (lf 5436088337)) (node (lf 7449468967) (lf 8486421107193269551156) (lf 7449468967) (lf 7449468967)) (node (lf 14430150867) (lf 891787497707962376) (lf 14430150867) (lf 14430150867)) (node (lf 1007709) (lf 891809487940616228) (lf 1007709) (lf 1007709))) (node (node (lf 48929945346069) (lf 116558433779736) (lf 48929945346069) (lf 48929945346069)) (node (lf 135252212596902) (lf 954865382027067450) (lf 135252212596902) (lf 135252212596902)) (node (lf 51133398212635) (lf 765688905285681164) (lf 51133398212635) (lf 51133398212635)) (node (lf 3391789) (lf 8560172052492199690288) (lf 3391789) (lf 3391789))) (node (node (lf 1318945) (lf 954848890426392604) (lf 1318945) (lf 1318945)) (node (lf 5704884293) (lf 1035944470044786772) (lf 5704884293) (lf 5704884293)) (node (lf 127558718603460) (lf 7010483405318030360596) (lf 127558718603460) (lf 127558718603460)) (node (lf 3506533) (lf 8560289168072744091736) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 286739) (lf 3506547) (lf 286739) (lf 286739)) (node (lf 1017911383730471075) (lf 7822194198753371848744) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 127007486173379) (lf 1053962166686449754) (lf 127007486173379) (lf 127007486173379)) (node (lf 128108608413863) (lf 7674728321559367811092) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 42334217805837) (lf 837769595577647158) (lf 42334217805837) (lf 42334217805837)) (node (lf 90068884532267570048622602) (lf 918828889500385324) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 114362968260804) (lf 1071971068778758224) (lf 114362968260804) (lf 114362968260804)) (node (lf 62129856913489) (lf 8781559990880253329434) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013756563) (lf 8412417942723020161048) (lf 12013756563) (lf 12013756563)) (node (lf 91882494582086001678942224) (lf 1026919677798645812) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311307415701) (lf 7305766411889671651336) (lf 119311307415701) (lf 119311307415701)) (node (lf 3244301) (lf 7305703377987562766374) (lf 3244301) (lf 3244301))) (node (node (lf 118757994471560) (lf 6715371533333206204444) (lf 118757994471560) (lf 118757994471560)) (node (lf 102816283967642) (lf 8634031101774372962380) (lf 102816283967642) (lf 102816283967642)) (node (lf 6241820701) (lf 7231844329804901122060) (lf 6241820701) (lf 6241820701)) (node (lf 3440961) (lf 8191246185913173721150) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335443) (lf 810731505138958360) (lf 1335443) (lf 1335443)) (node (lf 100616656707747) (lf 100066832859176) (lf 100616656707747) (lf 100616656707747)) (node (lf 5973270537) (lf 126459138850916) (lf 5973270537) (lf 5973270537)) (node (lf 7584161893) (lf 96760244764694) (lf 7584161893) (lf 7584161893))) (node (node (lf 385041) (lf 112159514951756) (lf 385041) (lf 385041)) (node (lf 1417261) (lf 8634058105779951190060) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 5903624711100845686792) (lf 7449862223) (lf 7449862223)) (node (lf 2023651) (lf 7969786161343779700768) (lf 2023651) (lf 2023651))) (node (node (lf 117108525703317) (lf 8633850929201975492632) (lf 117108525703317) (lf 117108525703317)) (node (lf 12148170899) (lf 918834387058524214) (lf 12148170899) (lf 12148170899)) (node (lf 135804653084887) (lf 8781541966586139164680) (lf 135804653084887) (lf 135804653084887)) (node (lf 3244315) (lf 7969930279830390702118) (lf 3244315) (lf 3244315))) (node (node (lf 981886983751221386) (lf 8043591149838238384156) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105015844192430) (lf 8634103159368411021388) (lf 105015844192430) (lf 105015844192430)) (node (lf 53332690018337) (lf 7305703363693911605260) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293515) (lf 8781541999571487998020) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13221666949) (lf 10470121500) (lf 13221666949) (lf 13221666949)) (node (lf 57727112241189) (lf 119858042454056) (lf 57727112241189) (lf 57727112241189)) (node (lf 58829979639883) (lf 891800695001890848) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407411765419) (lf 891820483057057814) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695879) (lf 14362402902) (lf 1695879) (lf 1695879)) (node (lf 96768634470540) (lf 7527091336166825705524) (lf 96768634470540) (lf 96768634470540)) (node (lf 62128917192781) (lf 8781343808202534502408) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577781975) (lf 8560181050895361425440) (lf 16577781975) (lf 16577781975))) (node (node (lf 30238650343447) (lf 918817893310365720) (lf 30238650343447) (lf 30238650343447)) (node (lf 1482900) (lf 100063075106870) (lf 1482900) (lf 1482900)) (node (lf 6510288981) (lf 6272559594774731063308) (lf 6510288981) (lf 6510288981)) (node (lf 3162407) (lf 7674737340853250474026) (lf 3162407) (lf 3162407))) (node (node (lf 86321998758028) (lf 102265050841116) (lf 86321998758028) (lf 86321998758028)) (node (lf 5033746499) (lf 8412697198885266473044) (lf 5033746499) (lf 5033746499)) (node (lf 15504007363) (lf 891794094777614356) (lf 15504007363) (lf 15504007363)) (node (lf 3490139) (lf 8781623065464292442182) (lf 3490139) (lf 3490139)))) (node (node (node (lf 684626317392527492) (lf 94567329038380) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7046766601) (lf 8633886968994110799916) (lf 7046766601) (lf 7046766601)) (node (lf 8634058124478226456714) (lf 972874284387729456) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 7315497005) (lf 6272613645666841002010) (lf 7315497005) (lf 7315497005))) (node (node (lf 11879456909) (lf 15301959780) (lf 11879456909) (lf 11879456909)) (node (lf 12819243183) (lf 7896161325630509187124) (lf 12819243183) (lf 12819243183)) (node (lf 14698602707) (lf 1044909887320260616) (lf 14698602707) (lf 14698602707)) (node (lf 14020074998952721350716) (lf 1044931877552914468) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 1677910025) (lf 1026904284635856920) (lf 1677910025) (lf 1677910025)) (node (lf 450585) (lf 963872581281824826) (lf 450585) (lf 450585)) (node (lf 104576584816600607743361050) (lf 909804095509020684) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3178801) (lf 7969930285327948841008) (lf 3178801) (lf 3178801))) (node (node (lf 87046200935750735069642768) (lf 119857237147676) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 117111747289283) (lf 14227996756) (lf 117111747289283) (lf 117111747289283)) (node (lf 15571132612) (lf 7674566191972782178324) (lf 15571132612) (lf 15571132612)) (lf 3359083)))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 1106053) (lf 1106053)) (node (lf 55528894341157) (lf 8412490009113151242280) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035941177349128326) (lf 126458467762266) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407143297191) (lf 8191291198819703324692) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 95118293082253) (lf 1035927978913873974) (lf 95118293082253) (lf 95118293082253)) (node (lf 129204361732267) (lf 954857685445673004) (lf 129204361732267) (lf 129204361732267)) (node (lf 112713499443340) (lf 630578716099051528) (lf 112713499443340) (lf 112713499443340)) (node (lf 13577312605488510992464) (lf 891800691847495712) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 29139004497941) (lf 6346436649659320827928) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318457409704) (lf 8486529193584326639668) (lf 97318457409704) (lf 97318457409704)) (node (lf 117112082825364) (lf 8560145008904202862600) (lf 117112082825364) (lf 117112082825364)) (node (lf 3260687) (lf 7305766428382346068006) (lf 3260687) (lf 3260687))) (node (node (lf 50031738740763) (lf 8412471988117571960860) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094124077) (lf 963882477960216652) (lf 4094124077) (lf 4094124077)) (node (lf 53332690001999) (lf 7969714092754625363980) (lf 53332690001999) (lf 53332690001999)) (node (lf 3211591) (lf 7969930293024530235454) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1089541) (lf 83572212629528) (lf 1089541) (lf 1089541)) (node (lf 127005875314855) (lf 7896161319033439420456) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436383241) (lf 1053968764158951526) (lf 5436383241) (lf 5436383241)) (node (lf 15638257893) (lf 972868784883023894) (lf 15638257893) (lf 15638257893))) (node (node (lf 385031) (lf 112159515082828) (lf 385031) (lf 385031)) (node (lf 33538124898341) (lf 1053936877919010860) (lf 33538124898341) (lf 33538124898341)) (node (lf 16040730831) (lf 855758700152012808) (lf 16040730831) (lf 16040730831)) (node (lf 1859763) (lf 7305766425083811184672) (lf 1859763) (lf 1859763))) (node (node (lf 99516339626117) (lf 7896017195049270280216) (lf 99516339626117) (lf 99516339626117)) (node (lf 12550824099) (lf 8412670160794827784246) (lf 12550824099) (lf 12550824099)) (node (lf 9076798002144061571270) (lf 8191291192222633558024) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3375389) (lf 7010555475006696325162) (lf 3375389) (lf 3375389))) (node (node (lf 15944730714125) (lf 810733702350274588) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015844192430) (lf 1035940071998275660) (lf 105015844192430) (lf 105015844192430)) (node (lf 12986944728738600517664) (lf 7674701295563557027852) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3375445) (lf 8560226106682844512324) (lf 3375445) (lf 3375445)))) (node (node (node (lf 319495) (lf 837761898996252712) (lf 319495) (lf 319495)) (node (lf 2751782921) (lf 11275075624) (lf 2751782921) (lf 2751782921)) (node (lf 99740291233317385788735498) (lf 972865488697360416) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 130857655943338) (lf 936857579513495574) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1140957193) (lf 119856096477274) (lf 1140957193) (lf 1140957193)) (node (lf 3288719403) (lf 100067638165556) (lf 3288719403) (lf 3288719403)) (node (lf 114912791199888) (lf 7674566185375712411656) (lf 114912791199888) (lf 114912791199888)) (node (lf 2023641) (lf 972868784883023908) (lf 2023641) (lf 2023641))) (node (node (lf 84023517438318590189256710) (lf 112160387203096) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3691307031) (lf 125356540198966) (lf 3691307031) (lf 3691307031)) (node (lf 14564384981) (lf 7305577262904345001996) (lf 14564384981) (lf 14564384981)) (node (lf 3309863) (lf 7305766433879904206896) (lf 3309863) (lf 3309863))) (node (node (lf 4228128799) (lf 8633995046589074866204) (lf 4228128799) (lf 4228128799)) (node (lf 15235326147) (lf 1026937269984690260) (lf 15235326147) (lf 15235326147)) (node (lf 1876069) (lf 7231817312605183361044) (lf 1876069) (lf 1876069)) (node (lf 3408225) (lf 7969930299621600002122) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1138699) (lf 918833289358835764) (lf 1138699) (lf 1138699)) (node (lf 128104984289417) (lf 100067101294636) (lf 128104984289417) (lf 128104984289417)) (node (lf 44535388921925) (lf 1044931878828441648) (lf 44535388921925) (lf 44535388921925)) (node (lf 13503521126143666995246) (lf 7453205266386399789082) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 14026940553) (lf 15436177510) (lf 14026940553) (lf 14026940553)) (node (lf 16040452267) (lf 8486457135990288580660) (lf 16040452267) (lf 16040452267)) (node (lf 14698569875) (lf 8191102041038283653128) (lf 14698569875) (lf 14698569875)) (node (lf 3252619) (lf 999903577189629988) (lf 3252619) (lf 3252619))) (node (node (lf 48930482233365) (lf 10201333784) (lf 48930482233365) (lf 48930482233365)) (node (lf 335897) (lf 102262098362426) (lf 335897) (lf 335897)) (node (lf 122060489244874) (lf 6125012663782550487052) (lf 122060489244874) (lf 122060489244874)) (node (lf 3473717) (lf 8560262124484747264048) (lf 3473717) (lf 3473717))) (node (node (lf 10805805208) (lf 10469769244) (lf 10805805208) (lf 10805805208)) (node (lf 117111747289221) (lf 119861129461846) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731273252903) (lf 891794094777729044) (lf 57731273252903) (lf 57731273252903)) (lf 3162479))))) (node (node (node (node (node (lf 155653) (lf 3408241) (lf 155653) (lf 155653)) (node (lf 2885984291) (lf 1035913683719208988) (lf 2885984291) (lf 2885984291)) (node (lf 1026932878448541828) (lf 14362083414) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 128108608643271) (lf 7969741118750436147220) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1155211) (lf 98965375418420) (lf 1155211) (lf 1155211)) (node (lf 127555161366664) (lf 837764096207568940) (lf 127555161366664) (lf 127555161366664)) (node (lf 100344827939109294114947140) (lf 936857582399258694) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131407411994799) (lf 7010510430214329516058) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1204243) (lf 6198808653873847435288) (lf 1204243) (lf 1204243)) (node (lf 3288703017) (lf 8412679166894570913844) (lf 3288703017) (lf 3288703017)) (node (lf 102762974726248130400632852) (lf 7305676339897124077576) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3178761) (lf 972891874627551268) (lf 3178761) (lf 3178761))) (node (node (lf 88520954912905) (lf 1035911484695953432) (lf 88520954912905) (lf 88520954912905)) (node (lf 94905178124558541550665754) (lf 128655343566906) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241869909) (lf 7305604284502109274124) (lf 6241869909) (lf 6241869909)) (node (lf 3522875) (lf 7969876249829001691198) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1138823) (lf 3473789) (lf 1138823) (lf 1138823)) (node (lf 1368103) (lf 8412526037910170271784) (lf 1368103) (lf 1368103)) (node (lf 5973270597) (lf 15301640288) (lf 5973270597) (lf 5973270597)) (node (lf 9076843046387410583718) (lf 882793492458504214) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 112711552835717) (lf 981886982677020730) (lf 112711552835717) (lf 112711552835717)) (node (lf 129205167055019) (lf 8043744281021662281772) (lf 129205167055019) (lf 129205167055019)) (node (lf 6376005711) (lf 6493884492663606050824) (lf 6376005711) (lf 6376005711)) (node (lf 1007715) (lf 6272640670563140157472) (lf 1007715) (lf 1007715))) (node (node (lf 86321931657363) (lf 756688307798474776) (lf 86321931657363) (lf 86321931657363)) (node (lf 1466419) (lf 126455917625396) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 7969876220142187741192) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211543) (lf 7969876236634862157862) (lf 3211543) (lf 3211543))) (node (node (lf 120407060603027) (lf 7822194192156302082076) (lf 120407060603027) (lf 120407060603027)) (node (lf 4094074925) (lf 119860458373196) (lf 4094074925) (lf 4094074925)) (node (lf 122610177982670) (lf 7305658327697637818380) (lf 122610177982670) (lf 122610177982670)) (node (lf 3408201) (lf 8560262132181328658494) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1409392645) (lf 10201686040) (lf 1409392645) (lf 1409392645)) (node (lf 8486322021408760414342) (lf 8043744278822639026216) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5973352457) (lf 792708309462679560) (lf 5973352457) (lf 5973352457)) (node (lf 1925227) (lf 972874282441244694) (lf 1925227) (lf 1925227))) (node (node (lf 1187979) (lf 1026937272601968724) (lf 1187979) (lf 1187979)) (node (lf 90673421238059478307651620) (lf 125355869110316) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16040714439) (lf 972852292208476168) (lf 16040714439) (lf 16040714439)) (node (lf 958517) (lf 8781505950983259668512) (lf 958517) (lf 958517))) (node (node (lf 7822122132367603810436) (lf 810731503327019032) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3557187605) (lf 963870383332311094) (lf 3557187605) (lf 3557187605)) (node (lf 1108007568553951430) (lf 8781650052977196253192) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3522845) (lf 7305766430581369323562) (lf 3522845) (lf 3522845))) (node (node (lf 85837127663781805736230924) (lf 8412535038512355262492) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 499761) (lf 8043744303011894837332) (lf 499761) (lf 499761)) (node (lf 7181475939) (lf 7969885229540465754124) (lf 7181475939) (lf 7181475939)) (node (lf 3539285) (lf 7969903275824812474438) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1122313) (lf 11275395112) (lf 1122313) (lf 1122313)) (node (lf 57727649128485) (lf 6862999537914772619308) (lf 57727649128485) (lf 57727649128485)) (node (lf 129206375243971) (lf 108859906113572) (lf 129206375243971) (lf 129206375243971)) (node (lf 7315742797) (lf 936859778536783894) (lf 7315742797) (lf 7315742797))) (node (node (lf 3288473609) (lf 9329049696) (lf 3288473609) (lf 3288473609)) (node (lf 4228243499) (lf 7822338320538517733428) (lf 4228243499) (lf 4228243499)) (node (lf 5839167571) (lf 765686706262540296) (lf 5839167571) (lf 5839167571)) (node (lf 1007707) (lf 1044928579017981988) (lf 1007707) (lf 1007707))) (node (node (lf 18143619768341) (lf 8486457120597125791768) (lf 18143619768341) (lf 18143619768341)) (node (lf 104465887019174) (lf 7822338323837052616762) (lf 104465887019174) (lf 104465887019174)) (node (lf 1794139) (lf 8559955859918876213260) (lf 1794139) (lf 1794139)) (node (lf 3309867) (lf 7305793455477668479024) (lf 3309867) (lf 3309867))) (node (node (lf 4228112407) (lf 8412670146501176623132) (lf 4228112407) (lf 4228112407)) (node (lf 15235375299) (lf 8634103163766457532500) (lf 15235375299) (lf 15235375299)) (node (lf 107598678076771388835266596) (lf 8559982885914686996500) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391845) (lf 8560262142076933308496) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 155659) (lf 3506545) (lf 155659) (lf 155659)) (node (lf 15235080355) (lf 10469900316) (lf 15235080355) (lf 15235080355)) (node (lf 6912925767) (lf 128657222615126) (lf 6912925767) (lf 6912925767)) (node (lf 131407277777063) (lf 7969849205141493235732) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1155085) (lf 12080701492) (lf 1155085) (lf 1155085)) (node (lf 58827831861283) (lf 918828888426643500) (lf 58827831861283) (lf 58827831861283)) (node (lf 114912724082829) (lf 972891876976427088) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407344681134) (lf 7231979445490303877146) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 10403094675) (lf 7822122132363240767512) (lf 10403094675) (lf 10403094675)) (node (lf 62125695672337) (lf 981883681256456244) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311307530437) (lf 7674638242969750470664) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293449) (lf 1071975465952673828) (lf 3293449) (lf 3293449))) (node (node (lf 87971199090824) (lf 10201464856) (lf 87971199090824) (lf 87971199090824)) (node (lf 104466155454634) (lf 954875277631717452) (lf 104466155454634) (lf 104466155454634)) (node (lf 6510321741) (lf 6125039685380314759180) (lf 6510321741) (lf 6510321741)) (node (lf 3350935) (lf 7453376422963449479230) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 702645114081869848) (lf 1204363) (lf 1204363)) (node (lf 88859811120685952419553286) (lf 7822239234749645635624) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7047094343) (lf 128650377511008) (lf 7047094343) (lf 7047094343)) (node (lf 62129454243941) (lf 999887084514967574) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7527046280383705464964) (lf 12483387450) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8633913991695816810634) (lf 117659287601196) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7449731147) (lf 8781280757807751200776) (lf 7449731147) (lf 7449731147)) (node (lf 811059) (lf 8781415878990712094752) (lf 811059) (lf 811059))) (node (node (lf 117110136283283) (lf 7822194189957278826520) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282405043) (lf 7822338321638029361206) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151126) (lf 7969885227341442498568) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326231) (lf 8191246172719034187814) (lf 3326231) (lf 3326231))) (node (node (lf 981870491076804746) (lf 774704905331245084) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 4228341815) (lf 112157703012428) (lf 4228341815) (lf 4228341815)) (node (lf 122610177982670) (lf 7969759128750899150860) (lf 122610177982670) (lf 122610177982670)) (node (lf 3195211) (lf 7674737355146901635140) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221568645) (lf 837755301926486044) (lf 13221568645) (lf 13221568645)) (node (lf 26940786663461) (lf 117659019165736) (lf 26940786663461) (lf 26940786663461)) (node (lf 12101532535098593280008) (lf 720657312494387220) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 109412288167125515646877738) (lf 999903577189629974) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1433739) (lf 117657073090646) (lf 1433739) (lf 1433739)) (node (lf 97318390292621) (lf 1053936878321745964) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465229) (lf 693629111821877256) (lf 5436465229) (lf 5436465229)) (node (lf 2023655) (lf 8560172043696106668064) (lf 2023655) (lf 2023655))) (node (node (lf 7822230220957885309060) (lf 100065759117336) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1482930) (lf 119858981978166) (lf 1482930) (lf 1482930)) (node (lf 6510288983) (lf 5903624713299868942348) (lf 6510288983) (lf 6510288983)) (node (lf 3195173) (lf 8560145027595900534826) (lf 3195173) (lf 3195173))) (node (node (lf 88521223348365) (lf 7822257242551085383708) (lf 88521223348365) (lf 88521223348365)) (node (lf 1597507) (lf 963886876006727764) (lf 1597507) (lf 1597507)) (node (lf 15369789635) (lf 720657306387398676) (lf 15369789635) (lf 15369789635)) (node (lf 3490135) (lf 8560226107782356140102) (lf 3490135) (lf 3490135)))) (node (node (node (lf 92919001325701) (lf 837764098019508268) (lf 92919001325701) (lf 92919001325701)) (node (lf 3288670217) (lf 8043591158634331406380) (lf 3288670217) (lf 3288670217)) (node (lf 129207314768067) (lf 855777395541000234) (lf 129207314768067) (lf 129207314768067)) (node (lf 7584194605) (lf 1044953867785797654) (lf 7584194605) (lf 7584194605))) (node (node (lf 5436219409) (lf 1053967666459263076) (lf 5436219409) (lf 5436219409)) (node (lf 7449600047) (lf 8633995059783214399540) (lf 7449600047) (lf 7449600047)) (node (lf 14698586323) (lf 936823494652755976) (lf 14698586323) (lf 14698586323)) (node (lf 893021) (lf 936845484885409828) (lf 893021) (lf 893021))) (node (node (lf 18143619768329) (lf 963853889584152600) (lf 18143619768329) (lf 18143619768329)) (node (lf 135252682399910) (lf 8412670162993851039802) (lf 135252682399910) (lf 135252682399910)) (node (lf 52232909840411) (lf 792710503452557324) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440941) (lf 7674737344151785357360) (lf 3440941) (lf 3440941))) (node (node (lf 2214830105) (lf 116558702215196) (lf 2214830105) (lf 2214830105)) (node (lf 6778626117) (lf 126458065109076) (lf 6778626117) (lf 6778626117)) (node (lf 15571132642) (lf 7231844334202947633172) (lf 15571132642) (lf 15571132642)) (node (lf 3539301) (lf 8781695136252470034526) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 548883) (lf 3252619) (lf 548883) (lf 548883)) (node (lf 29140078370853) (lf 7895981175048344272936) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023044291) (lf 119854284406874) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143526567) (lf 8560172037099036901396) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 80999653353768227677749252) (lf 954863185621057590) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90068884532267569981440010) (lf 112161729380396) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 936861435992506508) (lf 999917872384557144) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129856913457) (lf 8781650062872800903194) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14161240211) (lf 8633778871607937433624) (lf 14161240211) (lf 14161240211)) (node (lf 97318524526761) (lf 1035926877187604532) (lf 97318524526761) (lf 97318524526761)) (node (lf 118761551708356) (lf 7674701293364533772296) (lf 118761551708356) (lf 118761551708356)) (node (lf 3162383) (lf 7969786164642314584102) (lf 3162383) (lf 3162383))) (node (node (lf 972865490711117960) (lf 7822176177757792567324) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 855786745484361882) (lf 954875278705459276) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6241755165) (lf 7305631306099873546252) (lf 6241755165) (lf 6241755165)) (node (lf 3506497) (lf 8560181067388035842110) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597587) (lf 918817896196046872) (lf 1597587) (lf 1597587)) (node (lf 127004935774371) (lf 102265856147496) (lf 127004935774371) (lf 127004935774371)) (node (lf 7047012361) (lf 1053967664647323748) (lf 7047012361) (lf 7047012361)) (node (lf 62129454227497) (lf 127550328438806) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 647185) (lf 1026932874555457612) (lf 647185) (lf 647185)) (node (lf 26941055131685) (lf 119858310889516) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448523) (lf 693629111150755848) (lf 14027448523) (lf 14027448523)) (node (lf 2023635) (lf 8191147090228696973344) (lf 2023635) (lf 2023635))) (node (node (lf 99516071190661) (lf 774702706307989528) (lf 99516071190661) (lf 99516071190661)) (node (lf 12550856883) (lf 112162400469046) (lf 12550856883) (lf 12550856883)) (node (lf 135804250415303) (lf 7674755336560062316552) (lf 135804250415303) (lf 135804250415303)) (node (lf 3277083) (lf 8781623047872106397734) (lf 3277083) (lf 3277083))) (node (node (lf 1286173) (lf 810733701276532764) (lf 1286173) (lf 1286173)) (node (lf 12819316918) (lf 1026932872743518284) (lf 12819316918) (lf 12819316918)) (node (lf 53332689952801) (lf 7969786150348663422988) (lf 53332689952801) (lf 53332689952801)) (node (lf 3342667) (lf 7969903274725300846660) (lf 3342667) (lf 3342667)))) (node (node (node (lf 882786900221427845) (lf 774711504212951080) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 3288670247) (lf 1026913080728879144) (lf 3288670247) (lf 3288670247)) (node (lf 99739700883462732043010058) (lf 891800695404544032) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 129207851638955) (lf 909834881834975254) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1695919) (lf 14362001419) (lf 1695919) (lf 1695919)) (node (lf 11611226252) (lf 7822239241346715402292) (lf 11611226252) (lf 11611226252)) (node (lf 7584096337) (lf 7010483398720960593928) (lf 7584096337) (lf 7584096337)) (node (lf 16577781943) (lf 8781587015776552484896) (lf 16577781943) (lf 16577781943))) (node (node (lf 47830836387863) (lf 8412634115505134338072) (lf 47830836387863) (lf 47830836387863)) (node (lf 1499191) (lf 12214599734) (lf 1499191) (lf 1499191)) (node (lf 53332287332377) (lf 6493920523659648335884) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211559) (lf 8781541985277836836906) (lf 3211559) (lf 3211559))) (node (node (lf 87971467526284) (lf 7822338307344378200092) (lf 87971467526284) (lf 87971467526284)) (node (lf 13356277955) (lf 8486484175180238897236) (lf 13356277955) (lf 13356277955)) (node (lf 15504007331) (lf 6125012668180596998164) (lf 15504007331) (lf 15504007331)) (node (lf 3318163) (lf 8560289158177139441734) (lf 3318163) (lf 3318163)))) (node (node (node (lf 756683911430455428) (lf 11543830572) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 97318121824393) (lf 810742498443296812) (lf 97318121824393) (lf 97318121824393)) (node (lf 8634058123378647646346) (lf 972874284790382640) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1957999) (lf 7010483408616565243930) (lf 1957999) (lf 1957999))) (node (node (lf 14026940557) (lf 126453166243942) (lf 14026940557) (lf 14026940557)) (node (lf 16040468655) (lf 8043735278220454035508) (lf 16040468655) (lf 16040468655)) (node (lf 14430134467) (lf 6494001586253917896712) (lf 14430134467) (lf 14430134467)) (node (lf 3187075) (lf 882809985133166628) (lf 3187075) (lf 3187075))) (node (node (lf 48929945346057) (lf 1035911484024815640) (lf 48929945346057) (lf 48929945346057)) (node (lf 434217) (lf 117660227125306) (lf 434217) (lf 434217)) (node (lf 122610245066907) (lf 936825693675896844) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211569) (lf 8191291214212866113584) (lf 3211569) (lf 3211569))) (node (node (lf 88521223381137) (lf 1026906483659112476) (lf 88521223381137) (lf 88521223381137)) (node (lf 125907840311491) (lf 981902372954128470) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892455) (lf 7969714097152671875092) (lf 1892455) (lf 1892455)) (lf 3391851)))) (node (node (node (node (lf 1138821) (lf 3375485) (lf 1138821) (lf 1138821)) (node (lf 55528357404677) (lf 8633850937998068514856) (lf 55528357404677) (lf 55528357404677)) (node (lf 1035945575395639430) (lf 128657491050586) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 135805189808295) (lf 8191327227616722354196) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 112710479126669) (lf 12214919222) (lf 112710479126669) (lf 112710479126669)) (node (lf 102815948431523) (lf 8412670155297269645356) (lf 102815948431523) (lf 102815948431523)) (node (lf 114362968211596) (lf 5682227753418909384712) (lf 114362968211596) (lf 114362968211596)) (node (lf 13577312605488510992432) (lf 972865486348124192) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 46731190542357) (lf 6715371531134182948888) (lf 46731190542357) (lf 46731190542357)) (node (lf 797232803100295312) (lf 8634103146174271488052) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 118761551593620) (lf 8781505937789120135176) (lf 118761551593620) (lf 118761551593620)) (node (lf 3293455) (lf 7969849215037097885734) (lf 3293455) (lf 3293455))) (node (node (lf 85231410240267290920763402) (lf 756690506821730332) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4094124061) (lf 117661435084876) (lf 4094124061) (lf 4094124061)) (node (lf 53332690001951) (lf 855760899175383052) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227975) (lf 8191291221909447508030) (lf 3227975) (lf 3227975)))) (node (node (node (lf 872488965) (lf 1026904287253135384) (lf 872488965) (lf 872488965)) (node (lf 100617059360931) (lf 8043735271623384268840) (lf 100617059360931) (lf 100617059360931)) (node (lf 7047159877) (lf 128658296356966) (lf 7047159877) (lf 7047159877)) (node (lf 128108608659625) (lf 999890383049900054) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 385055) (lf 13691314252) (lf 385055) (lf 385055)) (node (lf 24741897609229) (lf 94565516967980) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 882780298318888968) (lf 13893198023) (lf 13893198023)) (node (lf 1728691) (lf 7674701306558673305632) (lf 1728691) (lf 1728691))) (node (node (lf 117108525670533) (lf 8043591147639215128600) (lf 117108525670533) (lf 117108525670533)) (node (lf 12550824083) (lf 116560447045686) (lf 12550824083) (lf 12550824083)) (node (lf 999917878962176198) (lf 8560226073697495678984) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3391773) (lf 7305703380186586021930) (lf 3391773) (lf 3391773))) (node (node (lf 18143888187405) (lf 98966515908636) (lf 18143888187405) (lf 18143888187405)) (node (lf 516157) (lf 126457528238156) (lf 516157) (lf 516157)) (node (lf 12986944728738600452128) (lf 7969849200743446724620) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3391829) (lf 8191327254005001420868) (lf 3391829) (lf 3391829)))) (node (node (node (lf 581639) (lf 963862688562855976) (lf 581639) (lf 581639)) (node (lf 7046766631) (lf 125355600674856) (lf 7046766631) (lf 7046766631)) (node (lf 113813212455107) (lf 999887086058979360) (lf 113813212455107) (lf 113813212455107)) (node (lf 129207784521898) (lf 972886377069330454) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 2214731789) (lf 14630838362) (lf 2214731789) (lf 2214731789)) (node (lf 3288719399) (lf 7822257255745224917044) (lf 3288719399) (lf 3288719399)) (node (lf 114912791199888) (lf 7969714090555602108424) (lf 114912791199888) (lf 114912791199888)) (node (lf 16577798361) (lf 1044926379994693668) (lf 16577798361) (lf 16577798361))) (node (node (lf 84023517546404981246148614) (lf 7896161310237346398232) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 7986405415) (lf 1035927977370370102) (lf 7986405415) (lf 7986405415)) (node (lf 119311441764505) (lf 7453151215494289850380) (lf 119311441764505) (lf 119311441764505)) (node (lf 3326247) (lf 7674701315354766327856) (lf 3326247) (lf 3326247))) (node (node (lf 6375612447) (lf 918820093407363100) (lf 6375612447) (lf 6375612447)) (node (lf 13624729795) (lf 1035944469373648980) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 7305604288900155785236) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440993) (lf 8191291228506517274698) (lf 3440993) (lf 3440993)))) (node (node (node (lf 106507) (lf 954862086377865268) (lf 106507) (lf 106507)) (node (lf 96768366002312) (lf 7822257251347178405932) (lf 96768366002312) (lf 96768366002312)) (node (lf 44535388921869) (lf 936853183950094398) (lf 44535388921869) (lf 44535388921869)) (node (lf 110620845065368920025317422) (lf 7674566195271317061658) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11879587985) (lf 128652189499498) (lf 11879587985) (lf 11879587985)) (node (lf 12819226791) (lf 954862084565925940) (lf 12819226791) (lf 12819226791)) (node (lf 8043744303020015894674) (lf 8560036922513145774088) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3293443) (lf 972885277557686308) (lf 3293443) (lf 3293443))) (node (node (lf 1677893641) (lf 8634103130781108699160) (lf 1677893641) (lf 1677893641)) (node (lf 1405152774043533336) (lf 12483035194) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 122060489244826) (lf 6272586616372495335436) (lf 122060489244826) (lf 122060489244826)) (node (lf 3506485) (lf 8781623053369664536624) (lf 3506485) (lf 3506485))) (node (node (lf 10805805200) (lf 8486529180390187106332) (lf 10805805200) (lf 10805805200)) (node (lf 125907840311429) (lf 1026938369496318038) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029808136231) (lf 972858889278357524) (lf 61029808136231) (lf 61029808136231)) (lf 3285391))))) (node (node (node (node (node (lf 286725) (lf 3441009) (lf 286725) (lf 286725)) (node (lf 2886000675) (lf 126454307012636) (lf 2886000675) (lf 2886000675)) (node (lf 1026937276495052932) (lf 125358687682646) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 128108608643239) (lf 7305703368091958116372) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1269899) (lf 1026919680415924276) (lf 1269899) (lf 1269899)) (node (lf 1400875) (lf 102266124582956) (lf 1400875) (lf 1400875)) (node (lf 100344827939107644646129676) (lf 972886379015635014) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 131407344877774) (lf 7305658335394219212826) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1543675923) (lf 6346382606463792283672) (lf 1543675923) (lf 1543675923)) (node (lf 26941055115281) (lf 8486466143189543338036) (lf 26941055115281) (lf 26941055115281)) (node (lf 102762974708232082422267924) (lf 8191120055436793167880) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3211529) (lf 999913472794427428) (lf 3211529) (lf 3211529))) (node (node (lf 119307817394325) (lf 126454038577176) (lf 119307817394325) (lf 119307817394325)) (node (lf 105015911276715) (lf 12483166266) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241869901) (lf 7453178237092054122508) (lf 6241869901) (lf 6241869901)) (node (lf 3244351) (lf 8191237178713918963774) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1204359) (lf 3506557) (lf 1204359) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 8486313014205142695976) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047012421) (lf 1053968763756265568) (lf 7047012421) (lf 7047012421)) (node (lf 9076870068535266164902) (lf 891800691847462934) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112711552966797) (lf 1026922978950807610) (lf 112711552966797) (lf 112711552966797)) (node (lf 129205167022243) (lf 963864884700430380) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449747535) (lf 7231754255613330292744) (lf 7449747535) (lf 7449747535)) (node (lf 1007699) (lf 7010510433512864399392) (lf 1007699) (lf 1007699))) (node (node (lf 99516071190675) (lf 92369177608216) (lf 99516071190675) (lf 99516071190675)) (node (lf 3691421747) (lf 1053941276368257076) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 8560172030501967134728) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227927) (lf 7453376409769309945894) (lf 3227927) (lf 3227927))) (node (node (lf 120409073885339) (lf 8412490002516081475612) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094074909) (lf 1026932871938179148) (lf 4094074909) (lf 4094074909)) (node (lf 14967062742) (lf 7969741114352389636108) (lf 14967062742) (lf 14967062742)) (node (lf 3457353) (lf 8781623061066245931070) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2483134469) (lf 774704907143184412) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707362447494) (lf 963862685677174824) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 7047094281) (lf 882780302010253320) (lf 7047094281) (lf 7047094281)) (node (lf 61030076604459) (lf 882809985133166614) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187975) (lf 1035944471856726100) (lf 1187975) (lf 1187975)) (node (lf 90673421238059478307651596) (lf 8634112148975479734316) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040845519) (lf 999873890375352328) (lf 16040845519) (lf 16040845519)) (node (lf 7986798679) (lf 7305793446681575456800) (lf 7986798679) (lf 7986798679))) (node (node (lf 7822230220957885309074) (lf 98966247473176) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4094074917) (lf 117659958689846) (lf 4094074917) (lf 4094074917)) (node (lf 1777753) (lf 8781695088973470040072) (lf 1777753) (lf 1777753)) (node (lf 3178785) (lf 7674701312056231444522) (lf 3178785) (lf 3178785))) (node (node (lf 88521223397525) (lf 8633895967397272535068) (lf 88521223397525) (lf 88521223397525)) (node (lf 499745) (lf 963886874932985940) (lf 499745) (lf 499745)) (node (lf 7181492323) (lf 8191291194421656813580) (lf 7181492323) (lf 7181492323)) (node (lf 3359063) (lf 8781560015069509140550) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2751668233) (lf 11274616843) (lf 2751668233) (lf 2751668233)) (node (lf 2751766537) (lf 7527082324569524437036) (lf 2751766537) (lf 2751766537)) (node (lf 129207314784459) (lf 114357464334372) (lf 129207314784459) (lf 129207314784459)) (node (lf 7315742765) (lf 972891874627551254) (lf 7315742765) (lf 7315742765))) (node (node (lf 5435957257) (lf 1106016) (lf 5435957257) (lf 5435957257)) (node (lf 7449468971) (lf 8043699249423435006004) (lf 7449468971) (lf 7449468971)) (node (lf 6107603027) (lf 792708304429416456) (lf 6107603027) (lf 6107603027)) (node (lf 1007675) (lf 855780690384781348) (lf 1007675) (lf 1007675))) (node (node (lf 13745439023113) (lf 8634031073187070640152) (lf 13745439023113) (lf 13745439023113)) (node (lf 1107989974220161190) (lf 112162668904506) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 52233044189259) (lf 8781316788803793485836) (lf 52233044189259) (lf 52233044189259)) (node (lf 3326251) (lf 7674728336952530599984) (lf 3326251) (lf 3326251))) (node (node (lf 6375596055) (lf 8486457122796149047324) (lf 6375596055) (lf 6375596055)) (node (lf 8338874188302428700867) (lf 125358553464916) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304034852) (lf 6125039689778361270292) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3424613) (lf 8560289163674697580624) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 286731) (lf 3359091) (lf 286731) (lf 286731)) (node (lf 12013887651) (lf 6641602578033813061672) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768159698950) (lf 14362214486) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805324288199) (lf 7305793440084505690132) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 42333143965709) (lf 12080021515) (lf 42333143965709) (lf 42333143965709)) (node (lf 90067113590792198824411146) (lf 8412634126500250615852) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112713566560397) (lf 999913474338046032) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407076245678) (lf 7969849208440028119066) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 12013707411) (lf 7895909108658213191704) (lf 12013707411) (lf 12013707411)) (node (lf 7583703081) (lf 8634058110177997701172) (lf 7583703081) (lf 7583703081)) (node (lf 119311307530389) (lf 7969786148149640167432) (lf 119311307530389) (lf 119311307530389)) (node (lf 3178765) (lf 7305676356389798494246) (lf 3178765) (lf 3178765))) (node (node (lf 118757994471572) (lf 6346436651858344083484) (lf 118757994471572) (lf 118757994471572)) (node (lf 104466155454618) (lf 8412670172889455689804) (lf 104466155454618) (lf 104466155454618)) (node (lf 6510321693) (lf 6272613637970259607564) (lf 6510321693) (lf 6510321693)) (node (lf 3375425) (lf 7674737351848366751806) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335435) (lf 756688302966505483) (lf 1335435) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 7896026211044618059816) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436399625) (lf 15704342624) (lf 5436399625) (lf 5436399625)) (node (lf 7047274597) (lf 1044923081459761174) (lf 7047274597) (lf 7047274597))) (node (node (lf 7527046286980775231620) (lf 954875280517398604) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8633913990596238000266) (lf 981879283209945132) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6375989319) (lf 666607513118081032) (lf 6375989319) (lf 6375989319)) (node (lf 679987) (lf 7010555469509138186272) (lf 679987) (lf 679987))) (node (node (lf 86321931657349) (lf 774702705234247704) (lf 86321931657349) (lf 86321931657349)) (node (lf 12550840499) (lf 918834385984782390) (lf 12550840499) (lf 12550840499)) (node (lf 119311441748167) (lf 8191246156226359771144) (lf 119311441748167) (lf 119311441748167)) (node (lf 3162395) (lf 8781541983078813581350) (lf 3162395) (lf 3162395))) (node (node (lf 981886983818403978) (lf 6862999529118679597084) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 11732412989545260630046) (lf 13690994764) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332690051161) (lf 8560054939110678544396) (lf 53332690051161) (lf 53332690051161)) (node (lf 3244363) (lf 7969885260326791331908) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10000375941) (lf 954848892238331932) (lf 10000375941) (lf 10000375941)) (node (lf 2751782949) (lf 981877084186689576) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 936830094608564244) (lf 1663051) (lf 1663051)) (node (lf 131407411962059) (lf 1044939574134423574) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1695883) (lf 1026938372113596502) (lf 1695883) (lf 1695883)) (node (lf 96768634470540) (lf 128654404042796) (lf 96768634470540) (lf 96768634470540)) (node (lf 6510223437) (lf 6272586614173472079880) (lf 6510223437) (lf 6510223437)) (node (lf 2023639) (lf 7674737335355692335136) (lf 2023639) (lf 2023639))) (node (node (lf 30238247673875) (lf 102264782405656) (lf 30238247673875) (lf 30238247673875)) (node (lf 12148162708) (lf 1026920777310273590) (lf 12148162708) (lf 12148162708)) (node (lf 53332287348761) (lf 666609713080860684) (lf 53332287348761) (lf 53332287348761)) (node (lf 3227941) (lf 8781505956480817807402) (lf 3227941) (lf 3227941))) (node (node (lf 87971467575444) (lf 7896044218846057807900) (lf 87971467575444) (lf 87971467575444)) (node (lf 4765294659) (lf 117661971955796) (lf 4765294659) (lf 4765294659)) (node (lf 15369789603) (lf 81366276554772) (lf 15369789603) (lf 15369789603)) (node (lf 3359067) (lf 8191327255104513048646) (lf 3359067) (lf 3359067)))) (node (node (node (lf 92919001391241) (lf 963864887586111532) (lf 92919001391241) (lf 92919001391241)) (node (lf 7046832169) (lf 810742497369554988) (lf 7046832169) (lf 7046832169)) (node (lf 8043708269824413548682) (lf 891809491497566256) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315693645) (lf 1071975465952673814) (lf 7315693645) (lf 7315693645))) (node (node (lf 9731940489) (lf 125353654616164) (lf 9731940489) (lf 9731940489)) (node (lf 11879702699) (lf 918833287546896436) (lf 11879702699) (lf 11879702699)) (node (lf 14295916739) (lf 972852292208590856) (lf 14295916739) (lf 14295916739)) (node (lf 892989) (lf 972874282441244708) (lf 892989) (lf 892989))) (node (node (lf 2214797335) (lf 117657945423896) (lf 2214797335) (lf 2214797335)) (node (lf 450613) (lf 8486457139288823463994) (lf 450613) (lf 450613)) (node (lf 104576584825608357357961290) (lf 882782497342144524) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3457325) (lf 7969885249331675054128) (lf 3457325) (lf 3457325))) (node (node (lf 6509830173) (lf 8412679153700431380508) (lf 6509830173) (lf 6509830173)) (node (lf 6778691653) (lf 1053958868554301524) (lf 6778691653) (lf 6778691653)) (node (lf 127558718603460) (lf 7305631310497920057364) (lf 127558718603460) (lf 127558718603460)) (lf 3359079)))) (node (node (node (node (lf 548899) (lf 3449251) (lf 548899) (lf 548899)) (node (lf 55528357437477) (lf 8043555127638289121320) (lf 55528357437477) (lf 55528357437477)) (node (lf 127008023109831) (lf 14630518874) (lf 127008023109831) (lf 127008023109831)) (node (lf 127008828350631) (lf 7969885233938512265236) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 81000833945388945089052676) (lf 963870384875814966) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 96218878664867) (lf 7896161321232462676012) (lf 96218878664867) (lf 96218878664867)) (node (lf 936861435992506508) (lf 1044957167193227358) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129856716849) (lf 747685501624156192) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 945853788618653843) (lf 702645112269930520) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 97318390276241) (lf 98963563479092) (lf 97318390276241) (lf 97318390276241)) (node (lf 118761551708308) (lf 7969849198544423469064) (lf 118761551708308) (lf 118761551708308)) (node (lf 3211535) (lf 8560081975002093977638) (lf 3211535) (lf 3211535))) (node (node (lf 1269787) (lf 8043537106642709839900) (lf 1269787) (lf 1269787)) (node (lf 499771) (lf 116561923440716) (lf 499771) (lf 499771)) (node (lf 1826911) (lf 7453205258689818394636) (lf 1826911) (lf 1826911)) (node (lf 3522881) (lf 8781541996272953114686) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597603) (lf 954846693215076376) (lf 1597603) (lf 1597603)) (node (lf 100617059377319) (lf 918826689403387944) (lf 100617059377319) (lf 100617059377319)) (node (lf 5973352517) (lf 128658162139236) (lf 5973352517) (lf 5973352517)) (node (lf 7047258153) (lf 855775192826560534) (lf 7047258153) (lf 7047258153))) (node (node (lf 253963) (lf 1035940073810214988) (lf 253963) (lf 253963)) (node (lf 33538393350187) (lf 1026915279752134700) (lf 33538393350187) (lf 33538393350187)) (node (lf 14027448519) (lf 720650709317632008) (lf 14027448519) (lf 14027448519)) (node (lf 2023603) (lf 8781442900588476366880) (lf 2023603) (lf 2023603))) (node (node (lf 117108257235077) (lf 94568200896536) (lf 117108257235077) (lf 117108257235077)) (node (lf 12282388643) (lf 7896161326730020814902) (lf 12282388643) (lf 12282388643)) (node (lf 122609976631495) (lf 8191264170624869285896) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293467) (lf 8560289140584953397286) (lf 3293467) (lf 3293467))) (node (node (lf 18143888236565) (lf 8412526031313100505116) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819316910) (lf 125358016593996) (lf 12819316910) (lf 12819316910)) (node (lf 53332287299617) (lf 8560081960708442816524) (lf 53332287299617) (lf 53332287299617)) (node (lf 3457357) (lf 7969930296323065118788) (lf 3457357) (lf 3457357)))) (node (node (node (lf 73735) (lf 810740301231980584) (lf 73735) (lf 73735)) (node (lf 26940786663433) (lf 1035920280117837864) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291179273090748661770) (lf 936836691678330912) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130857656139978) (lf 936856480001851414) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 927837190414745734) (lf 119856096346202) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 11812577420) (lf 819754094670823476) (lf 11812577420) (lf 11812577420)) (node (lf 14027440332) (lf 7231844327605877866504) (lf 14027440332) (lf 14027440332)) (node (lf 16577650871) (lf 765703198936973348) (lf 16577650871) (lf 16577650871))) (node (node (lf 47832447000599) (lf 8486421091800106762264) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228309031) (lf 8486529194683838267446) (lf 4228309031) (lf 4228309031)) (node (lf 5973385241) (lf 7010429357724455305228) (lf 5973385241) (lf 5973385241)) (node (lf 3227943) (lf 8781587021274110623786) (lf 3227943) (lf 3227943))) (node (node (lf 2214846491) (lf 8043699236229295472668) (lf 2214846491) (lf 2214846491)) (node (lf 13624713411) (lf 8634058127770183745620) (lf 13624713411) (lf 13624713411)) (node (lf 15772442819) (lf 6272586620770541846548) (lf 15772442819) (lf 15772442819)) (node (lf 3342687) (lf 8781650087062056714310) (lf 3342687) (lf 3342687)))) (node (node (node (lf 756688309476966532) (lf 11543863340) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 128104984289447) (lf 98967589650476) (lf 128104984289447) (lf 128104984289447)) (node (lf 8634058124478159274122) (lf 999895882152001584) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856929895) (lf 7231844337501482516506) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10805715081) (lf 15436144742) (lf 10805715081) (lf 10805715081)) (node (lf 11745452199) (lf 954862083492184116) (lf 11745452199) (lf 11745452199)) (node (lf 14430134419) (lf 7010510420318724866056) (lf 14430134419) (lf 14430134419)) (node (lf 3195139) (lf 936853181466918948) (lf 3195139) (lf 3195139))) (node (node (lf 5972893719) (lf 1053925882802733080) (lf 5972893719) (lf 5972893719)) (node (lf 434201) (lf 981886979791339578) (lf 434201) (lf 434201)) (node (lf 122610245001371) (lf 972854491231731724) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309873) (lf 8781587024572645507120) (lf 3309873) (lf 3309873))) (node (node (lf 88521156264080) (lf 1035913683048071196) (lf 88521156264080) (lf 88521156264080)) (node (lf 125908377182403) (lf 8634058128869695373398) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029942616135) (lf 8560009907512451268628) (lf 61029942616135) (lf 61029942616135)) (lf 3441003)))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 1204357) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 774711502401011752) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1035945575865442438) (lf 14630649946) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 9076870068535266394310) (lf 720660604922314774) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 112711552868493) (lf 12214255627) (lf 112711552868493) (lf 112711552868493)) (node (lf 129204227498147) (lf 8486457131592242069548) (lf 129204227498147) (lf 129204227498147)) (node (lf 1695823) (lf 5903588682303826657288) (lf 1695823) (lf 1695823)) (node (lf 13577312605488510795824) (lf 999887084515000352) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 46732801155093) (lf 756688306724732952) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318457409680) (lf 1026919678603984948) (lf 97318457409680) (lf 97318457409680)) (node (lf 1761367) (lf 7305793433487435923464) (lf 1761367) (lf 1761367)) (node (lf 3326223) (lf 8191210143922015158310) (lf 3326223) (lf 3326223))) (node (node (lf 85232590831888008332066826) (lf 92369446043676) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 499765) (lf 981896875395989580) (lf 499765) (lf 499765)) (node (lf 52232909938767) (lf 891789696731217932) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260743) (lf 8560226103384309628990) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1409359877) (lf 1053925885017407512) (lf 1409359877) (lf 1409359877)) (node (lf 127005875298467) (lf 954855486422417448) (lf 127005875298467) (lf 127005875298467)) (node (lf 5973254153) (lf 15435956326) (lf 5973254153) (lf 5973254153)) (node (lf 15638257833) (lf 1044926379994693654) (lf 15638257833) (lf 15638257833))) (node (node (lf 647199) (lf 13691347020) (lf 647199) (lf 647199)) (node (lf 33538393350181) (lf 11543511084) (lf 33538393350181) (lf 33538393350181)) (node (lf 14966972619) (lf 891787497707847688) (lf 14966972619) (lf 14966972619)) (node (lf 135255098540210) (lf 7969849211738563002400) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 117110136348821) (lf 810731502253277208) (lf 117110136348821) (lf 117110136348821)) (node (lf 6863008549520194945170) (lf 963870382258569270) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1108007568621101266) (lf 8191327221019652587528) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3440925) (lf 7969786166841337839658) (lf 3440925) (lf 3440925))) (node (node (lf 85837127663781805736280084) (lf 6863008536317934354460) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516145) (lf 1053954470507790412) (lf 516145) (lf 516145)) (node (lf 12986944727638820388896) (lf 8191210129628363997196) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3424597) (lf 8560262135479863541828) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1122439) (lf 1026913083346157608) (lf 1122439) (lf 1122439)) (node (lf 57727112241161) (lf 126455112319016) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410416455883) (lf 1044923082332766240) (lf 120410416455883) (lf 120410416455883)) (node (lf 1071985919098699946) (lf 999907975236206614) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 3288473613) (lf 14630871130) (lf 3288473613) (lf 3288473613)) (node (lf 4228259887) (lf 837768493180338228) (lf 4228259887) (lf 4228259887)) (node (lf 14027440272) (lf 8191075019440519381000) (lf 14027440272) (lf 14027440272)) (node (lf 1908953) (lf 855777391849848868) (lf 1908953) (lf 1908953))) (node (node (lf 84023517546408279848181766) (lf 8043735262827291246616) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 34638307581975) (lf 126456051843126) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384921) (lf 7674512144379207122956) (lf 14564384921) (lf 14564384921)) (node (lf 3162411) (lf 7969849220534656024624) (lf 3162411) (lf 3162411))) (node (node (lf 2080595991) (lf 7896161312436369653788) (lf 2080595991) (lf 2080595991)) (node (lf 14161600707) (lf 1053958868151566420) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304280644) (lf 7453178241490100633620) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3490145) (lf 8781623067663315697738) (lf 3490145) (lf 3490145)))) (node (node (node (lf 221195) (lf 963869285632622644) (lf 221195) (lf 221195)) (node (lf 127555161366694) (lf 8412553061706957799468) (lf 127555161366694) (lf 127555161366694)) (node (lf 42336231399437) (lf 891820486613844036) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503521126143398363182) (lf 7969714100451206758426) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14027071633) (lf 15704580202) (lf 14027071633) (lf 14027071633)) (node (lf 16040452263) (lf 116560312827956) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 8781397851398063046664) (lf 1744981) (lf 1744981)) (node (lf 3318163) (lf 1044942872669356068) (lf 3318163) (lf 3318163))) (node (node (lf 2214797321) (lf 1026904285441196056) (lf 2214797321) (lf 2214797321)) (node (lf 1531963) (lf 125356808634426) (lf 1531963) (lf 1531963)) (node (lf 122060489179290) (lf 6493947545257412608012) (lf 122060489179290) (lf 122060489179290)) (node (lf 3522869) (lf 7305793463174249873470) (lf 3522869) (lf 3522869))) (node (node (lf 10805772432) (lf 8634103132980131954716) (lf 10805772432) (lf 10805772432)) (node (lf 125908377182341) (lf 1035945568885276758) (lf 125908377182341) (lf 125908377182341)) (node (lf 108203214782563847118798918) (lf 999880487445233684) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309935))))) (node (node (node (node (node (lf 548869) (lf 3457393) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 1053928082228723740) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276964839556) (lf 1035945569556414550) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 135805726957799) (lf 7969786154746709934100) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1400971) (lf 1053941278180196404) (lf 1400971) (lf 1400971)) (node (lf 58827831877675) (lf 7822338316140471222316) (lf 58827831877675) (lf 58827831877675)) (node (lf 100344827939109294114897932) (lf 972886379418288198) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131407344877742) (lf 7969741122048971030554) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1812111379) (lf 6641530511643681980440) (lf 1812111379) (lf 1812111379)) (node (lf 62125695672361) (lf 963869283820683316) (lf 62125695672361) (lf 62125695672361)) (node (lf 102762974726246480931749908) (lf 7231916385199915925512) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3227913) (lf 999917870841004068) (lf 3227913) (lf 3227913))) (node (node (lf 119307280490633) (lf 1053925883205468184) (lf 119307280490633) (lf 119307280490633)) (node (lf 105015911276699) (lf 7896161338824648720460) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241869853) (lf 7674539165976971395084) (lf 6241869853) (lf 6241869853)) (node (lf 3277119) (lf 8560172060188781084734) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1335431) (lf 3539325) (lf 1335431) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 810740299420041256) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4765294601) (lf 126451354222688) (lf 4765294601) (lf 4765294601)) (node (lf 9076870067985174806694) (lf 936836688792256534) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 6346382602072256233604) (lf 102263910432826) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 6862972516324592599178) (lf 8634040091381441675308) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5302214727) (lf 7453115184498247565320) (lf 5302214727) (lf 5302214727)) (node (lf 1007667) (lf 7305658338692754096160) (lf 1007667) (lf 1007667))) (node (node (lf 117108257235091) (lf 6641602569237720039448) (lf 117108257235091) (lf 117108257235091)) (node (lf 3959857203) (lf 128654940913716) (lf 3959857203) (lf 3959857203)) (node (lf 52232641372183) (lf 7453376393276635529224) (lf 52232641372183) (lf 52232641372183)) (node (lf 3277079) (lf 7674737338654227218470) (lf 3277079) (lf 3277079))) (node (node (lf 120409073868947) (lf 8486276978811053899804) (lf 120409073868947) (lf 120409073868947)) (node (lf 4094009373) (lf 1035940071327137868) (lf 4094009373) (lf 4094009373)) (node (lf 14967062734) (lf 7010528436916257636364) (lf 14967062734) (lf 14967062734)) (node (lf 3490121) (lf 8560289153779092930622) (lf 3490121) (lf 3490121)))) (node (node (node (lf 9463472261) (lf 810733704162213916) (lf 9463472261) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 8486466136592473571368) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047159817) (lf 855760903269236748) (lf 7047159817) (lf 7047159817)) (node (lf 109412288176133265261609034) (lf 891817184522125334) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1433745) (lf 116557561593940) (lf 1433745) (lf 1433745)) (node (lf 90673421238057828838834188) (lf 1035922479812231212) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8781650092566125297862) (lf 1044909887320145928) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7986798647) (lf 7674728328156437577760) (lf 7986798647) (lf 7986798647))) (node (node (lf 7822230218758660702340) (lf 819738701508034584) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3557072917) (lf 981884780768084022) (lf 3557072917) (lf 3557072917)) (node (lf 53332287348821) (lf 666609712141336588) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211553) (lf 7969849217236121141290) (lf 3211553) (lf 3211553))) (node (node (lf 88521223397517) (lf 100066027552796) (lf 88521223397517) (lf 88521223397517)) (node (lf 401441) (lf 8412679184486756958292) (lf 401441) (lf 401441)) (node (lf 15504023779) (lf 8191327223218675843084) (lf 15504023779) (lf 15504023779)) (node (lf 3408215) (lf 7969930297422576746566) (lf 3408215) (lf 3408215)))) (node (node (node (lf 79790579942186610048679940) (lf 11275427880) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7046766629) (lf 7822230229749414133804) (lf 7046766629) (lf 7046766629)) (node (lf 120410416439491) (lf 118755510911012) (lf 120410416439491) (lf 120410416439491)) (node (lf 7584194661) (lf 999913472794427414) (lf 7584194661) (lf 7584194661))) (node (node (lf 3288604689) (lf 1138784) (lf 3288604689) (lf 3288604689)) (node (lf 4228243495) (lf 918833286473154612) (lf 4228243495) (lf 4228243495)) (node (lf 6107619411) (lf 882780298319003656) (lf 6107619411) (lf 6107619411)) (node (lf 1007725) (lf 882802288551657508) (lf 1007725) (lf 1007725))) (node (node (lf 1677910037) (lf 954846691403137048) (lf 1677910037) (lf 1677910037)) (node (lf 135252682399922) (lf 8043735281518988918842) (lf 135252682399922) (lf 135252682399922)) (node (lf 52233044189211) (lf 76968230043660) (lf 52233044189211) (lf 52233044189211)) (node (lf 3375405) (lf 7969876242132420296752) (lf 3375405) (lf 3375405))) (node (node (lf 6375858207) (lf 8634031075386093895708) (lf 6375858207) (lf 6375858207)) (node (lf 1613893) (lf 8634112170965712289876) (lf 1613893) (lf 1613893)) (node (lf 128108474425541) (lf 6272613642368306118676) (lf 128108474425541) (lf 128108474425541)) (node (lf 3457381) (lf 8781695128555888640080) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 548875) (lf 3391859) (lf 548875) (lf 548875)) (node (lf 15235113123) (lf 6715389554328785485864) (lf 15235113123) (lf 15235113123)) (node (lf 118211393151171) (lf 1035947767908532314) (lf 118211393151171) (lf 118211393151171)) (node (lf 135805324288167) (lf 7453367392674450538516) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 42333143932933) (lf 12080734260) (lf 42333143932933) (lf 42333143932933)) (node (lf 90068884478223274941366282) (lf 8633995055385167888428) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724033677) (lf 1044949471014486096) (lf 114912724033677) (lf 114912724033677)) (node (lf 1076488969238724782) (lf 7969876230037792391194) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14161191059) (lf 8043483061248158040088) (lf 14161191059) (lf 14161191059)) (node (lf 62125695639569) (lf 119858847760436) (lf 62125695639569) (lf 62125695639569)) (node (lf 117112149942421) (lf 7231979435594699227144) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195149) (lf 8781415882289246978086) (lf 3195149) (lf 3195149))) (node (node (lf 118757524668552) (lf 6641584557038233780252) (lf 118757524668552) (lf 118757524668552)) (node (lf 104466155389082) (lf 8486457149184428113996) (lf 104466155389082) (lf 104466155389082)) (node (lf 6241820749) (lf 7010483400919983849484) (lf 6241820749) (lf 6241820749)) (node (lf 3408193) (lf 7969885257028256448574) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597579) (lf 774702708119928856) (lf 1597579) (lf 1597579)) (node (lf 96218610196643) (lf 819747497601056808) (lf 96218610196643) (lf 96218610196643)) (node (lf 7047159879) (lf 917600) (lf 7047159879) (lf 7047159879)) (node (lf 7584161895) (lf 93461307228182) (lf 7584161895) (lf 7584161895))) (node (node (lf 253969) (lf 981896878281670732) (lf 253969) (lf 253969)) (node (lf 8633913991695749628042) (lf 8412697176895033917484) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449731143) (lf 5682263782215928414216) (lf 7449731143) (lf 7449731143)) (node (lf 111830139851395718072385586) (lf 7305703374689027883040) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 99516339658901) (lf 8412490000317058220056) (lf 99516339658901) (lf 99516339658901)) (node (lf 12148170915) (lf 8412634131997808754742) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881991) (lf 8560181037701221892104) (lf 122610110881991) (lf 122610110881991)) (node (lf 3195163) (lf 8781559997477323096102) (lf 3195163) (lf 3195163))) (node (node (lf 8043618171440365453450) (lf 7822230220953321111580) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015911309487) (lf 8486529206778466173004) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332690018385) (lf 7010555458514021908492) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260747) (lf 8560181070686570725444) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13221601413) (lf 85771235885084) (lf 13221601413) (lf 13221601413)) (node (lf 22542605918217) (lf 981877085260431400) (lf 22542605918217) (lf 22542605918217)) (node (lf 58829979623499) (lf 87969184907296) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411962027) (lf 1071961172301299734) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1433735) (lf 117657073221718) (lf 1433735) (lf 1433735)) (node (lf 11812577450) (lf 11543642156) (lf 11812577450) (lf 11812577450)) (node (lf 7583965261) (lf 7305604282303086018568) (lf 7583965261) (lf 7583965261)) (node (lf 2023607) (lf 7969885240535582031904) (lf 2023607) (lf 2023607))) (node (node (lf 47830433718291) (lf 7822338305145354944536) (lf 47830433718291) (lf 47830433718291)) (node (lf 12148162708) (lf 1035927976699232310) (lf 12148162708) (lf 12148162708)) (node (lf 5973401625) (lf 6124985642184786214924) (lf 5973401625) (lf 5973401625)) (node (lf 3309861) (lf 7453376411968333201450) (lf 3309861) (lf 3309861))) (node (node (lf 87971467575436) (lf 837755300114546716) (lf 87971467575436) (lf 87971467575436)) (node (lf 5033730115) (lf 981901273442500692) (lf 5033730115) (lf 5033730115)) (node (lf 15772475619) (lf 855765297221779476) (lf 15772475619) (lf 15772475619)) (node (lf 3391835) (lf 8560262136579375169606) (lf 3391835) (lf 3391835)))) (node (node (node (lf 6198790635083801870468) (lf 1026915282369413164) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727649128457) (lf 8412526040109193527340) (lf 57727649128457) (lf 57727649128457)) (node (lf 8634004080183119200394) (lf 936845487771353136) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315693613) (lf 6125039693076896153626) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805715085) (lf 15301927012) (lf 10805715085) (lf 10805715085)) (node (lf 11879702695) (lf 112162266251316) (lf 11879702695) (lf 11879702695)) (node (lf 14295916691) (lf 999873890375467016) (lf 14295916691) (lf 14295916691)) (node (lf 761917) (lf 999895880608120868) (lf 761917) (lf 761917))) (node (node (lf 48930482233367) (lf 119856968712216) (lf 48930482233367) (lf 48930482233367)) (node (lf 450601) (lf 116560715481146) (lf 450601) (lf 450601)) (node (lf 104576584825608357357961242) (lf 891789696731103244) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3522861) (lf 8560181059691454447664) (lf 3522861) (lf 3522861))) (node (node (lf 6509830169) (lf 981870487116922908) (lf 6509830169) (lf 6509830169)) (node (lf 55531042086981) (lf 128657088397396) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369781444) (lf 7453205263087864905748) (lf 15369781444) (lf 15369781444)) (lf 3408231)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894308389) (lf 774711501327269928) (lf 55528894308389) (lf 55528894308389)) (node (lf 963883583311200390) (lf 125358956118106) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 135805726941351) (lf 7674755343157132083220) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 81000834017446539126980612) (lf 100064618610742) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 102816082665643) (lf 8043735273822407524396) (lf 102816082665643) (lf 102816082665643)) (node (lf 114362968260748) (lf 5460866824533992112136) (lf 114362968260748) (lf 114362968260748)) (node (lf 62129454063665) (lf 792721498568949792) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1220629) (lf 85772107743256) (lf 1220629) (lf 1220629)) (node (lf 797232803100295312) (lf 12080382004) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 972894631594852500) (lf 8191210127429340741640) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3244303) (lf 7231979452087373643814) (lf 3244303) (lf 3244303))) (node (node (lf 50031738724379) (lf 756690505747988508) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124085) (lf 963882476886474828) (lf 4094124085) (lf 4094124085)) (node (lf 53332690034775) (lf 7674566187574735667212) (lf 53332690034775) (lf 53332690034775)) (node (lf 3547567) (lf 8560199081786545356862) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 83571944194072) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005338443943) (lf 112161460944936) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047094341) (lf 15301738596) (lf 7047094341) (lf 7047094341)) (node (lf 7584161833) (lf 891803990382395414) (lf 7584161833) (lf 7584161833))) (node (node (lf 385035) (lf 1053954472319729740) (lf 385035) (lf 385035)) (node (lf 26941055131661) (lf 1035922479141093420) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966989007) (lf 747672307484508168) (lf 14966989007) (lf 14966989007)) (node (lf 1859795) (lf 7231979448788838760480) (lf 1859795) (lf 1859795))) (node (node (lf 117110136316053) (lf 7822230218754297856024) (lf 117110136316053) (lf 117110136316053)) (node (lf 12282388627) (lf 954863183003811894) (lf 12282388627) (lf 12282388627)) (node (lf 135804653068487) (lf 7969930263337716285448) (lf 135804653068487) (lf 135804653068487)) (node (lf 3326235) (lf 8781650069469870669862) (lf 3326235) (lf 3326235))) (node (node (lf 18143888236557) (lf 8486313007608072929308) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819284142) (lf 8634112166567665778764) (lf 12819284142) (lf 12819284142)) (node (lf 12986944728738600517712) (lf 7231979437793722482700) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3490125) (lf 8191291225207982391364) (lf 3490125) (lf 3490125)))) (node (node (node (lf 188423) (lf 819747500218302504) (lf 188423) (lf 188423)) (node (lf 57727649128487) (lf 92366493712424) (lf 57727649128487) (lf 57727649128487)) (node (lf 99740291233317385855918090) (lf 972865488294707232) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 130857656139946) (lf 1044942872669356054) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1187857) (lf 1053962168901124186) (lf 1187857) (lf 1187857)) (node (lf 1433647) (lf 8412535051706494795828) (lf 1433647) (lf 1433647)) (node (lf 114912791199888) (lf 7305631303900850290696) (lf 114912791199888) (lf 114912791199888)) (node (lf 2023657) (lf 792724797103849508) (lf 2023657) (lf 2023657))) (node (node (lf 84022336846697872777953286) (lf 918817894384107544) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228309015) (lf 1026920778115612726) (lf 4228309015) (lf 4228309015)) (node (lf 6510288921) (lf 7231790286609372577804) (lf 6510288921) (lf 6510288921)) (node (lf 3260711) (lf 7231979457584931782704) (lf 3260711) (lf 3260711))) (node (node (lf 2214846487) (lf 918820092333621276) (lf 2214846487) (lf 2214846487)) (node (lf 14161584323) (lf 119860995244116) (lf 14161584323) (lf 14161584323)) (node (lf 15772442787) (lf 7010456383720266088468) (lf 15772442787) (lf 15772442787)) (node (lf 3375457) (lf 8781695123058330501190) (lf 3375457) (lf 3375457)))) (node (node (node (lf 756688309946753158) (lf 837768496066019380) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 128104447402121) (lf 819749697698054188) (lf 128104447402121) (lf 128104447402121)) (node (lf 1679437) (lf 1044931878425788464) (lf 1679437) (lf 1679437)) (node (lf 61030076833839) (lf 7305631313796454940698) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 11879456905) (lf 15435874315) (lf 11879456905) (lf 11879456905)) (node (lf 12819226795) (lf 8412670159695316156468) (lf 12819226795) (lf 12819226795)) (node (lf 14698569923) (lf 7969741112153366380552) (lf 14698569923) (lf 14698569923)) (node (lf 3227907) (lf 972881979022753828) (lf 3227907) (lf 3227907))) (node (node (lf 2214797333) (lf 83570400690200) (lf 2214797333) (lf 2214797333)) (node (lf 3557105689) (lf 119859250413626) (lf 3557105689) (lf 3557105689)) (node (lf 120410684874907) (lf 693631310845132812) (lf 120410684874907) (lf 120410684874907)) (node (lf 3424565) (lf 8191327243009885143088) (lf 3424565) (lf 3424565))) (node (node (lf 88521156264080) (lf 85769423945756) (lf 88521156264080) (lf 88521156264080)) (node (lf 125908377247941) (lf 981902374027870294) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029942616103) (lf 792714901499183124) (lf 61029942616103) (lf 61029942616103)) (lf 3457387)))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 1335429) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 94569274638376) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466157489704943750) (lf 1053967664244621408) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266394278) (lf 855768595756695574) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 95118293049477) (lf 12214951990) (lf 95118293049477) (lf 95118293049477)) (node (lf 129205167038635) (lf 954857686519414828) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436465227) (lf 630578717038575624) (lf 5436465227) (lf 5436465227)) (node (lf 13577312604388730732592) (lf 1044923081459793952) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 46732801187861) (lf 8412471985918548705304) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318457376912) (lf 125356405981236) (lf 97318457376912) (lf 97318457376912)) (node (lf 52232775721043) (lf 7453367386077380771848) (lf 52232775721043) (lf 52232775721043)) (node (lf 3195157) (lf 8560145025396877279270) (lf 3195157) (lf 3195157))) (node (node (lf 85232590957989897410068490) (lf 6641602571436743295004) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 499757) (lf 8412697194487219961932) (lf 499757) (lf 499757)) (node (lf 105784551419033653416149022) (lf 972854491231846412) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293511) (lf 8781587032269226901566) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483101701) (lf 83571944325144) (lf 2483101701) (lf 2483101701)) (node (lf 6715398561535624495238) (lf 954855487496159272) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7046995977) (lf 15704391786) (lf 7046995977) (lf 7046995977)) (node (lf 15638241449) (lf 792726996127137814) (lf 15638241449) (lf 15638241449))) (node (node (lf 647215) (lf 963886877818667092) (lf 647215) (lf 647215)) (node (lf 26941055082509) (lf 8634103141776224976940) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714443) (lf 909801896485765128) (lf 16040714443) (lf 16040714443)) (node (lf 958565) (lf 8191210140623480274976) (lf 958565) (lf 958565))) (node (node (lf 117110136283269) (lf 8412526029114077249560) (lf 117110136283269) (lf 117110136283269)) (node (lf 1482805) (lf 8412679167994082541622) (lf 1482805) (lf 1482805)) (node (lf 1108004270019068102) (lf 8560262102494514708488) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3473693) (lf 8560081977201117233194) (lf 3473693) (lf 3473693))) (node (node (lf 85837127663781805736280076) (lf 7527091322972686172188) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516129) (lf 128656551526476) (lf 516129) (lf 516129)) (node (lf 1859683) (lf 7969876222341210996748) (lf 1859683) (lf 1859683)) (node (lf 3473749) (lf 8781623064364780814404) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1368199) (lf 1035920282600914984) (lf 1368199) (lf 1368199)) (node (lf 3288670245) (lf 1053934679298490408) (lf 3288670245) (lf 3288670245)) (node (lf 129206509478091) (lf 1071944680097038368) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584194667) (lf 1044943972181000214) (lf 7584194667) (lf 7584194667))) (node (node (lf 5435957261) (lf 125353654517856) (lf 5435957261) (lf 5435957261)) (node (lf 7449485359) (lf 837768494254080052) (lf 7449485359) (lf 7449485359)) (node (lf 14027423888) (lf 8560009900915381501960) (lf 14027423888) (lf 14027423888)) (node (lf 16510681304) (lf 891806189405683748) (lf 16510681304) (lf 16510681304))) (node (node (lf 84023517546408279781031942) (lf 954846690329395224) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015642841255) (lf 128655075131446) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564368537) (lf 7969660049559096819724) (lf 14564368537) (lf 14564368537)) (node (lf 3195179) (lf 8191210149419573297200) (lf 3195179) (lf 3195179))) (node (node (lf 4228112411) (lf 8043735265026314502172) (lf 4228112411) (lf 4228112411)) (node (lf 15235342531) (lf 116555749523540) (lf 15235342531) (lf 15235342531)) (node (lf 107598678076773038304280612) (lf 7674539170375017906196) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3514795) (lf 8781650089261079969866) (lf 3514795) (lf 3514795)))) (node (node (node (lf 352267) (lf 981883684142137396) (lf 352267) (lf 352267)) (node (lf 1044931881915957384) (lf 8486340038001930223660) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 44535388872717) (lf 936856482887630916) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503516619794991923246) (lf 765696601867190298) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14027202705) (lf 15704612970) (lf 14027202705) (lf 14027202705)) (node (lf 16040583343) (lf 8043744285419708792884) (lf 16040583343) (lf 16040583343)) (node (lf 46734814781461) (lf 6494019600652427411464) (lf 46734814781461) (lf 46734814781461)) (node (lf 3482023) (lf 936857579513495588) (lf 3482023) (lf 3482023))) (node (node (lf 5972959257) (lf 125354526933016) (lf 5972959257) (lf 5972959257)) (node (lf 34638576050203) (lf 1035930176393625658) (lf 34638576050203) (lf 34638576050203)) (node (lf 120410617757850) (lf 7010456379322219577356) (lf 120410617757850) (lf 120410617757850)) (node (lf 3211577) (lf 7453367415764194721854) (lf 3211577) (lf 3211577))) (node (node (lf 1335331) (lf 1026906484464451612) (lf 1335331) (lf 1335331)) (node (lf 1026937276964839618) (lf 1053959967663194198) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 108203214755541699262988326) (lf 1044916484390027284) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3342703))))))
set_option maxRecDepth 524288 in
private def p30478 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x91a121c05f0485090602f8240848b017c12242af810e0aba153c087054d0aa604382a88557021c1555009810e4022156c08705591066030841880ef017403b40a9810602a2053c083014d3ffe0428ffe835702140d541a9810a06a20d7c085035d106e030841a883b018420e441780c2105a81bc3db206d4466025902a9fef017c7fb5117808e03b403851158baa00da3b6c8090ed9444e2e4865a9bdf03bc0fe4d959b2a06dc0da8d5a9b2b36540dc8deea223160480747fb804a00cc20c459d8b3a057c3948789075916762ce87fb0759107e030841ea13b095484e50e38b4e16a4862c4f10afd1e263e98788a13b038c871508d83ba1ece1ac909a8eab0b9c0ef837f211a0eb43aa88130f091d663c587b28e5b205c39646fb802e1bec3ac471381ce020486285b5213a1c4a887c10502c6055a886c0852205442e019801d080901ce02e8072a213042c01b475f8ebe0a4a805c0872015405e02590168e3303d403840c18e320302862c49f2189441e07f9105896a0352881c0ff220312dc06a472584f201ca38bc055018201543898717102e204c381872500ce055c1248353047d43fe03f90c6a1fb1cbc3cc50fb87a243a287cc2e1211943de07f90f2a1eb1e643d5c8190f5543ce04382ed01a911c60448470a14b03048528158a1e303c48774475811211d2877c05f05de0352876c35d218d1c7638e80c0a1d701540b58158a1d3191422c50e78e260302872d08f044d438e0b8909a8ff71fec060480f903e203c35750af80aa093c01f8066a13f05ac070825505b6426e02a909f0fa61d641128011000a426a84fc0550e161ca485747fb8e321e1e3fd87868deb005c060909f0de91d8e3e98762a1c3034c26e47a18f161e8238ac7150181437e3838710851b0dfc14650dd8b02139c2cb856ea1b70bc41da50d980fe0a3286bc05d009203dc03949e7a1ae046408e89e6a1af259408f89128df71f4c37d50d585de08fa869c6730c4d1f3e40f87ce8f77429c3b0471b8e3603023c0c81f0f751c063808780900f03bc40350d189720352867c4c50b4d43360248074936f03b44db475f8182427c3af475d902e1d72865c2050bf608b2864c8130ea91c1e4098706a18f015c06090a502bd431607580c0a18720a43c050c181fa07f2387c8190e1d1dc63b88310a01b1abc378900d101942fe2ef90958d5e42543f050b380fe016410290b3051e1d4c85ec8190ebd42ee02c90b2936f020c02380a6934f269c4db821913f542e638b80c08f37204c3cd50b78b4e14e285ac7590fa61e7a859c205044d2dfe1438b7ea1630f44293840ca09705c484546f98092412a379c05701c609ac0b880c10e261c5c37986f90e061c94857c0670006055a3b9c70f10321dca856c089215712cc06a50a9a14a03023bac7750181429e4098724a14b1c9440987168eeb1c6482381568dfb1bf43ba48078106072c4034721902e1c8284bc057007e03840b5908b80ce030484587028e671fec3994751a12e1d42851c1dd02ad01c602e8070a143205c3a8406f80ba01ba397c8190e5d427e40c8714a13b1bcc3a2c74503e106b604281ac8e4f1c9c3fd8756a137055c03390998e42425e40b87028e3f206438f509590522032422c1b7108940d60449034a1271bf43ac509185f60da23f9c81f0fe5423e3ac80c10dfa1c6a846c20504491dc606087712117205c3894807809a029a03ac05d00e91bfe37f8806a113012c80c5087899212420d8c0850361421626085aaa107082410586bca103026c24d507f825e41f2294c6c5081614a283ec32b069941ee1da907381a616a23c6c6f10b7641cc40e47018e021e3283bc4e90ab241da83cc12f20e941de09e8514a0eb0cb41a65073903e1f62838c1f302620732837c4e90ab641b60988514a0d7152c2058fd08f7b20543de506982221af23dcc7b90f9b20a43e650678a521ee43e2c8290f8941961c6838f06720aa23bbc8150eed418e17b82a6a0c30bd4154505f87ee124226fc4650921135626a80c909bd4176360854909c6140282dc01d006610026dfcdbf057e3d9a82cc535022915061ed8540a0af022425d83db08e9415682a8d37085634aa82ad04f1a7610bc6945053862241463a888170ee1413e22084291a5d413603084190da2105a825c05d01ea060c03850498f3a411e3fd8726a08b018425d904388321836301860d0d794106196834aa07f03340688036a07b199c81dc6bf0bca40e637887e5102a208281bc0610976105a81ac4bd08e940ce36685a4a053017407e9028a063131406a502f8d621adc29e502d8d961b7a815c0f500ba40a60c48070a04f12dc26e50258c821b2c35e502381f60c72810c2f30d19150604484bb08d914ee2a086b30a75405604483d52029407e25a901d80c20f4c20c501b896a137280cc05d01f201ca80bc05d01f201c280ac489096611b2809c4b5082d40462c286e3089e198c2b6900f8de21f34806c8291035402e17c82aaa013081c15347e3903e1f8a161c6e30b0a19c416190078de21db44048822a00b1b8c2c2844f0ae1400e30c8ff6a00316042b74fff822606aa4e7c3950742273a7fec4ed09de00da7fdc66b06121a7a7fcc6e506520eac1ca83809fef081c17a82469feb1604371859709ce15b27f9c54b099a3fb27f8c6690b16120a7f7c3090cd60b0a7f6c40b0891) (ReplayFast.packedGroup 6 0x42e2901c24f04020872900c13306a147fe1c481a8a3fb03ec06a51fb898610728ecc66723b147e6278919ea3ef170c2f151f5a3de03540428390a3e711ec23c8d5682e7357c0b98d46a1bf03f40778d5c9cc3397c73085f71c6d1dce30c82468527031c0fe4199808a1dca004c4ab0c8a0b9406f847b012a1c343ae879708aa115c004801522fe06641494093a1be024a8f8c7dd104147be04382f701a947b632b9056a3d704140848d48a14b015c85251e98ba21b4c35e51e78192031c34551e585b2080c159828e8ee711ec15f80970ee60c428f1c0d30192090400f8072a3c314bc8e4c4c1083942a625d91c88e7f075c854815c874f0e2417b83b086430e2483141c18b260e9c04884870e7e070218cc321018e0c628efc0a503a547761ce8ae093970e844e551db86ae38e28ecc5c10bbd475e27185470a0542fe2e090bea3ab04bc1a6414b821606a20a2c14b003a05128e9c73b0fb1474635b85e8a39f0bdc1db51cd89d6144a8e5c6bf102147261ed8418a38f1f943fa4407814a0b521ffc3ff0042101a8e2c8110dfe1a7a8e1c6b90bdd47063e08820a37f13ac28a51bd865a0e428ddc7810fc617743548500a37313ac28c51b78daa150a8dac6d506cd145e27485168c9720443fb864aa3671adc2f551b189d214528d7c1a5235b11942bf51ab87ee17ba8d4c29f0721469e2e48654a34b11942bc51a38b9a17a28d0c7d90b6d467e0d2857aa33b173401b519b8f7a140a8ccc2f70769465e09d8518a32b17342e58036a32717242f751838b06460a8c8c13d069d463e14f8656a31b17242f5518b853e0e2a8c4c32d0715461e09e8350837f07b40df51858b86192a8c1c4e50ae11cfe3da873ea30301643cf879b212642e40068226a2ff020425587dea2fb020c07780d4a2f7013c054517981fa44028bbc0570a4e2094824815ea2e7010c02b80db22e6207c8bac7210e1945ce0dd8092a2e3173c32a516fa2de3db421e8f62a2df109c2188f66a2db011c054516b8b4213c42bc51698b9e1a2a8b3c35702ad4596088832d0351454607b804b22a1071608581c50351458e0d481ad022615e21b5c2e1040a0dfc1ae836aa2c3130c1f251158bae44528afc0fb22bb05840fe515b87be0f7435e515981f607f23afc07f05c60dfc3af5157a16610028aac4b50831454e25c868ca2a309e403947bb8f760a4a1b5c36b0525453e178831c8ea30804857875104490c5e1698316a29b130c20c514b86560d2a8a4c0ff063d451e179831c8e8b1c843a25145803601ca8a1c5c90bd145061bf81df033544fe1db913d86660e4289dc2f1220544e60a1814b021a0d2a89bc68d0d161d1e2e7865a8e1f03dc03841f183e202543878746a26b42cc2025133898a447a898c3d3082d40c617f9030a25f173c311512d8e4e08aa895c4b70b5144a62da81f0a24f12d426b512587a614bc20b5123806a100a829c2db0bee1a4c8298226a243149c0af511f85fe1a32887c35307611d8628e85f3083d0dae1b58760a20f1e5437850fb89860352875c2ff07691f2e3e586aea1d303b4039472d82120754388870d214e1cb40ab819b06a6439e1be83b0a1cb0f4c20250cba132019a859c3d907ae1af2858c0672132428a84fc0f503060124037509790421f742db50558f6e20821b5d0c921f10d8e1b186b506d51c5e02f87168b3b079c2ce504f80b24392821c061208541160248070a003075c84b4ff187b641123aac0590ea90a3603f828c9fdf02048744829810243ea413c05b2195209625490b0904718a482a481f83ae443a392c0610e49207603091069033075c875481783ae427a40ac2e12165204e221904e80cf0154033464b8dc2192a324c6e10c91191e37086468adb1b8c2b645e18d7e17822f1c6bf0bc5066e03e819a844b0164112409780f6025a147c07f051d067603e819c833f01f40cf409380f6024a22ac08108a9103602d840c84530164114422d80b208b2113c059044d08ae02c822a82bf015c0af415980ae05620adc05702b5057602b815c82af015c0ab44538102114a22bc08108ad025603d8094901313447f843498d860d22282c6c10a09142636085088a0f1b0428345038d82140a149c07f05251166040845887031b941c045718dc615c22b7c6e30add1ffe371900087071b941c145018d821402148c07f05211ff61cf8fee8bcb1afc2f245dd8d7e17722efc6bf0bbd1f2640a87c88fcb20543f247f9903e20723b4c81f0ed11cee40f873a802f204c00b474d90261d323efc81721cd1ea640b87f88f2f205c3d447958f2e1e523c1c7970f051df63cb877c8edf1e5c3b747438f2e1d0a3eec7df0fb91f463ef87d08f971f7c3e547c18fbe1f023dbc7df0f6d1e9e3ef87a68e831f7c3a047f790121fda3dac8090f691e9640487a48fcf20243f346f790521bda3f8c8290fe11fb641487ec8f171e2c3ff47d58f161f523e9c7d30ff91d3e3e9874e8e9720643a546f1904e1bc2410c8250de1207640e86f09037206c378481190461bc2406c8210de11abe40886ae8def203435740178dee005a87cc05921f1428e08480572145435602f90d4a1bb1b8c86e5061810e4182831c08720c5404e0309012a23b03e480d511b81fa409a236c08908d902b604180ac8157020c055500380be400a11fc05f047d11be044846e88e70224239424780be)) (q (ReplayFast.packedGroup 6 0x420c1778240a54b013c05352a3809601c293fc0f724fd4a8633685dca4eb0e74192900c8e9b17ec93a47118e221d3410f529f8b061394280529d8f024a6e3ec85bc83e3010c0f84d33840234ca8f8d1f10b794a662b185a2a52f075c07390a4a093412420652958a3a2062949c4fb0d7936260dd81b51b114a460f2852702b14a3e1f685491f594a369468439087e3f2a946cfab088a3eba04ac1bb01b602520f8c1bb03e1336635b851899af335466c842119ad33062108cc09e6b10ac79a528b857e025a944c5c70bd14a1e1438ff8a50b018435b86b10a8549ee218842d08663f8a903c205209d42ee17090ba8ea3093c3a84feb8daa484a7eac013081934ce125927a995334cc23e8ca89cff160c73f4ec79d8a10b47634fd39fa6110c2228fce9fa73f1c2238fca9e6b10946904ed18b8619842ef4e778b8e17aa72fc6b70d6214fa6c1c5c70bdd33263d587528c4b17042ee46218c4a1ac43104c9d993a39dc0dc8d92993b06ec0da8d8299371c840ab489588ca195239fc35d05ce1cfa41fc0a5093520de0ee92068faf1f5c64e81b919911f5e0dd81b519351bd610c866f0bc9054644a86dd0fae0544062816103fa20dc37a816d107d39762c485b8907f018402e8cc7085632f241bc061088a10b472f816b1da11bd6030805d19be10ac66b41518fae20fc44a80d10b52157441b414d82a2053437a4d418cce48e241fc06100ba20fc7e984451a5920fe216842b1a8120de41b84d3107d225644a87d700c2017479a8d3d085a3f3267cc4e30a0122563eb80611e6a14ec9418895088633e244ac8950852397279bc6cd1e6d3cae06880610b523cac2d34f3780c2389e274853e99f3018402e8d3d198a149469647d78fae033c030805f00ba3cd429d8f371a7a331467c8d2d06b2149471388949e6f1f5c79a806101a2031426e8fe108623f2279ac0d100c216a42d386cd1e5713c429f4cb582ea32d26e5c16d1959234665a8167196105ee0be817b02e2372a449c22d0e4e057a3ebc7d702c2034406281fd09ba224a44cc8991e6a3cac2fa8f36913322647e985f71fa922662fc85fb1fd51f5e36e88410aba157c2a29283250a23443eb889891a34a14068855d0b52397447a840b11a14a1606880cf00c2017c36591698c4645a43124e5d80c2017c72e83591e554a0e067805f1c4f0d8c367836906660ed244bd1c30695224e02e8893198205b466c489382fa05c471347d7912e22543eb8892a50349548d047cb8d8a1f2c29447d78b12138c29485b70f8b1f143eb527f84f201da93ec6510ca6187293dc2db209d1ece0b887b2a4f31adc35d8210a4ef080493ac2e9044d49ce2898146a4e3012c03a526fa07e1062936c3d508d9041e08381b9033915ce2b981b0a4d7420c11f52698ad6067a933c1e705d60eb28b5c1dd0212057a772c05703ca1c6a40ac4f307c61af23b2c2e104590c3e02884028617078c0af430788ba45aa182c0810c8a0814182904f044e20543ad830b0f1619ea182c305051e1d9485e878b0e2a0c3c33d4305860e0c14772867a9bf30ff42f749e3897e19341f1846e92c337e44b08911023a278a4b0c119023e25826fcc93f136a046c57b4dcd9bf237ec2928dcca4cb017c120802d01a9498e3388482a4c313a492fc6d50d7949761f6925b8b86177292cc6d524af13c42bc90a90a85495633385890aa218c48ddc3ed237513fe35484ff0bc5494e401869ea4a3119424c524f90221ed4243524d8daa14e282ac33102560d3a404c58b20aa2022925c6750b8a191a924c17d030216f2923c0a505a1491602780ac8e8f02240438746900b1f9440252438106021c16946c78d8e17148065241899e1a6291fc5c10d7e40326b9c089010a15f26b6d23f1ae611e46b6523f88f611f472a4f1d9c960d6478e48e791ba165c473523d89a648a291dc63d048d48e68f885b8a46f1abc91ac7c10a0148ce2278ff4a46304dc1a8522f8d720d2a916c11703a13b963e9871a9b5f0aec1598dae9b37366c15b8ee49bab3754109821910b9375642a8215110936362e185de9afb021c6ea8d7d036e06e46f34d7d9baa020c0438d51036a36326bbc083010e02140cb80911aee35f41598d7aa45718a42f54ed59dba38bc1ae8ed49d03154c73fc4e50a0521360448085245520d64268e7f1062047c41a4e7f8236046443d484d9056211c08e884c9aef020c04380851aee39fc15b8e80a45713ac2bf4e6f8076019a300c6010d79363e6c788aa9af3020c0428e6f1ba606ec6bc522990221bfc34c521b902239c63f385dc9bab020c04380851af639c40dd8dd49b1f0eac44f43818dca0e641c048b790221bfc34e48b38112021c32f86690cce22dc88988b29aff363c6bf4e0b9c1606e46dd4d8fa43637a40dc8d8e9aff35fc739522789ba125a912ce8d1d7a06dc6dd50c5811202148625223810602140e75221810602140e8521f86da21da6c3c1bb036a361a8cdd19b101948768e085009baf1f8c3fc86a30bbd35fe6eb81bb1afd486e0da81b71aa948660dc8d98a42f0bd41038240a42b013c055521389d2144c29e853f098240721c0c665050e206c8618380a423083410786bca41f1af41078390a41b1f3c3ec85b8a41701fc16c871aa1eb129c1e8840d21ea1162904c4ab07a217ec206520782124292745ceb7036e3a2a902c2e703ce) (ReplayFast.packedGroup 6 0xedc83253af809a03c405353ad873e29b29d5c39f26bd4ea65878581162d4e9e0449197006e0f5424d81c90a310aa61c8838d05ee0aa29d2d3a51366161c58553a58b0216344d853a3a74616042c58ba2a7472eb42c28c14a7430ea41c7539f888210ec2178faaa73b1ae41c5539789d64e5a9cdcabd042629629ccc5cd0bd54e5e28991bf07aa0c3a9cac6c317ca4db4550539386661b3c35e5391a7120aa254bca970b022a629c7d38f0b02161c4f0538f979e16344ef439386660e4a9c6c3ed24bb497491ad2350fd14e2e1d0839f133d4e062c89380a01f0e7480753898b9a17ba9c3c5830b1230429c2c55107da14029c1c11706914e062c1858913dd4dfe0ca828507214df6272921ca6f70294169536d87464db29bcc34320194dde1cf8820a6eb160c2c48b0aa6e7160c2c7858917394dc62c1858918294dbe53c8aab02aa24d29b6c219269d4dae08d8944a27f06ac89f838ea6c71b849b15185850a46129abd3570fd14da610b8a1ea6cf007c86a53658d9e0d929b1c58f090946762f885eb07f646729b0c37512d14d7e0f791f0a6b34d4c22e81a5259a15ec35b86bb071a17bc17b83fb05524b5401391eea6630ccc978c6d306d14876360921ca5ab026c0e7933103a1286e1b98a1aa5a71b5429e52c7a0c24b1a90cc1ed03d624f2242c3ef0cc61b04410880d0c961edc3f2848505764862968c66126b1119e332866314c9083696892d320c2022496a81a501a6119c81f857b20ca083435992f0a6bb4d74337866d151d4d7655f867117614d6e10c9218a6b319943318a8ca5a300c401992d093a74d649ad89d30b1627829adc58d0b262e2a9acc58f0b1216444eb47958e861e540f683a107220e2c0ca83a9037e0f24045830105a14d5e3e08508a6ab0a0c8b682d4a6a713e40d3857aa3834704284535187b612ec237513f835644fa9a7c6e10b8619849a6d0390bbd4d2e7fa8c0aa69312cc26e53478d96189a991c0c701924c8a9a2c1ed03d625c29a1c0891ffa144c28a83d5268304a401b533f88ea12cc24d51098112144c28a83d52211465e1fc91968feb1fd43f2925aa3431f3c8d0533d806600840a3533396522c5c5918a290cbe19d49259333266d4cee1ca8adca6730dcc52d533789a618dc34c532f80524cba99ac4f3006d46163309184a6671fc4400533183e6051a997c0d108e94cb626e80fd039d26b61ce89aca6571b3429c53298f821fa2993d00f23054c9610785eaa6470abc01a8474a5db0e7497653218d6e1ac429c531f87ce17a298ec3d50bdd4c6e07e84dca63312fc34553178c72171c98553158b8218ac333921aa62718fc2f8531189a647c2987c7f310061a62986d2f514122fbc94e8c0aa6171b2c30e53098cce4712983c37314c14c161b9836d14614c0e08f811d122d4c062a885491601208e27a86bc9027208c40947b989ca460c3dc8500a36f13d48db52ff86e6297a97ec027019e0aba883c39d220e0f2297dc67517d517f620585fca5f3197c96e52f787da417297ac4d3187d4bce20b8626a53b151c08f81ed253a475a978c369076d4bbe1d089b8a5db0e844dd4b5786da2d5a975c3fb09354ba62a286dea5cf07b48f851c7a38e177a972c2af05da0b52971c39d074226ba970c63124b94b7e62a91f0837b07b40de52dd89a647125e3c54b178d4b6e2a58bc8920f07bc48351d383da16f48e981bca5b3081c17a82aea5af031c15780310351423633a906a8c971b8433085c30c9526b61d0839513592c963708b2696372c9458d865f16392c96333866116491d7e0ef875e9b5f096484641f181b607c23d9c2590f65366e6d78d9aa40b016490241c18ce207027f5c55b1fd545de0f29176a0a7095c829509d85b64272822c0f9208948663309218a573132495c528b808a4a2a79ac4331e693a062c18e80a4d30784934525d8cc24972901c03f2405449e07f9126a2cf0bc48fe49a583c6459a146c2e3051920a62538828904f0b94413482580b6209204ac1891349010e0218094a3ef19848fb524b8cbe492a8ecc62b23b11dce17e8772a3af16248eb481f80ae207a392c0f70e494a9e30292a69e6f156479b50e9808e43a2804c2f520114b56238846f006a0f848cf82aca5a7007c01092d18552034c23752cf834a15f2966c1a5259715ec35d8390a593131417c80d4a24b13048925007834a4ac2162d00705894b1e1998364a58b0bbc12252c386b24af2960c6670bb94afe35d8368a57b080412682248ecb08143b249cb872a272a90cc3ef23ed39f673e92190cd2199c5d852199cfa30cc3368bbc9cfb197c33186611765382e7058e8c9b13362490c8e7ca5774aec36a86d323914aee26086bd22b6105c20c861501254ae6216928c9fa71b4c2e3861c90473f4c411527b81ee0c7a409cfd31a76204c69f4fd3a4f63f4a049c6d506d100ee01d8092a10b14d484252b78cce1794402869a8ae7044c2b952b58e4e0572959c20105ce08928b6c0ed22d94ac6275857aa55f1af485992ad8ba600da955c3d320250ee61c883b8a4e718248a65061840e4182049c0d90126019a4d2c0f500ed03860be80e100cd266625e85750b4d263e2ea84630ca9205640a898f133e085c4d2498f842608544da4815931a266410c898e8d0f00841ea8815065649ca342c68501a61a1a954c29f059d4a9e35886b704ea))) (q (q (ReplayFast.packedGroup 6 0x2b345498875089e25cc2668fde968f1b8c1fb83e7102220843da87dd168e3a4445dd26307ee22f445d897317352d1e1fb88ff11fa2efc4b984cd168d06f60de93a317422e8c3b58bf9183a1344281896f0a9a306c37086c315660e8c9af4ba18d862e842a285130a3613a409892c725960e8c555854d12694b2e2a2851309d21384965855712d94b2e2cb854d20222562963cc0b0a9a26225d0cba107462b345678a930ed613442278fdf9fbe2aaa5d0c6e30d8620843ee8ba10dc61b0c74892cb258e1dac8f884d118194b2e3b58b9a9d231b8c40d87cd0b2e3fd486e9239089e06540f481cd03de04c44ac4ba1987e2efc3b584d1168f302c2cb85b6837b06f424c8e91073a2d1c2c086e320be1324361882123e21f745d08597258f1dac3bd813103de25b2748c0a10106236c7485263889e13342414fdf8b2e46847fa4a8f951e198c332865f15213a4e2ab935e9d2327148d54d838c721b7a5d0d05f099216dc5a3c5450a262b2e35b91aa95632ac43388ba08acf1b0c6168abd182a1b841d186650ace0f9c1fb93a3175a204422787b524c6133c6174567985a2af433283a30dc230540de86c3185e159c9d18bad1022113c3fb924b1b0630a22b3cc2f185a2af433286e120be12646c1877b09921a1461481c90cea159a504c36d168d271635b85cd0b964d0428c497387fa0fd427493bf0ab246c409489730d9a00dc19c86bc92e717342e3926e8f231b3c2af86de8acf159c40886ff0d3218a42f84569897213722b3c5691fbe159c74845698aca15a4749477b8a36146436e91d08ef3197c3328aba8ed713a42ac85128e83188c30f820d8986105a0dec1bd097a169a0dec33f200e415c997820d037a4efc356847108e612cc01a802107c20f8c9a193930abe2b3c5598aab26de2a4c2cb84d11ccd06f6106900720ae06f437086c3089a0e8c33293bf0d5a11c425f931727461d02356c3f70d5a17a436e93bd0a251d9e14293a08e83204440d87f70f9a1d049258c191fea30223a0cc1d1fea3032106c20d03791ab635b93a6841b083455e46a7832a15c2106c44d0dc20e8c36186650d4e20443fb9007185e492c82b820d273630a431f85c70d964c5c31184bf05fa1a2a106d0070d4e30bc1b68b530dc20e8c361866510221db43fe828510361f34378877d089a0ccc106839106920654356857118291a9e8038375274625e41fb85038abe4ee21d2c37512e50836367833307464b1c1849057089a0ea41d79319262e0e941e4878f0fe608321d2c117061219940f481d301160b243b387f1041b492c61441c186121dac3c887fd05920a14045838b03a60ea40f483c8837b2b340e08acb041a2fbc6168589074a30cc61a8219187e4c340de86a30d4a1a9c504811f06920db43bc877b16be1f9c3e086cf0bbe140c31492e8837b0e9410c86c30b1220443b687fd050a4b2c3618589101a0db43f288210e8206542bb81bd138a4e4c2df83ed0bc506f608f81bca61b16241d286c31412047c916880d0eee1f943de834923b2475c35586ad0bbe140c31485450dbe40b43668c08a45b1b8c60d42c78d86203440887770eda0d24163808b245949662ae92458c7a40b28fac1e9039908360e08c2d17de47d410683e1233e4eec5659244a3eb4eec0e09259034a4b349a9845d0af61aec1c682a905ee007c01392d523e949660e08acb185a2fbc922d24507da30d2922cacb18664f3a626c6290dbd2b2e98683a524b20f541f386c3089a3134547924508de12cc5658c2c989b4c3492c81c109120fec616934b17de16241d283e70d864f3c9a9814914124bd408f8551189a47029e7c58918364f2e2a8937ca78b18fc36f530da4b20f540e0820d26b230b49a593bb26564c3461f537d8dc64df2986c3d508ea12fc06480d320ae0c7498b8acd09121b0c18492f5187631bc31791c4841b11cc10692cca4b34f1461693cb03822fbc6c1858906da2d7c92c930ca79b0c2434e53cb83824f149e4d2cd26b208329e2c1c1185a4f149a5d34b187d4f1e19986cf258d4f1699586c3073a360c9e1cc3f18362b3461d86e30ff2200c97a862f1ff54eee1d18acca65716242c08bd498931bd44028ffa977b00dc19c92ae8e7b086481d41c1a65613ac61681c11866401c1d2857b032a1cf49959007141126a618481eb1d2d0706995900709d615ec0ca8c2d177a0f9c1fb8bbf159a282497a89a903812ef699584eb0a26151428c8117200e15ec61683a5032a282497a91d2959730fc5df8acd14124bd4404809118912a3e5478bbd0ce22b2a9a5c66b15994cae9dd9057185a4f0c60d8c3326561b0c226934aa78730cc2268c1b09d21b0c9a5c581073a4d2a9ddd3bb07ee4f061ea8472951f19a43358a8ea77730b49dd8c1aa77f13a499553bba7764ef461f8acd0cd60e8c37190570d86113440d87cd1fea4cac60553bd8d6e17ba9ddc581183530ce619866b0cce2afa9a5c6e310421f449a54c33986619bc56553a787ee146499786b90b9a0f8c1548475021612cc9d381aaa77304c428d473d8b1a1b0c5668c35043226a439e81bc9353045c08c91bf0abe26221d2c3a5074626a239ec73d0e861ddc37886a7069106f62c681bca3a716348e94b9f8b1616045cf53b78432085c50b53b586da2d4a995c55926554ece3bb86ab06914b1e963838aa7631b4c2e986bca0cb) (ReplayFast.packedGroup 6 0x2a8c7328fb51fc2100429383d31f8d41c63668fc90d79401609c834e9fb715447954aa3873e2a8a795c6c1065a2ac441087c10a1229c608b834c88cf2c5c587847717122bf423b84670aa229c2150c33f054139de3ee880a9a7346845a3c04f03a11b1e2668e9285430a8436381a51f6d1b1e1ce82a11cee1b1a3bcc3e924391b1e8468ab105421de436181bd168e2a3c5c487f91036200c3f88d391fb6401454784e50d8e0db45ae46c78d86206c3f886c7064a3caa363c81b0fe21b1c795cb611e562cca7b9cf73245934e60de9285032a34e2802cba3183a306455984d10cea4f3269ccab1151e2e243fc88031a72307460c8a1b156534e65588a8f10421f443fc880325d234e48028bbb14362a4a5a3c2a10ef206f47db8567010a2ac4361853107ce2d1c60e8c1917ae2acc26983090c5e16248e24b478d8616043fc880327962fac5508a1b17e114c65a3853120e217a2974cbeb17e218bc97a51d186da2d2a846c2a10ef239dc36181bd0ace4cac9e14a1b8c5e3a42150c39d037a286c97481a523a20a847b991cf0d7615fc25e931d08dd3f6e5ca8bd717d62fc4795c44f249534e65e090051839286e50d8779037a2b9436e86d725d2069469c8f731e563f6c2f783f32066473c2b3908c9fb702847ed911b039d473e1c891cf071942360d28f730dba1b8431c8685037a4e4c27084f10bde47241f3908d0b12154490e508d979a2fac8468bf0a5d3286c31c863f0c521de40de85670dc21b0c97485890ff2200c9978acf143e4bfc564532f8dc21b0c2c487f910063a4498352ff8cea4cda974c6c325d24bd655086e10ff2200c5f58bf10cea4bae184869aa5d316041b98a3a854306940de83330541286e31f83190ef21b0c0de86dd17de4bd497492eb14354bd65668c3f0612154463952e98b1218a497452eb8cd64bfa974c7f910062b3497a8ffb187d20063f68800a50b3dcc199922d855230442f6522b8b1e2eaa5d4c67518511de63bc8fb70c7e0dcc52c4779834a2ea40ca86c3037a0e743bc8a8b171220843e88c2d17c22eb48028c1491cb0bb41c54779873a06945d486c3245a30b43bc87f9100630bc0d28b47010a239455e830920e248ac33a8c29249f18e42f5522b8cd648ac34d522d834a4dc40de8be095c7162c2c48ae2a44f12f423742a185420e4290ac3e920b947460d293c90af92e269b98b8894e313948e88a7095d71394227855114e30fa4266850109061ed43df446788ce2bac53851d1889e2c9a3ffc4e50ffd0a86154801f006a0a842009390a34307340e880ef0155401627290049823007c01a840097531b8c3708c1097132ea42c5858117112ea65c58585179d2ac6370922c95132ac4331866515112a2e5d486630cca2a2a5d4cba90ce22ae2838c5cd0b96493a7f2c63b0bd53f6e05092ea968f008405083fb168d3f6619c838a9f9306840d280850b9a172c81f9285249d3ede2f58f738d7217341544e67828e37ba70cc6b10bd5371625b845d092134e69ac92ce991b12f42d44b0d86124712572c0830112030c06692268f73160c3dc4881a0660e2a439c5890b022f5a418c4170c411ab62c08a648a63031429845418b9617ba298c0d1265e0b0626e8490837b1ab416083f709aa0fd469c847307fa06f429884e920de156479b86cd10e6493c4408889110e21e4418887f09a6155c2278fd88a630b041fb84d5151e34e40de85a5162e2ca482f84d3191a14c42a08fe10a2238647338167128914c657285310262157c5868515032a138497487d90b7607a40e9921501da064a440c8831102493a69cc4eb200e06942bf84bd11b52c360989071242a0742532d0dd0b2e46824e2c39f14c924e62e286750c9114c637186e116190b0616084eb200e0694289857f097a14c42d448bb8c46187411b868a85830b04356c32d23210b06281876b037a2c5c16085418aae152c49c42c1938a06f43b586ad162e417c5728b25151e140c45d84d51fca146409d8b2909a63edc2db8c8d084a10fc3ec8fc91a721fe42a0911700e203dc7ed8dc51ee611f41608a649fcb18a48e849c5837a1dac3568b1720be22ec26a89c51652134c7f2505f961e165c58449c58c7e18e45938b0f15de113c99946ad8d5a1dec82f849902762b2c04d851309ba1b7406889c50bd14a162d39284a6330e7c53a530d873e2832575c67115d54ba63e787f9073e29c4532900514d52b962c5858115c94b2e1c6838f010e40ca963c085010e0e3a931c0c303fa488a927d033006e068415445b18b623e6c2da8ebe8b6316c42d78ebaa3873af47cc85b31f4140ce19c833b006d3f7e2e68210938b172c4e28083168d3a462698ffa9bdf07346f781d09743165c8084b47a67e12624b9c49911fb03cc26e41bd837a13ac80381a50afe12f42d488db0a2614c6298887323860aa246dc3f707aa11ba0dec1bd117716943b583fd07ea169427490330ab214540948873207e169a439c3390b9a1af20dec1bd0acf4d2c332865f159d06f62b386c3037a0f9c1fb83f507fa4e8c43988dd18362acc5d188db12e61b841d184cd17f21354927854b011647c40f481d3025204c42878511006e25bc2e68e65272605545a548738d862d1c47e88bb074621cc43a89730a962aaa45dc6e307ce20443da854b117523f647f88fd12e6152c6054b4787ee1b0c5a383a310e6)) (q (ReplayFast.packedGroup 6 0x3f248378bd10aba1b3461a8ac3163e1b0c807867518620dcc36f863d14b5403e1cf87f910060c24626869a9f9341043be81bd1ccf25fc60dc375163d29c63608ac312fe2e8c3e08a708efb06f419d8151004e1df415ec6bf156230745678c3f0b020e7c5d188110f821f9c15e8b29043247dc1f3876b116f0fb45f842bd865a41e483b898b14e22fc215ac5c30d360ad415e91c708dd1df635f81bd067605440138ab1183641e4837877d159a2acc53a8aa10b020e743ffc8110fce4b823bed06f0aba41e435f86cd06762ac41cf83091cce1604378881b10221dbc3be87cd0fce3f2480782190ffa0b241b691d9050a022c83281950ffe460c2ca849318762d7c19983690dbe184429d4493889a0c241cf86bf0de21dbc164808b0ffa20443f391f70c8a0f9c24988b6a0cb0e440e883232705403e9708b269f932bf45f78c4d2729399e5878bd70b12168260dc6bf037a0cec0138ab1183616048208e67126a29d41ce90049ccf009c0de833b1836160435f8ab1073e1fe440186311d2137be9b08afc98671b34274876b1e6e04ec8388dc4983725bc8208ad786ea2c3a19dcc330cbe19943308ac082a305440ca8027156206f419d8ac3180a305c1cf90dd0b021f4441086c320822c7a324c631256d0cee19d90790d7e05440ca802715622b5c1cf8649183a44441624ad795562acc53a8581201e4372324d079073e19242c4858127522f5c60d82190262140c3b685c307ce1aec7e485e28c930e7c35f8ab110361f343248b0f21ba2c22324c6bf0b4243741c78c0a8b431afc60d838f8c624db219dc1510d7e06540138ab1071e41042d0839d06761604324433b9562206c3e6836d058a0c2419d86c9a20e0ea41ba93c712950e3e5558ab3126a15342c090dd0b2e07bc906433b83de25bc86e896c858b307486e8c0c82a306f41629285058a054401381bd20f22ac458f8c371586305c36183090b020db45ac83330d9e4f1c27d83a9026247d488342c5837a4a0416242c78b122a5a162c6bf02a241e40138ab1058a0e7419d83a9278e0e341c786bb06460a143648219058e16242c08bd70edb04c43b3c55f0a291b2635f8ab114f22aac55984e70d92160493a85c315990cee19d83330d9e0e44830836886770e74558836d0d7e2d2c5b08a790b020c2410c8811220e1db40f482c90116073a162cab126322c9c5948a7516124ea41848ba30ff21f043c7833b03a2073404581e9058a1d9c1e4433b822e04c48eb8afc82a306f456b815106660cb419d4ad7837a4a0456b4d4184f648ec1414ad782a20cb46f7811706660c8c0138ab115ae16864a28b090a9a168256bc39d0d7e19242c086f10efa0d2410c836d14f119261ba896e8b431afc82f9319165225149d481ef1a810cee19d8ad682a30aa41c8820f02a24e4c8e741518d660542237c5c30c910cee1ba897e804f06940138e670d9a47e427885a10afe37149a8846f065a0cec01083d523421dac0a3855d0a7d399e0d292d10d661aec0a8c39120c20da48e74027834a009c36690c523f213c42ca857f02a211846e283332066028483290fb0526073a6e2d20f0551009e0d281bd211a1aec27584f70552007c20280271b8a16a2013c1a5211a1aec154801f09d613e4733907925aa0e341c880270afa11748f74e67834a423435d82a9003e13e427590411ccd4b460d2919f191b32342bf52859866197c3328ac0a5031984619522d8dc240e492d51858ede1faa87dc12d01420742162c39f06120b12846c1a50afe467c22e85a897a316242c08bd0a10f16242c08af2a0e30fc4819500589a63a4a56bcad706e224fa7f0c8050d3d3f6e2699280892713242494fc98fca0702557c39f155d3ede03090fa965f0db45974f7b873e48e23fbc44f07de4a7c3dc87bf032a1fdc8c28390966b0db459a4aa389ce2a8a7b9c6c920193cae968935c938b0e744e244fb85520e4401884fa9d03456c20f44fb806a13ec9084e658d7e4d3a72ed3290bc9120e29e853f0982169a233c4cf09050a865758958837b119c15081bd20822bf2233d0410542119c58b4531819216a2233c467034a0a848208fb70c721b7431f853097471b843329376974339dc2db4ab98d82154c9d547c58f8a3972551c39f17412a2e2269086916f0c241cf88b694e329c47404a8989e61af2532c3e70921119e23386390c7e0a840de90410dba2c5c57e853186321a145938a7516522c8c2a883090cea3dea233c2a120822c5c82082a1037a2bf42338ae50a6241041f382a1161e162415085512632159c9be446788ce2eb40de8467172a119c5d1846705422bbc5588467037a2e242a886c120f239945478a93173625641cf859703de48e2233c2a1037a11dc233832d1ee606547328a6517c211dc5459079037a2e245588a89155a0fa44b5839f1e552a2623b8a8b09ca0fa44b587b9243a113c1cf8ab892d715242aa896a94cb11dc0de82a108ce39941968f73032a41e45c48a89154613345324e65865a40140de8f731f9239947ed4a6592b629945e6495b8a96155c4ad4aa3951206f423b82a108ce0cb47b9819517122ac45514fdb880217b2732c4f320e12a8e27286c108ee0fa42a885010f721f04547844f10420e7c5664a89837a2f5c23b8a89037a0a84233832d200a3dcc83c8b8907d213342a88fdb2366135483885a50ac2) (ReplayFast.packedGroup 6 0x4a0617b82aea4eb04f428c923b8d760d3255fc6bb0d722afa919c093236a48be17d8240a44f130420c520f8a4e20da6d7c1711b5d3dae6858f65084e3daa906c4f5022947e6913857ea3ef1b4c88386bca3eb0cc48ea51c787a649ba8d0c3d30661464651883ab1465460e7ae8ef705663d1a56ac87315a944f606383b490471b544115111a45e17aa198c32f066200da883c335066e00da87dc4b709ad0c161748304a18b07bc2c584cd0b79423682a834f065e00da5cac5890b162e5283cc5510a962bc283bcffd006e04a428a5071a5a614ec2798418a0cb029424b5011825e0d42807c6bb06c93fd62678fec9fb70ef41df8eb0929b0eac4a64fc986ea28a24adc55112b53d7e4b7859712d93ace75983bd078e3afa759cf5f077e3aca7bdcbdf0a9230027b9c0510802051c19590b29e6f13345e04e55819207f26dfc1cf030a07426c6d3051451304e2668c12986713e42bd4c1387d22fde2a88fb497a30a7c9bd473d87461cf259acb3515e12ea61f6922c97471b4430f4b9f9caa32ec2168e50973708c493c4b0b818e0eda55fc3e520652abe1e9841a94e313942718bf694130bc41db48098dc22fba2fec6750bf91ffe57e836d167519261f686488feb36fc77d47f186063bb2364c0c90b5507063158675038113ee2c48afc89271b4435e84858ba24ab2237c5d30466188a15cc3f10a310a8608b82a0856b202486e42a187ce146a0e0c66f0d7e07043fc881b269e200c3f8869b056611ba0e0c2b510061f8c3f98d8d057211ba0dec7f508dd054610c82a0804f05440de8c2302a230b482084fb0382009c0a889c5090a2af49d1876b07ce198437086bf10221f9c5cd91f6890b2af435f89c50dc219845c488110fce1b243ff848515ce086424947ff96164d6c5ce46c997161b2457a44858dc2121227dd0410382009c0a889c509f629b45568abb0ffe2a64837837512591ffe33086e10d7e160c3ff44fba08205444e281c1004e29c458a84fb17be41bc50444fb843213ec6094a71a082070436680270b8619840a88a7120de13a42ac876b1e6e498c8cb851507ce0fc40948c3303922ef453786df0c52496c3f087e30fe2200c3238699089a132424b4a71938a2b5433086e10d7e20443f38a7104324b8457a4a718d7e18c49a745718ab21b7a27dc5830d7e1b8433088110fce124e1f691f68383009c0a89041138a070424983330cc21b8435f8c1518064e8c5d684e71036113c3e685708927054482084fa838305448208493038213ea504c37512ed07061998abd162e30bc10c864b02620702325c37512f115c62b8937f0c9527161ce93ac89f72d4c1b68b168927410401385c30cc21b8435f815109f6124c1918333138a2abc9da8a7089f7054455e449382a2009c8208a090d9e13ec0ca8ad50d7e2e8c3e88c1517c2460c33086e1162e30bc10c849294131afc330839f0dc2271455f8aaf1746206c3e887f114122ea40ca8b9e9753198427d83910d960a14537846e941328245854b9fa306124c5cdc219162d2bae2b086de95ab30542c18be0957f2d441b68b1483830e7c33081c10fca18c46c64aafa6ea160c50449c5938a2bd2551c0a103a529c65858ad516024eb457a84e51ee529be5d48c2e938b0db459b4809832a0732363c5511fb515363d387e8858715648d842a1a6d229d20a8c1bd004e2ac40a882a1173e0b0c2a68c1710123cac5da8c35163e1b0c57586c717ca41bc4bf4809982e2e7c196907920ee30d45388be48a9b2e7c795839d155e0e7c5378a8d157e41dc5758a9a8587009c0de815105420b0c60b854d176a30d46028b1f09ce165c36190108a9b06f401381510542305c83c8bb5186a30144bf844f07df165c0f7854c871f0e7c53742c3837a0a841cf8ac2857b157436f42a187de05440de8f2b05860a8401382bd071d1df61f68b94871f3cac1c785810d7e2ac42d0881b0f9a1df4566923315551df62c086bf156220443f3881b0f9a30fc2278ff516121b2610c83eb23ed16861ce9318871f3cac4e285810d7e2ac440887e710361f34577838f17362efc549821921ba0db48fb819516660f9c19986cf0a0613ea150c2c3037a0544795802715620fbc2d090770b0241e45e086c913120a844b446c9a0ee0cb4364877d15991b262c086bf073e1b1a242c44f0909168683c832d0b4115362c0854d241a3fd22d0c6bf071e16844c48935154625b22d0c5810d7e07bc2d085970a9a48e42dc839f0fb22b343e792328b43302c555844f073e4d8c8c88bcc871f16045cd8a9312b2165c1c743ef8586009c60e438f83de15347bd42c3837a05447958027156241042d082c30d7e3cac558838f15262b3453a844f073a20241f383ef0ed62a821c7c5810d7e3cac5588309073e0e3c5df84d10c6247121c7c5810d7e3cac1cf838f0d7e2ac4577844f10124d8c1f3876b15f90b0e35f82c315262b345558bd114e90b0e2c086bf06120e7c378881b0ede1f347e486c9164e302c10c90dd05860db40ca8285227a2d7a364c3090b021afc1cf881b0f9a113c7fa880926c62c241f38bcd0a060db44b681ef0d913f265778b9b043243743fe836d032a0a1489e8b328b43009c0a8904127462acc2d08b0e97a3139c2cb839d20211df63be8aa08fef13448f8477d8aa61fda0a8c1bd0efa30dc3be81bd067605440138ab12082)))) (q (q (q (ReplayFast.packedGroup 6 0xee41a98239051601e469a8527119e216c31988cc80f3020c03c8085072619146558d43011a33421c9c087010a21bc666428b90c223ac31988fa85130334065916883c30224042857d019a0676044808521c5053606680cb0112021c89b410791ae00bc00d81070212213421284051975042606685a6820f17cc46b8089010600bc00d8085196632646628cbf0ad612b40f083d10212114c3d687af0f361ccc20681070a4210946568cc3197614442024109811232fc0418c99005e006c23b847d080632ea047c39310b102360ee810907a2129c293856b22ee209487a87990f3a1cbc3d5904724d20674229815905120a2c046808f0299216606680cb0112021c0168629226e188411f87478196030c041808705060b4c18e43938d96033406580c30112021c0428629072633fc3a39137063e4c2c35c834b10b23404043808511e222ac433888f042e332c1bf8ce299ff08e431186b906c9333e04380852379229641290fd24d121be08491771a0921660418087059a21c442c863311d621bc14388a490b32184429828710b121c643888fb050e229a650cca119c60afc67f48d7810a333c0438d030112349c06680cb226e438c2be8d310cb234b432288d6a7d723a431888f299b30fdc66c91aaa5fb0b4c16a92fd21e54fa601984f727cf06a42bf53e585e203524f8c9f10b1a3052889c0870112444a9dbc2d3253703c40545129a4aa4a6a529c4d3160d1d262ba85a289b32884588821514d9084e9db8ab50426294a245d0a7023e1d2489440f3891603cc25984d8a12b42542ee53e384020b6c11353e1848e09ea9efc5c1243548b6330922ca7bb03c40e94f5f9ebe25e29edc31505a946161438ed1230a1ff29ecc23f04120d2a9ebc2151da14f562979036a7a713ac28a8eff829615fa675cceb08623bfa891c01f22454da6197834aa6bf133c34f52cf88723d9a950c3f70a253f869af80369e5b13149b44f278cce09941358f119fc217926d1c465259d17f631785fc800b3c9c7968f11000a368a897c4e901571b5429f4047808e02aa833c0510a25403e67c84e320cd24de36086c3126d3f16173822a9e5f1acc8074f2585f20aba78ac4b5083939d673a826d04ce096c76b4e759cea093412f8f149ceb3bc41298eda9bd70fac9504d919b223c942fa8f2e9b2317e42fb8fc49b0336040dc81b51b2136066c081bb1ce9376e6ed8d589ba7374c6a74de58d1644bc3464de19abe37840db8df29bb337640db8dea9bb737b40db8dda9ba7374c0db8de4a7a3355c2118d588e23011415f871101b94eee01f93ba82ff05b40be817f19854f3e12a936ea79b00c40a053cb805e100a9e4d211054d458e1c491629a5b34b42b58d26a78f158c0d553c387b2100a9dec1d91c3d4eee1308066a77300749dc4dcb82ee07a40bd8dca9af701fc03e8d7a940706ec50153b98066100a1b5cd551a8e35246a7836b1aa14eb601a8033067a42ca9c0c35927012afe55f838aa75703e426e90e909aa12cc24c512981d244a28e1c5b12385493e2e3924ea753081c17a823ea74f03dc177831ea74301240a3530f81ea07f2861c4bb07b6107a00ac00f002a413a855d0ab13f207ac4bc50ab83de07b448b4fe58b8e3f926c6d11704f51e5e17e82448e73163491c46478d7217aa22bc23701a90e6e1988037024a0d321c1c13d20f90ca635d86b50a7906fe194858d073606fc1d5873921860e0a151d30f0c8d0a466c6837306de2b6204bd179096a14e2004c2a3052e009a003c08501fa42aa002c64505be12ac23d8009056e001c0028455051e1d8c3d8400988f60adc32282df01d612ac00480970e1a1d743cb8291032e115a429c08701060b34429539b8c224072880c0f900ba44029cac3db20ae47b42e7841ea2eb021c17a80d4841f0aac153820f0ca944860f29120903f010c8ba881ea1f703e487d53918f021e8a9c7c5cf231d4e2e2268654a1bb065c86e538381ca16f29c0c3571e314dfe2138fb89c9f018402f8e4f1c6a17ec7234e3b86ae0d5471d537d80be017414053778d721ac41b452b3a31e0a7c9ce46fb84021bec959509d86b24272942c16325094dce0528498a6e34e049c7528b873a4e2a92dc66124b5037606e928a8d0f0f84343414d80ae05322cec0570b391cfe02c873e8eeb015c3ba50b58bf6482485a822aa50b075c942536f8eae1c240338005044d20de03e88369baf1afc6eb52158f02163c90a536d81fa43429b4c2f323f94d8e041808909314d8629f92270a794d7e8838822a6bb4b4c35d91b4a6b71acc35a8114a6b31b4c11c8740815703b4055534fa056074a7edcfdb26973d741e38ebca68717c42f585cb08014d0635c86b106cd4cfe1188210a66f185c35e53338da6188a997c24106c54c76910813124c54c660288146a60b00dc0d092caa5ff13cc1f252f58666024a544c6d51511298e1ca8a62a5d30fdc24d4b838dca1b845c14b778dc61b945bb4edd87ea13b428c482f810a021c1c84065905e01944294da79b363ce46d382bf1db92e565ca8be10b1e2eb2956c08925593cf62c48a409dc336ac79e8db305763bb26d5cee105660afc6d54ee19b3e0adc7704dc79e0e371c15f8f76a4bf441c92f52e18b1216f296ac5cb07e617a2619c1a31865497e278925e90632e8c41852b785da0bcc32b52ad87aa00da942c10502b1) (ReplayFast.packedGroup 6 0x33f66a88d4d1aa60b341598cfe99c7007c01a820b0412338c10380c901ea03e407b8d53059a33f267fc263143133f61038d510566357c6ae8d4b0b6a00d420c86111ac6098c50b4ce38a5a105c064807299a303d407b8ccd91fe352a626c4ad189a3582665c0f5012a217c6718d5e8f3f332c6a38ccd1aa61e7c0b08cd11a9e09dc6668d530f3e06246af8cfb81ea217c671c4231aad334616f84af193a17ec1ac822b0eae1d6c82387a11faa056a666d15104f2355c04a84231abd1e7e07a92a31aae332c6a6879f1a9e09dc03b479f8496181c2fd879f212649da665cd470a4a149c6658d5f1ac2062493f84b71aa6249e4938d5c997f32fc6a38ccb8a3a14942938d5f1ac2062488c85a32372158265fc4c5197735842938d46996b10b42148421192e357c88c8d56924f249c659c42d192d32c6159824b062132be2128d56995b09cc9b38072995705b48514ca3879e217c6ab4ca18402353264fc07f240d32761258d4c8553039c0ed82a8993312dc02e80f923de0bfc8188089226d313625384a11ab63574044910094f329e46a890bb0eb61e2c33d86430c8a356c2ba905694f3130402e91ef01ea352c4ddc1d71a8d0aa634985f704ae0b6c154807f00fa00346a88d4920a6089c1c482f705621d6c155878b0c8619ea154c2db00b2413c38d877103fe08143e982b11aa219ec19090630c860e1415449a3898201843048d63000a25348bc80d51aba03d42228c96933f42746a3494d85fe0ef46aa426184c23532493c4210852355c6af911911b9240e6b18901a2a223fe1e38d5291d709346a648dd878e352a46bc0050d221a4c6ae8d5305e22072303c5fb079a12bc20646018c0e180246ac09903a523464688d23085a3ed2468c421084e34da2d7c5b50b5e3a7245ec39523b922d65c083ab16b914ce5ac83ab16f914b6299852d0d7922be53c83ab150914d629a8537210522ae4a6894a9147228c66d81711c51228e0c08cb4913f227c15d82b31ad5227e6b382b71c6122464278968911f441c8da4887910e223c4d1811d133d223e08c811b14cd221e4958905023e249a43cc61923f521d60be81711c4521c68f98e1088fb21c470b847d1ab921c623f84791ab521be0b5815c90d7008420c4105820a1dd2434c1cb009a0522430c0510291217e025807287270e841c9485b90b63b6c1388ce090b709941338cfa90b338ec78e484fa6064dac4dd484b909607bc0f58996909724740f689029093169c0f080d4908b04440d4482b96760eac5b747f796e60eac5a2417b82f6372c46847d7885a108469247af886e3f1a3cec55d0b491e6e00f803508090e6609e922080cb019443b839910d11d1e09792208ae3030c0fd456f8b161fda144c87f108e21e4443844f0511114e6c48de0872f2184889885c8513022404180851b2a0a2473c81bb1b090a260448083010a36546ee414d87ee4d8a06fc6e30dca228a03cc0791162160445740798b0a162c46a4065872e0e8c4354005800a00bc015801b005a49bc00280cd005e18a4365841700ca0af49314065819a00bc00284170d9618a415e80cd005e001420b86cb0c5215c400d8629018601c43a3807900ca1b2c195814d06cd01960658079199e00b411f80650036030c03881fb0106021443380df0fae2142032c01b0056050c06181fb0196019203cc01b0056050c06181fb019620d4032c56f063e006c06180710106021c166845300ca01e4144456f818607ec0438d7d1bce20ac0f7884e88a7021c04182cd010a32bc6588453108a325a06fc25d01bd01e615d82b71bed001603c800500c618a43a344db8d6a1ae430e43b9847209fa145c62908664a320ccc6cf0dbd01e603c800482cb0c7c168414d8196053206fc02b0036050c06181f5010602143d780cb0762212c424882b075638d40b28e0080f309c4433402389ce15ba002c79d00f21e6c0118109019a032c889868915ca00b40658241019a030c26d800510be23cc47088b5061a13446854005800a216467e40798f361e741458023011e23e4889807901122b9443a80cd0186136c06583b50d120924041808710b60ee443785f505d63d4479d8da91e9e1a4406f81991dbd21be0438f5308563d5242dd1130c5e21c2002c08710b602246c88083010a17dc2fa80051d09216e42d85f70bea3c3242dcf530bf23c3a42cc5f91a611ebe6bc8dd3036a06e46c5479d8516008c3148fd322260334065868a85170a2c3cdc083010e0b4c3ccc0cb01860c722edcc9d1bb50a2e14580cb076d114e04180871942114c64f82b31945114e15b82bb19c90e4e2c692e68517008c14583928773020c0438da68517444c041808705a2227c480887511fe0eac184828a872718a496388912222487a145c2871e7101e604180870599008e03c828b00450a2604180871aa235341598d52820f35342ed8d568047030c00d807300461b2c0834023820e006c04280cb0c520edc011802f2596033404490e30afa313457280870186020c144827305a201c46df88ab11ba22f443a8d7710a10a2e03c81090d9e18a408382390511053604783b48213030c8a2407980f2041e9f588f10c562402047c333105d023604480870cb501e60658087010a023c03c86b50da60ee203cc1e10212041c04785f311ae032c0448087010a18a4144814d0c3a1adc35c85cf0a86)) (q (ReplayFast.packedGroup 6 0x3540ae82f90e523544873d0930ec9364604a8d4b1a8e075c6c850d9a4e6358a074c0e501d24272861c3c11a9542f690882ae81cf039c071909d9a96025464b506981c64eea829c611048141460b88c96a09f09b46a950499b12325a814c17d1a953f5625784b1095635646b093d51ab53f4e381872113493d5601f8d4c9ea713746ae4f5186ae35527a7c3c11aa93ce641184169e5b0f046a94f1d85d2127433e4f0f8986107a786c2e51aca0b646a982630a693b6e00282d70c5220746ac8d951d3b10cc64b4e8585b20b946a98d6501fe12e48774d9581ee09cc0398d630096355c1778005086e10946ae881d1ab136261328d4c9a6310b46ac4d27a03a34c2681c6910d2a358c13a8d52997f09dc6be48dd84ee1c662158d62879b025446e422999f61c646aa80951a9605b40eb80f9079a353c1148757208e0574293886e8453080495e822905ae0b6c2fc8d531ac609e48a443cd812a352c0b683cd04e623fa1e6c2fb01f202546a581d70212422403991011aae007c6b083cd0482149c2f98cbe99f70924126825f1a9e332e9d38d52997f41240ae494d8eae432482390b90f3f002c0ab4719812a349a28bc27705de452210fc3571a8d025604a879f1d0a35541398516812b02546b18719129a357425c800500ba4db4179821f1aa5253638c80951ac6001407a805d196a356426180d50e320bfc17985171aa920c6179827c8e331e7c1248d4f012a358c002805d1aca17dc4a691190096357c38c81611a8e0d646c48441085e1d5c6ae8d59208e407c95584b507a61b44418851d0d6e1ae40ad8103255d1c660258718929b355c04a8d630876340c6af479f81ea01dc04a8d630312357c3cf9089088235723cfc43b1aad087e04a8d63000a03d402e894d01a9025604a8d59043e1e7c6aa492785e60c7a04ac0f5012a353c13b8d7d004201ca04acd951aaa32fc6ca8d5501ea025442f807700e6357c6ab81610042351c93981e31aca10d46ae8d9120251e7e3cf8d5f197e33ea3cfccbf0129087e3cf8d651d0a353c66582791aa6087c25c89269d0b03d474e80731d3a09dc6b18e851db63562772ccb51ab93b6e65a8d5d205210bc6af4e9d80963b6c13b8e9d1ac53b6e00f82fb04823b6c6b186110c1635643cf8d649db7012c74ecd571d0a10946ac4e8580ba03d400282fb01aa12d46ae84411abe446473cc4371aad38ee13993a69c6344b40ae4d959b2a087a6e5c43f08320f4c6ab4cbf84f2145e1de8d52843f03d46a68201044601748f78d5105c2087c1248e31044a1d5c82385171ab21e7c6b282ff01aa32fc0428dcb1a91145e02e80f523de35446a6821f04f2354c17082010492088c71882250ea642f48f28e3b1aca19146ad863d2151087e02e80f523de35441708d4d0402025442f80731abe355c00d80210072351c8b38359049a354c166822505661d4c9e8874b082e087c28b83ed142136566ca8d4f04ee18448f14d95897612d46ae84c1093a017407a8e3b1aca39e46a9915104f2365273cc2e91ab602046b08d5d04a603ac6a68201044638c46a3822521263b9271dc2ff24e6130c01780d49c63353c449c3591a8d00460f1805706ba003485c90c721920044116400d801600344494cb18d2a03ac16b82fb05ee353c6a88c9d1a9a42ec8288cb09c4734cc6a64e1185ae0bbc1788d4f1aaa08141ae8e01845a1c9c8b54ddb9aca031c25284b11aba21be8138d60860b12ac18247718886325a131c07f0c32356402d860b1ac6035c06480c7018621bc64b80f901ea35e46ae8d4b1aa6128434b82d90566098c4dd877090df18646ed424f84060b8412782268a6b03dc64b803f01f6352c07f8d5d01ae031c0eb816b1c02353c708849f094214d46ad8d590482091c861824906a61474033909910dd384606b80f7192e03ec6a58e011a9e05ac0eb803f00fe03240638e231ab23844120824704920d4c03390010e060b8c3908d5502ba0d7c1b0851d1d01388e07b8c9701fe385e2168d5c9c2300d406484188a6b127c25084a31ab635646b08535218538060eb82e10f6537de16c82b321ce43626f3c4bf096635946ae85f51ac609dc6594de185f600c40888de10d7a208c36882469bc300cc01882fb0c26091c8a69133236d37763908ddd06a6351c0b8815c9bbb400c7fb8ddb9ab2182c6e9c4331ac5372e8b58d468a6f19442bf85aa879f0e242b98061098247bc06b83cf1aa603dc64b85370e271ecc6a74537a0120c549d492170da60d7c30a86bc879f0e242b984c123de0f3c6ad90370aea4c8c29b81b10ca641a21e7cdcb071215cc26091ef01ae0bdc02b8081093e1c743ac87131abe44942978d5723e6105c1e78455006a190c157471380ae0e24043816f0e2606cc8ff92d7074e007401985cf23ed372e02b90a9244e47846ad80331abe47fc0b781b30e25365604a8d57086a357a6c8c51d05d236449618d4c9b231d5c823835902b9362617483590455361600882269afb18448f184189af3017407b80d499570d4c6558d469aef0efc6aa4d6b8b4635826b3c07f05c642e26a1c4a1093e128c2528d591ab635846b2808921863cb44d18d529a6b44c4698c4391aad34b616d82e11aa643dc6a84d27877e352a682d3bb1a99340e0c4930e920310844808d569a0313143454903996a352c2108d570856240a67fccb521bd) (ReplayFast.packedGroup 6 0x356c9ca91ed0d724162398cd4703c601fc02b80170e621ccc85380c1051a353c5fa82fd1bb52fd624e8d47020600cc012802b0062035439a86191aca12946ae90df0b66352c20b9295192d1cd6123841f06a614748b5428d8e6a1d8c39890c9040a0d7414683030449229607385fb1c45208e2238d5e8fab190c33f478b84b2325a39bc2011ab9184e12b825d1aa635e464b45ab804a00ac06b80e901aa12e46ae459fa1be03fc666445991ba32ca171c6150c361af205bc409012a33f466640b19eaa422a00bc02b05ae009405b84591aca00c400b80b1048e1a0406a860b1ac60b8c6ac83d1885608a66ae80f91d3902c622c8d6505c6356405b8017020600ac1a98337016217cc30586130d0202e46b1882309f2351c2d58d6122ee356c3288d5108561e2c6ae40b1866e0d4c22c8d6505c6356405b8643002e02fc05882d700660074012802b00620904124859f1aa60b6416e8d511aaa193c32883610d7a356c6a38ffd02260f446a48737192e025413b8d4b1a9a463465587230f5608a4202845523e6357239bc1710d1f3d54858445985c6356405b801705ae00c433982df1aa611648b882410cef09cc13a8dd3192d11661758d5505ae0edc05b82e51aa2194c16f8d5305d635541718d59002e02c416b803106a60cdc1b086bd1a8e13e40898d4908b208e433b93a7192d19de2138d57202a385a22cc241049209cc6a68c97007e05c485842e3816e005c1718d5b0c9a359417584591aa9193601980310ee6186432683370ced116601582d7004a0b8c6ad84bb01aa2c2c1718d5b097602dc1728d510ca600cc19b8f3885c702dc00b80bb01620b5c0818031089a11641a9833705c635546a3868f1aca0b7c6a98d4d0caa45c495382411b2a092464b8171007e432c0ab468f8066186478784f51bc20452171c337016e005c01982eb05c635946a886190c9e19de4118f0e8b67009401580f92209116622680b7002e0b5c01882470ee645c205bc01705ae00c405b8d6505be354c22c823f0b3f09d41398d63192e3b6c29bc4451ab9116600b80b71aca0b946a892d905d635541c48d49006600ac012801d20660df408183531a8e045427c84591ab2421482b8d611ab649a439890a7214632ac0b8909c88b300cc0158025003a005c05b8d6505ca354496c903305d635541c4811509ea13e46a382df1aa60b5c22c8d5b08ea40d406484b3063e35846ae82391a06379c2938c0688b300cc0158025003a005c05b8d6505ca354496c903305d635541c4811509ea13e46a383531a92040c22c85a51ac111662b5852722ee19dc5fa40b7816e12e426182639aba08366ac8201885a3a1205bc01705ae0094015803101aa02dc1578d510d12098c6a640b780560b5c01280170066007481980b70d1202e63099336816f00cc1be801705ae040c27c811309ea351c23a8d491ab61a3c2f986191ab222946b5401785ae353c1748d65002e1a2c6a782e11aa20b9c6aa80b7071200cc0158025003a40cc00b82e91aca02e46b0920d0a6e13e42d540b99a9e0b846a882e91aca19446ad864305ce355405b83891a920df416d8d530056005c01291671a9634b46ae80bf0176040c01985b30ad649a439b87590faa11642cf83d10a3a08346ac40b79a9e0b9c6aa82e12332354200bcd4f05ce355416b83b505d2359425f8d5b098635641e884c51ac200946968d5d05c235441738d55017202dc081837d0712352493487311a9a080400b803f1d0b240c64b4d2d85d2359425c8d2c8f173a141708d4e84171e2c104820b0a5a357c01a801f083203242218c9704ee01ca3c5c0350835089e2fb82e904ba089c3ad878b1e39380617485270bf638024d2c4a5095e12ac6ae8d591ab6022440e48eb9a96075c4d281571aaa0d4c585479f83c61c1c02b80e91ace3544381800b0fbe0b9c16e8d4f1aa61e7c64b88eb242e434613a8fc5888a358a65dc3bf01f6352a475c6191a611e7e13992170c1636523a6c4391aae42cc2168445088635646b18d5f254e1844296841a8e4b129417590b88a2f130c1798d79003600143928d628027353c1008d590e9a1d5c3ad9093208e1e840098cbb1a9e3564100874d0eae411c86484af05d2058402c80951a9605746ae80e91376351c85c83590f3d004e25782e90bf6016404a8d4b081a003c00985171ac205746ae80e913761c6a28bc1612522351a084c0ff04f201740848d911aca45446ab8d4d0a2e353c10088eb223a3562475c15d1ac223ac3a6875b0f42351c29386069b230bcc8684cfd84f209cc310415d896e03e426e4107820e05746b180210e4a115e1e68d5282bb041c1e98d5702ba10dc6ae415d820e0f4c1ed849921f5041e260805d244e105c2978d5f02ba353c3088d63000a11046ae80f908ae041a1e7c2d705be3f12083cd63000a017407c908922ea43bc944810719f9057691380951a9605746ae8d9121ee358c3048d6505d223ac1e750f79b2205746ae84c1012a352c0028251079e0b5c16d8fc59af2354a1e7d2270be6130420b851d1a8e075c64c8d5501d2327c41b8d51079e35226c8c15d1aba02546a584c1082e351c0eb851d244e17cc05f84a51aca49cc6b1825106b238c264cc35d256a3f12128c2511a99057604a8d4b0982105c6a381d70a3a489c2f9805d01f236446b292731932358c6aa800506ba))) (q (q (ReplayFast.packedGroup 6 0x5c03e80570e36424c05b8d4f0bf6056e650822c8183041c6ac8d470206009401580d701d203546ae84b7096635848bb8d5a816f041c6ac8d47020600940158031016e030406b80e901ce35746a982ef21de36448818247048212cc6b28d6106a609d46ad8d630bea45da060c15b1a8e030417a82fb05de35446aa8d5306ae09ba060c07d1a8e077400b8057032a02dc0ad80c1208e041c6ac81030062091c1208353066e11648639121022a357428e8d6109f212dc2d1415b820e3564012802b095e12b42508d651ac2357417e936d2206333205bc195020e3564012802b0062066c17d825702b6354c05b823f06a60cdc08a84f909ea08a424e84ad01aa1b246b042299a8e077403e801702061dd4379816d213902de0ad8d53032a066c17d82571a8e077403e81071ab2015c00b82291aca02dc2578c970fbe35343818171277508a61828d5d03360bec0838d59004a00ac30584b91ac608a406a4305820e11646ac415b8062056c6ae830521aa09cc8688c96860b01f46a381dd002e06540cd82fb04ae015c0838d5902b6357425080c1208e040c1a98cab0eea457c6a5415b832a066c17d8107004a00ac07f8d9102b609d48a442578be6041c6ac8d4702060094015803101ae03a407385ab01aa35746a9815b096e12cc13a90d51ac2356c1a99176833706549ad803104ae358c0cd80e70609066e12b8d63032a4d6c018819b060b354c13a90d5066e0d9a0cdcd470be6355412b8d630c16359410f8057020e356425781dd002e01f438d87d304de35440cd837d0faa4b620cdcd4700fa077408180170eea058402b87150e5e0f040cd8d4b036607e2137cd4700fa077408180170eea058402b87150e5e45040d983c103f2352a12bcd55032a041c6ac8025005618a40ad82fd04ae127425080d51aba437c07f8d4b1e9e354a12bc107032a18a40ad82fd0b56351c0ee807d1ab2015c00b8103004a00ac0609047043e44846b084c507a203520add35b09b618740acc6b70229041e0ad8107043e3552083cd4700ae041c18281591a9e09bc6a481dd002e01f412b871b0fa618446b186191aca17cc46b867c84af095c18281591a9e08dc012802b01ae03a406a85b3896a3572137c11102260b8a12bc15b1a8e05bc0ad8353006243549d4823f1aa6354417d80e71aaa0eac12b41599a8e0d640ad410782b6351c1378f5102b2325c24e80250056041c06a82ff1bb5041e07c81071aba128c6b0426f82b2325c04a8d4b02da351a0accd4704de05c40ac426f893a0c140ad8353005600c42d980c70c9a358c137825d1aa643bc6a7464d8c2209646a745b3849208fc6a7825d04aa358c6a98609134a35920acc0b3017a127418285f31a8e005c0818033082e14740ac904726de353c30c86111aca358c7ea882288a3351c012802b08a10c1601983050831114689d80ff1aaa43bc1ae8d4e860b056c1a98d470062034c123816f86b2353a0adc15b098235846a3849d03ca12d46ae80e90206005c25d8d5b01021dd40b080c9003a01c4828415b9a8e005c019801d082e106428e85f302de35740ad8c97012a16cc07c8d4b00e601c40eb8249046e05847188d4e82b70c146a98033082e13d428e84191a8e040c0ad852f1ac207940af904702e2039c2f98d47002e4f3c6a782e30c3204446b28d49096220da0adc3051aa6039c01984190be6105c27a904d002e357c29e817302b6411c9e78d4f0c22111c6b1430582de3574012802b060a03fc40e8d911bb505be01984171a8e11446b0852f1abe1dc404a810702de352a30acd610a5e16762218d5e88a303a401984190be6105c27a851d1a8e005c08181e50946431c03e800d1a92353c08882e286174e6c6b1415b9a8e040c28e852f02e6056a182cd47020600cc18282ef05e20bb46a78d551aa2105c20c851d0be60c2c1b5c7270ec90c166a38017020600cc012802b01aa20746bc80d701f6357464b8d4b02d6075c3ba807d1a92044408984452086358a12bc07f1a8e005c081802b03c6095c6a983051a9e0bbc40e8d5d06d643bc6bc80fb192e352c0b5821f0eea269424f8d651ab61864326868886d7095c6a983051a9e0bbc6a381e300fe015c00b8031093a130425d84c301821c6c6b08d5b1aca1e1c3e9864524ce0d4c33f85f3048d0c166a381e300fe015c00b835d06d6127426084c3018235846b2878724cd095e6a381e300ae005c081803304ae353c1ae8305093a1304261920b1ac216746b2425784ae352408981111a8e078c02b803105c61144069849d0982130c123920b1ac235941a9859d8f12499a228c2571a92044408982e30ff50dae6a381e3002e040c019835d060b0c143c283ac860b429c864815f0ec21d9212bcd4703c60ea41428057020600cc0ca8731033e158c33d86151a9e08141828d5b20ae190c1b5875f04ae436439943058206351c0f18731033e005c03f85630cf618546a7835d0b3a3584102805700660c1420f851d218e45ac22887ba860b17cc1828d651346430a33dc4c1097635842b58d5a8c2b01fc00b8d4703c6015c142819517ea0304823920b0fa600cc01887351aca32cc2f986150c2247b46b18d5b0d26191433d4cb39a8e078c00b81030066107c28e8357218d1cd617e86190e692fd60198031093a1ccc3b98619066e483420f4733893a359425884ab1ac2) (ReplayFast.packedGroup 6 0x2cc8f58819208e1c24682400d816602f405f87b2800f041c6ac80b71a92001c25684a71ac226646ad4007816e35246a380170206009401580071ac20304008800f1aca08a426280d5001a357486f910d01f2352c6a98c9702d64a5a006c011000e35840078d65045200340608d47002e040c00a8d4b03ae09ba00ac107196a3562007c0071ac2004400680c1016e35240838d591a8e005c081801d004a00ac0888d53221a357400a8249001e352c0eb842d192e35e407b84bd00de356c0b080812149003e00a800f1a9e02543c540158022001c6b08025016e35240888d53221a35740838d59001e353c2fd800d0182351c00b801503ae32d46a54111820e35640078d4f0bf6001c6b08011001a03046a38017004a00ac64e801503ae056c6a540118182003c6a781071ab2351c00b811102be044c6b285fb0022355417882f71aa6354464e8cb1217635743ad87a12412181c6ad90151aad057e06980c1001e353c0038d61020e35646a38103015e03a40738d5d1aa6114417982ed02be35946a887290bf6439a089c0c1001e353c6a3801702060bfc17c8d551aa2078c1ae90fe822303040078d4f000e358405b8d491a8e005c08185751ab6020408881131aca0bfc6aa81e321d9044e08880b71a92001c6b085751ab6158c060800f1a9e041c6ac8d47002e17ec00890f51aaa191417b8d508223034c06080071ac2351c08180af01d2039c6ae8d5308a20bcc176815f1aca354439187ab022103060078d4f000e35840838d590a3a030407480e7001a35746a980d308a20bcc17685a31aca35442fd876519920442060c1071ab2351c28e80071ac202dc6a48025005603040eb8d4b0226056e8bc8ee48227031c06985a3034607ea060cd47001e353c1ac851d000e358406082051ac90306060800f1a9e041c6ac8d4700ae005c2fd8113217243240ad4113800e358405b8d49004a00ac0408d5b097a15d436480d48183001c6b080b71a92034c06080810e92356a060c0c11aa6031c0078d4f1a8e015c00b8103003a42e43ba90c902c2044c6b282f91aa243e4124825500de325a089c1071ab2005c2fd8c9d045503060078d4f020e35646a38057002e0bcc1768d651aa217ec03f908f0ec9003e00782ef1aa60bec6aa80c12185044605b8d49020e35642b185751052356a060c00f05ea354403f801705de354c0738d4700ae0bec6aa81e30e3a1d6417e8d6501a6001c6b080b71a92041c6ac81110a3a03042d18d5b0ac620a2088c00f05de354c0738d4705f635540f182f51aa201fc063801702064574852400f801e044464b80b71a92044c0838d5900660074012802b0062237411f824123ee181438c4111820e3564216800e818312f43a4400f800e358400680b71a92351c00b8103004a00ac0188d5d22f212dc6a580d503ae03e464b816b001e14742d185751ab602047aa8716801f001c6b080b71a92041c6ac8d47002e040c8528081084e356c6ab857520290036012802b01ae03a406a84b71ab9001e0838d59006200346a7819f05f6003c1a9823f000e039c33b8d52800f02dc6a4819f001e0d4c018800d1a9e0bec12383a71aa201fc2f9823f1a8e07940838d590a4e015c00b8103004a429438e84590f4235744128d5b02da001c6a5400f801a353c0cf82fb1a8e07940838d590a4e02dc6a481130222005c081803122421cac3d080c1218e01fc040800f1aa2356c20683890be64b64123865306c21af2060c1071ab200c407385ab0182354c0fa8d64833f00346a781071ab2009401580311aaa087c0cf80d701d2039c6ae8d531b220bbc6b280c103eb17d42f98d6304ea09020cfcd55020e35640818d47043e448439587a1214e00346a781e50a4e02dc6a4811100ae005c01890c71ace003c6a8840d05ea17cc12391b511a50036449819f1aa6041c6ac81f51aca17ec1168d4703ca149c00b810301820034863422d820e35646a3810305da0bc46a88d5506ba0dac89041f5833e354c6a381e5020e356429380b71a92005c08182f30b5608a485290c7045a05841a9835d1a96355407d83b1034207d2114c0b71a9200cc018807f010235441148d5a845b067c6a982f30b56351c0f281071ab2149c00b810304dd067e6a381e5020e356429380170206039c0cf8c97012a352c12b8d65045a09be0b690a4845b00c403f80811aa2356c11686511e49095e0738d4703ca041c6ac8527002e17ec64e8014845b02dc6a483891e9d067e073819e845312fc32882af034e11d20cfcd47002e066e0f287b2802b460400a840c816f067c0cd8d65016e353c6a381dd002e00ac17985ab045235e43d98c968453066c6b281071ab212e439b419f9a8e02dc6a783591aa6067c05b8d4f020e35646a38025005608a424e84a1189a035486f8c97102e352a114cd5301ce066c6b28d4703ba01f40838d59002e040c863851d0a4e3584102c4c50b51067e073819b1aca02dc6a78d4703ba041c6ac801702060bfc17c8d551aa20d741bf828d04de067c2568563219e35820cdc0b71a9e351c0ee807d020e3564257819b114a354a0cdc19b01a6041c6ac80b71a9e17ec6a381dd02060bb41788d511aaa0814708837f06ba380428e88271ac21d4c3979299033d066e0838d59016e353c2fd8d4703360d64060419b9a8e02dc6a78359020e35642578d4703ba)) (q (ReplayFast.packedGroup 6 0x325c21c806721be40a200acd550026325c6a381710026325c0058d4703c6003c06b835701d100466a38d5503c6003c06b8013192e0d4c00b8d4f002a002c0088d571a9a02cc6ae90df01fe352c6a9816b01d102ce0078d4d0026132407381010026325c00780c919fe02ca074c15721324eea073cd47001e004c64b80fb0206352c11c816b031609944164011801e004c64b80111aa603fc21c8d5c8023003c00890df218500566a381e30026325c1a980150de6354a059cd59088a0c2a00bc22306c5005665d800f801e356400a80170982056c6b040178166005c6ae800f1ab2004c69a8c968167005400b8d5d001e35640098c971a8e079430a4017801e406c6ac4011802610e464b400f9a8e003c008816e801f00541008d5d0026325c00780111a9e0b6c12a80b31aca109c6ab80e701d242d46ad84b3002d03a60a98d4681cf00446a78013192e003c16d80e7015f1d446a640818166359200ac00f0022353c00980ae8023004417d8d55077a003a008c05f002235748568d5b0022357443780111aba003c0598d6502b60b7c0738013192e01548bf87031a9a4eec0b090c1205100460098c971f8a08340078013192e18440888d61094600446b2820b05be091c1a9815b2152356c04086f31a8d004630884c30029003e0098c971aa6003c6b1810702be35740088d4f05de184408940118026325c12c8d4d02be35746a9810700c200440098c9701d21c0c850824f24ee35446b284c321e503a60098c9701d242bc0b88d4682bf354c80d810784c6041c26e4109a7520b4a083cd590022003c08380d3063d041e06980d1019a358c0098c97049209d46a68d4f020e359493b875b0f4210b46ae910309660422083c01302be325a008c013192e00446a781071ab217ec6b2815f8166385a083c5f3020e3574893901f21521262083c013192e00446a780e9020e13042618d611aca0ba40cd8d46820f004c64b85f31a4d0256176831e80ef1d3c385401580c203540178418802317cc0078d6304ea0bbc90b8316801f004c64b8005002217cc00a8d4f00be041c03b8d590bea3594007853680ef0bbc0098c97022616ca00ac011000a17dc2fc8d651ab20bcc7db4011802a004c64b8061002100560098c9704e201dc6b280050c52004c0af819f1a9e188404a90f301aa354400a82f100fe42ec6aa90c90026325c21f84471aae357c8928fd5240a35820cfc013192e00440098c9705de001440e853682bf00140098c9702be353c177819f1ab220740898d5c83b7420c120419f80263a720afc0771aca004c64b80950022004c6e58c96812b00140098c9701a610cc6ac881d1aba1a44650822680ef00140098c97001e0bcc6ae80d5098634c2009ccd1079a354c0098d6500ee249a009cd4d0026358c04a85f51ab217dc6a785f300ee057c0638ce30481057e0098d6300ee02542f985f51ab217dc6a7815d80e6478c435409582ba35740098d63012a356403b9089195d057604a89031ab1025603b80131ac6025406484b51aba217c73c40958026358c04a904f012a004c6b1800501ee43bc1288d4e812b004c6b18005012a353c1e68d5301ee43ba04ac0951a9605746b0815f1aaa3cb40ae8d61012a352c0ed84b10026358c00283cf00ba03dc8798d51193e03a47a9415f8962004c6b18005012a352c1548d5305e235e20aec0131ac600141e780951a96057405e81d903aa35546a488d714f1057622b80131ac600141e7805d01ee43cc6bc8d5105e235541aa90bb0eae1e1c3a987ab01ee01dc0038755075a35241be81b10ac615d46ad84ab19463fba03bc0131ac6001404a8d4b079a354c03b80e91aba05740af881c82bb0f346a980131ac6001404a8d4b02ba35e40afc2f11aed05766ac8249079a354c6a682731a9e004c6b1800500ba01dc0748d5d001e35942fb92770eb61e8425984b70213356c6b088251a8d01de1e68d5304e6353c0098d6300ba01dc69682e91aba359428b810880ef004c6b18005079a354c02e80771aca003c28b8d5d021310ac6ac40778026358c00283cd1aa601dc6bc849d04e6353c02c8d4d049202546a585f724ee432408489bb217104266b18d4f0bee19cc04088f71ab612ec3104077879a354c1398d4f0492004c6b180951a960b5c17982f105da35946aa8d510bee076464f84a5096235740ae8d60802702546a5801304f223fa009c457012a352c0848d5d01d2351c0eb805701ee067c6b284a500e601dc0b68d4d0042004c6ac8d7d1a9e0d64174894d2579004e0848d5d0812057c67d8012833f04246ae80951a96145c0cf4109812a04246a5419f92023562084c3c70212354a0afc8dd079a332a0adc1e51a8d044e7e282750416414a088d1e10b39041e87781039a9a040c6b18275242e354429a8d46820703fc29b40c187be195205bd0a90ca902ce03784c90ad2437c66640af933e325a037c4b9004b03fc26e4015992e005400840178912135a00acc971a8e039c6a982ef1a9e09741798d650bee0bc46aa80e91aba02bc0b88c990a3a10fc9558d56802310cc6ac400f81fe3642006cc97016602f405f800f0022003417991028023001c016801b005e02240028d5b1ac6129c6ac860924dd003e02f8712801b352c6a98f4f1a96325c0068d4f093a003c4cc8d5b094e356430c911e801f12742d4851d02d6) (q (ReplayFast.packedGroup 6 0x1676611855712fd15d635a86bb217915b635c86b50d76484496c8f250c3d14de0938135006d14d633592ea81670b9c059452f8b124e1228cc42b0fad145e23093e889af15740c741538da2054a25ec0f7195912ee04190f0895f156c89744ad80be45d203dc07b1af512a631f9110894f416c7b944a58daa1a1a251c6c1246d127e256920e891b0e848e944898b224a720e0c6e10381054619f8150837b19840de4459866a4ec222bd0372556125a02bc05703c61c6a228c04f07aa1234201440d8d664afa062c0c511a210c421484231a410316062840d087a10d4694440d9f56110c68e40c5818a3eb21e8c6b10d7208021e7c13b025212121e6c5b7151615b21d8c301080d0eb6275876c86ff1b3436f437d847a08421b5c5890d8d0d86360919a86bf40dc248433d8d7e18b42e0866d207237aa062c0c51f8d0c8655e858115650c5e60e819714150c46368853e8287119477f84f90286014402692508617196c32a82f90d190c164ad896b12be153c5e242578a22095a12ac255113e35a215ec6cd05790bd69d4824505f60e2a176c2a50421051e028851120b6051a175c36706d20bec0ed42e985f6091a16fc5511541067e1df8cd48337067c0cd40b98472185c05c908306790b661f683eb17250aa62c0854b0b2e425a146c661175109ce37092f884df182c3cb4269873e0e544d0426380c24682130c6c123810976690847b1a3d096e6b68e5284af014499e840484ab022c44f8e2f057e38fa128d15b082d093e00f8031028508b6018803518224674202422b80a244d2114ce951b160aec751422780aa095416d908a844b203435185dc843f043c99a420da32a17ba105c10b0355081602680a88403456c20d41f594a62c020f2c3ab1ff21c041e4419f84b6216a0cdc85b04b20934678417f806a0a9c15682f9131d05ce0c3904482df46542f6416b853e0b4a0afc5ed0d720d3a0adc3f90a31055e27984130a7d054e2e884130c39046e01980210281044e089811b023a26e2089c9e902322bea088c10713be04645794107823604744d84103811212f406a400d801a36d46d082b31b5904062cb8c0c81d303a4715817119b903a60be816d1989039e35986bb06cd031646884391a5502fe0f68c59072502f6333862b0b821a6440285dc817703fc81340b582fe228a058c55b236102be32f8938810311349b9407f853e196a00bc0370bae0a9400ac4650cb5004e09f834e802300dc7fe82b8801f1ae43588364801b003479f82bb1de1003615f82b71dc5002e342868d097e196a003c08301424c12001c45f22e100066a380151ea200346a7800b1a8e004c64b80031a9605ac000800f01ae001c6a6803f1e1a019c6a88703040e1c8400891eb11d5005600980030002003c00a8d5302020b7c0404015801a353c0008d47001e00546a88f0d1a99005600a8d55001a353c0058d470026325c0018d4b02d6003c06b8007040e00443478d48802b003c07f8d5d0016351c0098c970006352c0b58001017e02ec06b82eb1eaa359403387030f3e326a008d1ff11aa0c82006c0030002001c17382e11aaa35440068d4903a647fa006cd4706b2003c0058013192e000c6a5816b01ae1a3a005c0132091000e00790df0026325c07d8d531a62000416e8d5505b2354416f8d6505b6353c05d8d47001e035c0648013192e1864801835f06c23a040b8851d1a0a377438140019a8e003c06b8013192e000405e80b10006005486f40038002004c057800f020200346ad8d4b002235646a38c970016353c00187030e42428481b90a90a3a17cc6c28818801b351c00984ab09520032001cd4b0016353c6a38013192e05ac057800f0202354c00080111ab2035c03380170006355c80f92ab0be614749e790471031002e6a68d470026325c0b580af1aa601fc00780d7018e4eec381875d016a35441e0800b1aa902d638586fd0e061ea40578d5300fe00040088d59001e035c7fb90030be618446b28d630d260c4415890610c8619e2058c0af1aa6004c1308c96815f000405e8d47001e035c0098c9701fe357400ac0150e2501fe00080111ab202f46a3800f01ae032406380c30026325c1a9807f1a9e02bc252849f1aca356c1ed80b101f6352c0b5909b0c264362058c00106a601fc6a780af0946358426480111ab202f46a3800f01ae03140098c971aa6040412a8d43213614bc0b940af9a8e003c0098c971aba437c07f8d4b102e354a03fc00f002a167c6ae4015802235640098c97094612946b08d650c320442008cd47001e004c25084af095a357486f800d9aca00346b040018026325c6c48d470026325c0b880150001002e1018df680030044000800f01ae004c64b8055016100066a3800f01ae031c0098c9700fe01f405a8001001635446a4806707121c0c390910f02ad00560078d4703ae352c86f81e51ac2004c64b84391aae32d42218d59224a357a008cd47001e035c0098c971aaa00546a980fb1a9605ac0088d4f06ba02ba008cd470026325c00780151aa603ec6a5816b0022355406b8d4d007e039c800806700163f4a073c013192e3534007810301fe3574124826921aa358c104860f0e9900560098c9704c2004c64b8f551a8e35540f18013192e015400780d7002a412a00bc013192e010400b4015802a3532059c35d0449005e00780d70026) (ReplayFast.packedGroup 6 0x14da39cc3a10e7129e607381da94a713a42a14a278b1e2f62107c20f0cb1281e0c68191009240624efc4eb1dfd273606485a69397013c0e949c7874227324ddc4eb0d7926c6577858b162d269642288d693470e5456d49a1875e0352436c95b10d9267e4e587f8927f04fc49f497b92f6145428983f10a6d25ee27688450a6e0fe428d45d38ba61adc2e885370a2925ae199836684d30e84134495f8b0616245ba495ba0ce145230bc5910c2d253608581ae927f04ac01b493b866e0da249cc58b0b122e322b7c6690add248e3708c34923f224c35e48ff814a073a0e8c8ff014a0742341c6810d06035248ad2110559240e35f921a92030a1400a447f826e41f223cc313062a035212ec0c703f507468df851509de074212dc25b02e20974654847908fe329a0e8c1b103a123fe8df85150a3613bc27681b10f16100a387c2810e1e09f247bd2a304f523d616782d311df03c418f4729850209f4025870e80330064394476180321d823a7c0190e9d13de00c84f68e9700643a5472380321c8a257c019095d1a3e00c868e8b6700642d94537803214da321c0190c850f3e00c83ce841b006410641038032040a116c0190459087e00c821e890b006424244938032124a003c019000d23ae00c90ac80230064008488f8032223a46ec01927c9235e00c91f691a700648ca484980322122440c0191101234600c8abe919300648fa40978032025a1cdc019073522a600c9304914b006495648a38032497a44fc01920ed0cc600c83309137006484648938032441a448c0192065222e00c8bbc90df00648ce486d80324422435c01923dd218e00c90f290c300648fe485b803245f242bc0192061213e00c910281ab006406a4037803200da422c0191ff9210640c918e906f47c41e391c484a30cac12846a7814a4dcc0e8844d0d4d20b61ca8788802f0fc41fc8016904f0a7c9ce807e8713209c1c491ac90531314871482788ca005432c85cf226520968d28da30d6e208e232801522c615f200bc019080646b40d38016903b0dd4593481980324452397c1fb0321026604c872e902f1ba42de8e771ff52016052925082df00640b747fb80324b348cf829b09ed1f5e1f885128fab0e240d6409581f6025212ec25d194917f62e285fc8f67331c0be8e2c8e9320148ec471d82e205b466f436189c60d822fcc4271d9906f614381bc88670fb42e092f703374ca496040d18cea14d2067c589157101862b1846c80bf3ea479085f91f2901763a48e4a80531efc333862b0b8239c200cd28300c2226c06783b700ba034402f8029003223bc1b7837106da218c420888b0c7a1a3447a9041115248c41d584051192393c1f683591e2d018644d805d0c7e0dbc431405d819e0edc030805f03361ecc38e805d08664e04723405d80be017467a835919711ece030805f00ba1ecc1ab8355196e10cc71b419b80be01749be819b10ad1f4e1298ce48f7705b466a47b380be0d5c1aa8e3c8e3b017c38e8f1e8f5f197c33a86988f57195c01347a98a4e39b23d0c7491c911e7e2e0862b0bb91e5e15283908f1701445a347898d7e4c523c3c4eb1ffd146628c8d3b26fe3f2a3c2ce8306b2387a3bac6550cb60be49e4457585ee15d228cd2b90a3234ba3b8c55d0d9a4f123b2c0f50312217c28d44d98cd24902109cfa91f2e19147a541b9842613620dac1b5037206dc6f841b5800206d46cb4761810a03523afd05f162d1d766e08ecb22e6395a3adc4250f5d1d667de8fcf08423f8a3abcfbf08f23f723aacf61077e3ad23a9cccf07691d461818ace8e9f1b5429f8e5f0d761d2a3a6c30d061226323a5ca891fc1127e03e849e8e931d2429385231f1d1d267c885251f4113e61df83c71c8113de27c84f7006d096e6b6825b1ae211fc7314737940e198c4ed40e184ca038239ac07f097e463a399c66907d6119a398cff704f5077620585da83ab07540ee81d703c639ca0eac73103aa077c7104731a77a3872397c29f05a11cae5378c2a82bb09dc65f8611006a05740638240859b020c166886c8167078c1ae92b501651ca604392c8870f0e1c4224727971e0fb45d746198c322742391c5d50bae14da330c661205d1c8603980c7047d1c761ac8e4c82a305445148215842a085c53a471b89e214f238cc113122a047c4a1471785be2a622b9c5730296145238ac5210a46391a389c6b50d72187a385c497254a1242381d16f1a191c062a4905d2722112237ec62d0b8237aa14ec29d0bae4cfa379c46522e11b2656592a089cf152c27385970f951b1e35f922c8d270dd448744d189a21a7a257c4e90162156c257853707a6144a348d089275508763a5821c8d1f441c01b85d724c11a1e00d93ca8cff2fb43318b928727134c1c9467d87ce464a33dc3b526b919e63348667176919de32f866315d90466427889113d6046457e41598d720562330d2271cbd194e07382fb0819190e06591070c85193682d88608c871b54848888e81b3036473741118222257408f893a8c3b27ac2c68be08c330eac4e346178b1226ca30acb910cbe2e4a309c61312460dd4513461386e60de44a1460f818e44f49974607962207b44da46058b9218fc2f545f38be625f433089868be7199c32f897a8b6f09d496c82cc8b670c4c18a88488b5725dc0f689148b3f167c5118375123d167e1bc8373127d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34fa0b7cd37087e3f8a0afc15f027e05ba4a8ce690872395a43ccd110842344a30dc4cf09a62eb2171c5cf07ca0b8c30d8879065a4f2432e485190a225dc2678950998340dc6b34cbda06e47ec8d347bb99ae1eec0b68cc11979255e06180cb0635214626684d312ad06de0db88509ae7022423189f49ae3137406684b9131e27d26b6c6b307c935ae03788eb22e135a6341823722e211a406a4d67a3f619726b2c4d500de263a03bc0772405002e005865685f30be41534d638cae196404488189ac31be41a844459f7a3ed42228d229abf33b4781842d1e011ece9678f7084a71ecc12982591a191ece67b826b1e250d563d9835906aa39223d9d1db1e351c7638e87b29263261c33589309abb0f4455785e89ab712d40124d0984d6099412c8ed68a33341c2108d0885170a2c28c4b9f82e2356c5cf47bb8f762e7a6adc439084e39626acc05106a1355e317863118612e862698ba09aab10b47f34d5380e204fc1a84d518a22056e1f8815a9a9f43341a84b7f8cea3022080c101185d2dae35c83e495372dfc563428796d60a1c54d4c1d8cea2812080c10118392e865d0869e851b1afc1464d1f9a3e15442a48bfe9a3f4b6c5ee489787da397497b4013912e14440094d1d912e293668e835093df1b0440887e707da1774354921c8b2730f45648d1f177516162c585850b2627ba1d0c4eb07420f542bf45878b0e16144eb4997932e161c5264d4d8666145c4494d4ba3d2121446b4d49810e020c06180cb02c9351e2ee86a90a0d1a9e73f929f022e1a9a656d165195923560f988d480f3213403c4d4394ce1624536482f826220bc10585368027490c009834f1dba0ff4198420b86720a6c105839082b7056c1a643a189d647e4958420d87420e7c48241eb83d6083269ac303155134c62668aec9a5f4b941694d2d827604a44694d29907e2294832471997ce1bf45c841138e32044c4b347af89a61eba693c4d3174933661778246937b0e841ca89bc920f48644834bdf908a0a6c93c45cd859e0b547fb8d8c829b46ac0a685cd19b127565ef89d4841b07bc4fb4013a0aa08342f786b9002524469a28910999b106c1ee8512812f034c04b415b8d76056a55fcccd25151fee2e38abe8f3f35cc3fd42cd810e0b32116c02d045915d6333879e81c300fc0704385870a15d215cc4ed05710f362c083cc844b1afc11242a98dc60aa237dc0552115016602c86fa8f2b16343ca44a580661292113c0e3044d237604188dc936709c479348d1a58e2342151c65f0545025e066809683cb0e540f2422d803e08b2106d2430419220696388808bfb1b142fe4911922207bc4f94907920e26ca68fc4cf1ff534760289138938f0e544e34a7b873e0e5453d490987420e544844a81873e0e5454049c987420e544e44b87a1ca0d7a4a7c237062609ea04ec09d27b505561f683eb1656253c0aa8b868b6f013402485b704f5189e36886b90c4e0cc2682c35106960cbc68091390146340e16a8cff99fe0b4a680d37b080e33fe18982ae99fb3ed47b386951f7d33ee11b8cf5862609f2672cf250c41338e1f683eb129d307e299866f115d2d8e1f683eb16c51d4e06587528c4f104c3134b67985a16245f749f997ca1624611449384c6124a4f8c9f10b02161c4fc49fd93fa307a0adc32f127e056c198495f927e0d42163c2c716ce4e1c143895e96cf338c1438b670b022da2671d32b17b9337e11b831c99bb116c45d4cd5873a4c32668c39d073e299a666c0271381332e1ce8b0699930e744a1438f873a0e3a353c3e70d4d33161ce8afa95bf0e541ce8ade997f0e745884cbb9a02150a65bc027150527b65fd858d13d932d64b8858d122127f62c689fc99672c4c2c48af896df2fbc5b7928715412f6e2e892fe97331424282858f09c62e624fac331069527964f285890b2227d24f2cbdb0b1a27925efc58113ad27a665989e90b1a2f7a659c5890b2227da658c78707212ce625c868a94ff0e7c1ca8a7e944f2dac59c8be3250e2a6a49cc939144e2e92657c3a1073e2632656c14b069932ae549858b15792b8e5718af50b1e2b9a654c82b0b1e2ccc1d58b6482732cb41a78139043e14fa596c6bb0a7d298e1a5835102720cc24e0c39d073e298a4dfc9bf0b1a164c59649bf937e162c4e0411583420452653c40705aa027c9a14ca5873e0e745394317862e2e12651c3f5065e24fa145c28b1e6a347421b8d288163156c27487d70a6e02c2650cc170b2e3012541c395073e2a0a64fc6a50a0132762c8858913f129f61ca839f14f9326e16a911705052ef611b827c955b121430f4a9781920c72163c2c7152e160c55649af862a01b4141467fa42e2ef233bc677164d185630a86690cfd185e30b89af0b1a2bd2175c6b905d5326627a8b46992f16fc98f4c4d92ee16244b34665930e19944994a8b95162e9c2c78bda98271b8461d4bf597ea2f7c2c58b9297eb16249154bed8dc230fa5e9cc2717d2304c5dc4bc58c524632110c077044117362e585cd127d2ef612082ef059d2ebe52b8589147d15a68f38568913724fc44d4ba9873a28825c6c6e516dd2dd61da8362968f1b549b0486f8be20fcc4374af387ee17c256dcc090b2e30a2565c5cd0a6d2afe2e58660957303240fd49539222254c048892e953316042c48bd2951716242c58b8e8e73165c39c4a8987aa) (ReplayFast.packedGroup 6 0x50c45588511dea36e47a28f8112a6057e15d8a868287135419e935106762e0c1d989bf04b614cc457843f0c5218f44f788b5172607045c840e99d1636da053d041076601640fc83510696415409f86bb0d6a0cbc4af8915014e03a405a8d07222e03e407b80c923ce459428988a507e20f4c1d090e30a7e08a44578ee10a9e1fda074c8ab0766144c45283f107a6277c26a88510a7e169452940a786960164197905512be0d4409f8511014e341c074863f02bd03a688b86bb0d6a24548b291e701ee03e419786b901d20ecc0fc91e70192031c12385590a62107456083e5089a050c11489351ebe366c7a44143876607e445588af116a0fbc12a835702da050c313c67516bd050e3aa8eab05663a82074d11722ca0ecc0fc80f701f21aec0a18531158218f424d8627045203a2529cf5f1f3508a611481011c9605b475f4627876607e46c68d528287189c13b8152814f0d44288834b065e257c35c85ef06a20d2c197813f02864ebc053889b84f61c74063824682870d441a58511065e07e40a1827b0e3a091c2ac80c701a6137420e833c8e3b18f414141438d76144435c81f922ca055419e81430ab2107422dc0d3152d055626a8d5b08b600920a1c511076607e419e83db0822104c4ef849921c618f405b88ab01d33d7c0aa40b7876603a44df871d020218c4299405980b20d2c1a886bb0d6a1ae41968b49113644e45268d1d0042013416982d505320c5405b81f9016a22ac1d986b50d7649144a3853f067a0c14086814309a9251e20d9227065110ee21d8d14816f07e42b080b7128e294c81391550a85294e24a90a90679251e6b5849a816f135419e843f0c7a49cc05b443f89aa0ecc4a388ab10a23e047ce843f1a25251e1d9871d128e26fe4df817d02da32e24dfce2102e2334a4a3c5330c620b6443a819e913701641a5832d0d760cbc1a8813f113601ec35a8b4907661ae40fc89bf14a6169405a92450dbe22ac7af85cd021a359413a85b110b2251a5a4cd07222e03dc16a4a538a7e0f6c2078413061526fe02c834b065e0d4409f889b0dba1c3c64d832f06260c546b4824693531b3429f47bb8c6218b41b88b5a8ee722d431685328d2f1afc9a6433d876621e43dd88aa854f031c6b3415590a23e6a03dc0331aa9016602c8a4d23260d4489c804920820ecc0fc807b0ac20c1405a88ab1f063af47248911021a050c0aa410d8b4a3d7c7d0407b80b229341a891390092008482083b306960cbc35c86b50d7607e403d80c701920a9c086814309aa0cf420c8697115621e234bc4d50f750cf626a9041076607e419e88ab0c7a0a0432b877310f10cf631e82810cae1dcc3dd410d8b4e195c2a1868d0ee618f4140407b876607e403d814309aa1a5c455810d067a034c20c88788d2f1354086833d01a610643dd433d863a4f82086c6830c7a2e8c66f828280f701ec069831d1a8101ee2d380d50a864adc663841880b30d2c1a880591946464a02cc34b06a20434820832f127e36240d7813f07661ae435d8ca1018e032415385a71b0a02b452980591ebe24d44558dbd1e920aec77c4059a0820a9c02c92450015016682082a7027e02b403d867109aa0ecc0fc893f1b12169c5bb83cb049215142888697048e1a3420e8d3f0f7611346bc83ef045218644578059135108a60a7816d09f1053e7568ec30d2a3aea02cc26903f222d429988af04aa05b410d86bf04520d744df8059067a4c440a78b9687df040442c8b5116920fbc5a14697815a135482081f90c7a1c3c17190370f7638ec26a83b303f2362c6c68d910d2e18c448846979d5a1a5c75d4d919c9a05b47604d8d8a6622bc318800c9b170ecc6a9c1011d65294e35c86b514a60f6c209868d0cb932861a5835120820cbc49f8d89076607e465088ab1aa616947af90ab1d7d354e1a8813f06961ad435d85590a7e098c3b54ca186a20d2c197893f1b16354c1a5835120820cbc49f8d8903f2169405a80e9020235a465086dd0e3935a6341863d1ad21c4a6c5c34b0d721ad435d90411b160f6c3ba4d8b86961ad42ac8b2c9b1311ac4ef4d858d7235141984d7d8a2e078401b4d7b85be2ada6bbcca10201359e153800a9aab11ac9f34d518baa358c81f868c9a8b118c32d4d3f8baa1972646c67518612b06646857a952319bc5674a8d8dca2df2338c6710cd619a43338a8c8ce32a44560867117652a46336866f1521328669f8d450c5632826a2cc190b2e302269fcc290c56308a69dcd0b1265116e22d83e49a4349f41f24d0b8cd619bc4be4d0780e230ae0248350979f2f641f48ba4950f0fac1f68a86973f2f8c1f48bb0971712544b8825b17492de61f583ed171506f6610872b16f22aec0de8c2a8f772e7c3dd49e1966e2f3c4f08785832e1e12663c2830c2209ea51acfd71aaa35123d9c7b3146a10f42218f64946b342c21a8d068f671ecc686444792fa0fb44b3443b9f3210e47c1416f946a05bc223843b0882348243cccc710f2109c21c8f8c998f3e04687842d1ef925464a88cc69a6f49b41854871887210b47b1447d88fa21c47074d258e6a447a51ac16f146a10f421a8d3a946b34942218fb88733133c51a415b8732354493a413d873204f40ad4bad9a1a3dc42168f6c92ef135481b84b50932111604d84dc81e71354019846101e6116c0d8932c82df11140b784370872)) (q (ReplayFast.packedGroup 6 0xc0404584bb0822136c1f286730ad20f9c1f783b308d20404238863116b228045be8c23182e065c0df44719a323e742168f9287df1864299882b0a121efc3e186ff0e860fbc31886670d350fbe4e783bf03850a660099201008a0cb492189f506a20d2c197839b129a2ddc91882df013a1ad408b86b906461aec1d98d731a8a35c44c782990ce635a41f7830b1fee0f9c8728ab9098a150c23886df0322454421f91c326963dec27986c10a922ff423d8bfa89e727845b4443f96ee14cc41588b5087e1afc2a885491ef611ee4e3931488e3253408b8545030e03a413d8629060210fc5bb83b308d2040423886bf0cce1a6c40191bb133d11c65ac8a0116fa1e1460b44699a2e3e442168f9a887f2ddc299882b116a1afc2e085090f7e1f9c2ba8101181a29c43e5432d802601141a5832f06a2480419680ad055e031c069820525f90cf668d8f8908723e7a196c01324020114056835106961aec35a86b92462490c4fa832d1fee0a641ff833d0dbe0fbc32a8469087e45b413c82d4887f09ec18a886287df1ae435d865122c21a3219ec34b02eb0cbc1a8818702e90cb631e924524b2061c1ff82811a4240dc801865484d33b0c1e38f60815b4edc16740918d7e2034732903b0fca0fb438c4045865a12a404880ad0026480402282df067614cc5c1826907660d441a58117024a1aec35a832f1afa24541438c23101a1bc43de8783144e305c2a88e7e815b004c900832d008a0b7c2548091067602b41348b830d7e1bc43c1880d0f7a1f941a8834b022e1ad436f862902be0fb46a342dfa6e2145c0f089f4815b0cb4254809105be30dc2998013008a02b419d8b8304d20ecc1a8834b030e1aec35a832f01d224543148c2309a60cf4143c6c118d60a1c5f1433da4520b8e6468c3485bf12a4048833b04d22e0c35f86f10f06004c1968045015a15141a8834b030e0cbc074862913de057e5b78b3a815b18f43658ae5015904ce2e8905719b902b61a8834b0266061c35c828305024ebc177831d019203fc45d826309350116254832d07fe024479589d3170609a41d9801306a20d2c09986bb06461ad4056891509aa011492286df0c5208840af8c371846134c77a8f991b723d1415d82de82bf18a426a8b830d7e057c171833d101a204438b87e50dfe1c645f883810f5e2db219ec15f0aa20b8e5c186bf10421edc40687e5185e2de42798db70c4a3e04363847b176d057e77b8dbb1e8e057c7c142218a6622d435f9039028501161a5832f06a2004c0c3804502eb1b74074c28319b20a0205bc533116a02dc3b98142808b0d440098185030e15742a2834b0d6a135404886bb122a04cc056811709523cac19689d304d20ecc19f82490c7a0a0c14082ef195a2b0418e80c923ce11c40748175186e01140d7c4d3184505d62d289d317061afc40687bd02ea18c41098fa713de2f545ee8597179103a61ff8f2b170609a429986bf101a1ef4074863102eb2fc416c8b9881d327bc4a8835716750246009809106a20d2c09986bb0d6a1ae419e409180260fbc1d98175004202b404885d5006600d400982e3087e12a433884d5248a0cb41ff89d304d20d2c35d86b504421dd436f8d670b4a06bc226862904ba4adc8e18fdb1ef6153c5e780e913e5153e35f880d10421f943db84f38e662de43128ba6887f491436683ef006a00cc01085d509e6359c110877501a60f6c85b42e380260fbc0ba832d002615741a8834b030e1ad425483ff09aa0ecc171887882eb0cb44e984a904d214cc60f86bf02ea49143b988b502861fa43f387c110221b94352882b0a5e2dea0bac01302ea0fbe1a8834b024a04cc35c832f011a00da171c5d5206e0f743ba41758baa008401980130aba12a460f832d07fe09a41a8834b030e1aec110817509aa18f41458283050240dc95b82e2873735f428b802b073502463728c4713a22d940488a8485f3196c17c865484434f9c044846b13e9011675d8ef51b723d1468980e1008a0aec110433d9ae61dd2196d23100250c4e2c4890a84ab16344bc424f88423e1a114c42b084a3e020c0c6670cda2f020bac533116a1dcc0a18b77195202da0a1c5c10bba1bf41f68b6307562caa05bc7e72395029e0538e4902e23452053c175030232e202ccd15085a3e3a009c0130186333c3a98d0703f2210c6c789be80270164053834b06a21ad4197832d002644e402680b70dbe33fc2db40b7814e0d440099139009a0d2c1968b4900b2341426a8d1d1cfa274c5268b83076607e42a280b7067a42a421f86290b6e0c040a188ab1212214475d8c7b238a16aa0a1c3b3137e096c29989c913de20aa05bc34b065a0cbc4a780b68027029c1a586bb065a0cbc1a88059027e24fc00987d7248a1734189929b016f0abc1694013814e0d441a5832f127e0cb45a483b303f214442ac8143067a0f6c4ef85a500263d7c4558f9b1f0a10e468b401386a2004c288855906960cb40fc833d07b6277c2d286dd016d050e1a586bb16921ae40aa871d0b9904362c68b9c814f4104053814306a208a41d981f9016a22ac922834b22721aec35a8021128e14fc182810d195a2b020a1c351014e050c114c0492271050e05380590952093c15685610d9a0d2c52691390d7600840268143093608a42a191551ab6331a114c0bb1136409a0a1c54504d20ecc0fc89d309aa) (ReplayFast.packedGroup 6 0x19c09e83f306760a1c05b81330042263c00980351a02019c1f9833b01820f5c1e9813d02a618a41d9815501e640442b083051f4905565c18381037e04e44f7854507dd04e60df858914de2d9a079c6cd07a600bc01a86dd0271019e009927502a618a401080350266263c680817f01822e0c1d984a906760a1c03380b794fa30dc6118be50b12204437f84d305c61a62033c0b707ba004c14981330042263c01a8d01018212a419d927502a618a40bf8b8308ee0f2c1d980f31f123d047bf8381037e191417284ab08aa1eb43d887070ec6019c8e48d1f0af20b1c4f74067881e09241a88ef3040647941478f570576086c13c80251b6e343c7c081cb01ca21d403340f3816e0f74009829302660304010898f095249d40a980351a0205fc07991c90af20fb41d98287067606fc0af82c71e9903ce0a980b70266008400980c1081e263c93a83b307da06fc1ee83df05264044079911d222e1252079c33d02aa4c6c13440b7816e004c010927502a60ecc1f0846101e606f4366817110f106f61d9801324ea40442b0830504c505c6017803500260f9409c41538c52004c01a80210266263c68080c10952054c1f3813d0285054e00981330042263c25485330c5200d468080c124ea20ac1f68143905614cc35f88b5170622bc19d86250fce054c0a186bf10220704540415386762e0c65b81bd0b1220420a1c58905bd0306099863d02a6008400985d107560a4c1e98977092100860b8802107be0f4c06085ed002649d41498035026608840a1822907660ab41538323065b355c61b432389aa18c43168bb905b2309c2668f80854f3e1c7d48213173e096e1f681be82871dcc1a89011022e050a110c02107be004c14981330ca905c6010832d00250306009813300420a4c1e992750c7a18a41d983dd018212a411083512022045c0a18171052640445a483510952135493a825b08762f942aa897e84b713542a291e10af2045c60b8be51cfe1efc37f8c3112fe26fc0e5825b17162ecc3d78bb082e3004c01083d324ea18a409982930c7a0304254822120220d4408b8b49028613541d9833d037e0fb47c08d0f1c8a05c44284143905622ac2aa8b9502850886009813300420a4c1e992750c7a030401a82ad0dba2e540098133095249d43148221076649d41438e7d170613541a5901106460a9c53e8c3718461bc426987831f32154451342a7854e3e247c08f831efe3d0442885570c8a15545ee4221972a08821c0ca83150219d453f42a787da2d8c1f58a8707022e42110ce7d170622bc1cf8220849f17dc2fa8f18804312a4009839b004202de1a586bb16d5008609983e3075612a400983d524ea093c0108035054e02dc114d011169203a205bc4d51cfa0ecc114828b0a6620ac45a877307da3ebc20587f702ea011c05b902b039e1b644cc9256854f135400983d524ea0f841d986dd07de098a127c1330baa195415381330baa0eac00983d524ea11ac208824f20222d22127c4d523260ecc33880b70453093c1148f7d086e3e32127cf93049e3e7205bcb8916ee22bc1cf80b6882300d407442a7826617541d583d5006a004c36e84112022341c5a482a68823135406243efa02226a418241438a6620ac45a818107da4d5c0a143e5802640446838561139a150a1d5c63d261504ce009813305e7298c3a39262826704cc00984c307561a14345860905e62ef21d5c3df0526130c185832d87a649d420992452022158217cc0210e1d0a4e04483db14c5056e4088261243a1f9c27f413382660a4c00984a905f21a1431e86cb248a056c1968d59080a004c149813305f21a1431e86cb065a49140ad83d707b222ec06990110755057e5c18a7b0de21e0c0af43ab99761582196c68526c6124453184b90ba222ea17cc4a9065a356409e8405006a00cc1ec82f91a5201bc203432da6c64dcc53182998baa05fc6a241338526004c0448a6308c61184342863d0d9604ca149c4a90526004c14c920123aa04bc35d86b90eda0ffc1f2922111910b7e5bd83ab16a50a66254829300260a641cd926314c600d40198021065a491436f82df1ad90cb693a832d17b6158214cc4a90526004c31e868506960a641cdd18707fd0cbe06380c90d190cb6342829906950b7e34288190c9e032c6a842998d761ae414c42c1808e06240e9429987ca0234531429380264044149834a850f1afc14342938026022453186b505322cb41ea9275097e0ecc18292450d1a40841498fda84c703140ba8d6104c50a664f182990026022453182df05821a1216fc6b50112298c25f863d11760b0623590ce8533004c0448a6307aa49d42b086b50026022453183e10a8506fe5f892fb17dd065e3718bd682eb065c9cf81751f7210a47d74197832e1d62009d0410025065e3ad8fb508563eb20bac43508463f2a022c0ff0639004e2548013008a48c41a5832f0d6a4804196809d05be0e6c92189f50532065c0ba86df06960d4492181bf0d0a0cbc35a86bb07660b04397818304f20b3c15780d30906168c26e8d1f0b6229bc13442c18e5e060c131c2791fb506fe08b86b506461aec299882b07da10fc29f82632152103c16041758696065c0ba8012832f0a640099201008a0cb492189f506a20d2c197839b24620b7c35a81170d721aec31e924524b204cc2b68545030e1e7416782d30502))) (q (q (ReplayFast.packedGroup 6 0x8c493c8f2f233216c40134039802600e41d6855f0a0649141f38cab0b4215b435f93df159100e63c1854520de04c48df85a50a36145427684ef0d6e06cc27e8161002609242ec8353248a2abc26a84031a7217b401c806b009e07cc0d8802703ba4e8c179837b0ebe1dfc38f8121000237f415f8e0885e70e8c150821905e51e0e098906f002617641d685a50abe140c3b6924522464ee435b8845155e135469c85ed00d6013c0f981b1004e07746e3875f0432357a39ec55f237d1bce35f90be85430864150873c8db325bc2c0897884ab095448b45878de62c9a150c2a10f05043636c858702191e0e35f878291373cf452c488393de2bf243fcabd0b122a8243ec66715211cf6337873c89f713ec58b472f866a1cba1becd4b090a0df2407c343101d21e63a3802690ef0a04141823510eb0c7481193dc812f025c98d487187da28fa321c6430769216e3e0852e88e311c40c7484785363f62421c23519e90d161a28b20905b0cd414e405380d6014a414c5dd0c4a1aa45c78a8b0a01209e924844a8393072401b4825826223523fcc39d13451f5e42d82d485ff034c17f92f28f97213443e8847110621dc86e887e80a7028c09a83f900a51f0e1da80e68f770cd43dbc23106d11ec602584048ec702948ef8763039d1eb63aa8036858b0b1432a479d830e06248ef4747a35e1adc3a34785a6ea421c57a4783901a4ecc34b40098b9e0022107c0d308be1dd4107477b854a002a3bac45f097212423adc75b00e11d9609d8aa28ec7042c98c475b81f242023acc98f0cae0a9401b40098d0600223aac12d154510de88b84988013195c32a8009086d1d1e23288951b46069441447398e7222a23a1c2a50cad1c1e383923e8cdb3e4c2fd8f1e81e30a7c954816b0cda028c44080b701e11ce61528880802f13ac00b84de8e6f028c16a43898cce19bc539407f88ca01fc41386b707110f964cb858d07c91cd63718a508e670ce4176472f8462024a026c04d1a5d1c661e285bc8e0f0d0434b470580d60522176c5d705d901ee275807a8db316144ea469d8026353a34cc0331931161e2c085868cdb17546a2466589da1f5a32cc6bf212902e600980b889cf1b8c273464f8dca20b2219c63108650e261c488248c3b1be43b240f181e2237230cd25b0c4a30ea236c07f0e6a11b2304c29f231e1a0c0054409881214ea301cb79179d12ae25587368bf31ac449d88d2855f0abc33f45ed825a272a2e8c09f11a513665b98b651fea2e12233c4d908ce19cc9c545cd87fa17c22dbc8b31171081635e8acb0a2901360268204898719a426143a1834e0e822d8c23105d915b63718ab28477224c01b82ed054a08ec89f45098dc2302a234c78108d10c5e1ce92ee8223436c16741078a124a7c0838111121d008618b802085d71adc17545698bde19fc007455b955e4f04263454f85362692241c4e90ab61b54241451989d246c408d8b468583061c160451785064d0c02585f089ff063c055804b238d13de96c928106c913ce5918b0915de3fcc58b41159122227c42280370a220452262cd2d0ef5130e3318c3e8957197c33489d8890f133c24344a98dca28ca23dc7f7081622d2238c85f01ea0632235c309142911a664f87f8855f485c11d88f4840b02b410280c7055d118e5498bbb01a22efa1bec23d06fa11868cc8f2e88ab199432f8930887f285c2c48a108877180c72f41658106030c0b24439a152453432c443788be0352191c3230cd22e92212c55113dd104633586671431103e4c6858d142d0fbe009936904850f962c0899487c707b439c43d78c6227ba149c16d05250a1e1eb83c7050d0f8660e89fe87af3dac4388518839313dc230857f0af2072489584968797133c693439b9ace034c69b4013a296004a1c0cc4518fe10b463e433d89a6133c4eb432d9b0237640004323984219b45d54305818e4a8a179cc6318ca10b462042e5a1664a4a171c23507690b1e3f6881a858b131418542ad993a1872153c6670cde2b1a149cc210cd62ad20dec1bd1a750a3e9cb93d2850f335c76384390bf109a696c8ce484c703fc0ee4229876e0e2a110c3d1198108760698246843703fc8a788e5063905de10e870482db19bc3338aba82cf059c0bb816d1b9d059e6f481671c41077695b831c8383496c3128980837b342c333892e82ff14cc1f6882a82ab3ae41e38f5882872ae498d413da6921262099c6190fee077445a40f39c420d6475240c18c6218b44c14013a082004a05bc0d3076d00861628c2e8027004c01082f280cf011c9a74021806a04cc0098021131e0304680817f00ce4b5419d80b707ce04f41e983d701e6050c0af815502e318c40a9c62d1879050e1d98fa91e9a054c19640f3916a14cc3168142816f04cc010801300ce030405b80f282bf0b8c61b40f387664b5401a898f1a0249d40bf828706762e0c0798a7d186e308c5f285890ff2134c2a8880323e20b8c1e3869c81e749d401a898f1a0205fc1d980f3037e0fb47c38f4102a718b43188a9b187103ce1d992751f523e2407991d50d6a1b7c2ae815305263c5424841539f1210947ca40f387da18b43dd8962816f004c93a81330042263c01a8d0100ce4b5406085330d7e20ac45a833b17060fb43b98fc10c4a0e0409c903880cf008400980350266263c680817f01822e0c1d9862902a6) (ReplayFast.packedGroup 6 0x14121c0c6cf0472496414cc63d12760a621afd03708ae126214cc27d050201ac2428aad0e82188c03783d306bd06ce2e782990e81022e023802101162fc45f0838109a618c436386670d7e0d142ae8beb017a4f7c5f78673032e06cc44a4381870215742698386877313c418b438797d62b5405e84f1062e06fa1c0c631068b134c5f58bcd0aea152c2a68fec868306cc18b86bb081a1d2c13a8736862f06cc96980ab21520b120d9c5d50cc1022e010804717e2199c31e925904721b3c35f808b036618c418b87e71022065c404832d80fe2e320d9c23926620ab431e924504721e740d983b8862f176496085bf04fa0a0430f862300de01ac5c3408b97e218f492c823900262bf455083170c62022a164c2392661022e3f188030fd61dbc33382190612312429a82c9099219cc045849b08ae188218bcaa10c621bd20adc15b0d461a9491a85e285171afc2ee85e10dce0d04357419b8d461a942978631033508862a8858904421894352885b0fd1088635f8261068e056a0c0c6bf10421a5c8e287dd06820f1c2dd900d0a3e47c2023c021053a011a03dc8010bf9011e0108047030201ec14585d907fe088426a8013062e15741968345073a2c5a1a2c4d317ed0cb600992e303961fe218bc6ef00260b04179843305b2300a179c01305b20e7458942d98dde134c92a85510fb21c62160c39d15f90a2e2ec83ff0442004c18b8cc515be072c13d8cca8397157497a819904ea09dc16a818f0396064213dc1530dde152467c87bf0fce225c312834484431354009863d02e218c47dc84d3099e0e7457341718472004c9988ade80f713542ec802107fe004c35f807b172a08842ae823b0d8e05c416c903d102220343c487e70f6a1bfc3de85dd051616fc354827b0a0e0d1c2a88b1284f70b045f3417189aa17641ff86bf04f605c49ef427b89aa2f4a110c4d50bb20ffc13d82d9044218c481d42d98c3631fa110c0130c621afc40687bd10221bfc3da87e70f121b1c2ee85bf0d520a2c68f82c10a0e0d1c11042c188ce2e3a145c5dd0d5216fc280882908ce2f9a13dc4d50bb20ffc054817198fe3cdc61740a98d7e204440687e70f7a02a431686248153301c82e8be880f71b3c31e823912760d8c140806b155a4cc48754047804202a4922807b053a08ec0098b95008e16840b8423b8c5206620b8c69909aa17641ff86710026066413a827709ae1ecc0c8886902e208ec622844318fd08ee35f881127be40ec3f387b51af61bd415f8ae9090e2c8203dc5d9248a011c397867100261afc1b1809325ea10349bb8329227a453c4e090630156215c854865d170609f43148b95102201ec37f82d907d6118a03dcb830d7e1b1c9ef8c3a808f0a742ec8671002616840cc84d50bb20ffc00986290d9e01ec062804704f22e540b8823b18fe10a463e423b8c521afc40893df0fce35ec37a8221a0f22c4a0b8c6bf19021fd44f793df153901ee81b83d1083647ec8e482010caa0f742bc833317062e2403d40a9804202a42ae82390bb219c4009823b053a05c436785450bb20ffc1a98221030e011c71d81891c2637047b48efd057e1d72110c4d50bb20ffc14582210666080211dc6cf047215142ec8671002618a413b829d0b4208841998201047508862d09009172a08ec1108b8300f508ee26a85d907fe1afc1c08b9527be20444f787e715f21bd454e40a98aba0bcc31480210476274c009928b0a8a17641ff86710d7e1b6c31e827b030e26dc0c48363081a4ddc1b49393070e0a7419680a9134e18949ef87e90dca1e9c26c427b84f61b6c0d9833306d10a761f5877c84770b0436e82808367436c1b140a98bca1f8c40187e90f4e02a45ca903a81531b9426c859281230cbc8a3407b81221b1c23640398bb20fac393402188c215b401c823b08c204d42ec80210666157c367828f041620bc42290b30a25008601c823b08c20f6401086cf00f600d4026407b826a14dc0d992110159008609381350e460a747f580210666462c6928840804313b401a8013135a01ec086855f0f2218a42898d37114a032432a80a90ce606045bb86bf1022206c37f87cd05aa0c0434d8020853b04d429b88930539118611d84610abe146c28a897b07f216161188bdf03650e6e27587230033469444a80150a62006211dc39b047615b609a855f0d9e19944bd88930f6d08ee01c839b0ada004c94582b913e2157c3c8851b0a2a25ec31483e707f21adc277823b10fa1b1c2c2903a84772ddc11d8ab08b0b08c435d801303660bb4236456d8e7a04d46a6855f0d9e25ec4dd823126ed11b6593821915990f662af924487371764338803900264a2c2af86cf0f2249143148461026a0a3c086839b0a262114118840c87371afc2ec83e72246100c36390b307b20ccc1cd8b77164e4f7c1508ac4821b1614086428f89d60a3c8e693c3272511862af85d90ece146c276840300d6063a1d6c6c720764f7c593821915890e8e2d78f04824313ac5604039807204842ec837b8262157c3b6897b03a20a6c5cd412180722094098906f0bb2157c281876d248a46fc0e89123155e1adc276884509aa16942368473013e1a1416a82d3098e218a01cc5d90072048433842f384fa0a041b1806d229d00e601c86290f2100e6090803883bb0bfc1da41b38462118493c41218abe1db44bd86b70d76)) (q (ReplayFast.packedGroup 6 0x3a4a008c0130532004c2ec80210d9e1eec0088375164e00840098b090c6201ec0b681218c7a0a8a008c4eb059a162c2c682f905e601e48cb81c904ae00440d18120854708e499892f106c643ac3894171804205c4151827482e3005c1b081710bb200842f980130d7e18c41d2816d070e15d41f3838123990e9631885d9004217cc35f9245070315144bc89890dc209cc12ac3c7262105c601086cf0f76004c1c0817102da0e1c2ba83e704aa07268dc84eb232e04a40e443878fc21fb44c485fd12d90e0631e89790b1616344ac8917047213ac8cb870e86c300844c542f986ea2bb2179c3751371005e00b802100260be417982c503020ab41a1c3ed0c6205b42ba87e90f4e1f7414c855509a6162441342f385e6005a1a0c37515f50be600b802100260bcc162816d12d2262c333862b044325144bc83ed04410b162ac84e90d32144c161895b0d1e206425283d3058a4932179c6cf0472491431e85cf2666187c296833321d60d8a00bc01705b3008400982a3055a054c14c42cd86ea2c52163c37516410a8e4bc81531315005e13a801705170a2c00982990026008414582a30d7e2b5c37182ad0cce4012156c37516510a2e009802105463d7c4bc80210d7e25bc4b6898b0dc60a2a151c6d915ae160414cc375162d0a2e2a5866709a6425a13ac021002637ba0c0c37515f9005e010813b0d9e004c2ec801702da18b40c086fd07d61fa43d384f306ea25e47f9896c830325641ba8aee82e306042c5817112f106064ac817186ea26c200cc1810b1605c200bc4eb0032469435c8531204e0d9c00b907a83030e94589417195d20dd44aa416d930a0dd4591413b8c7a08e42e782f926b1034616385fc80f3199444f83f90276146a01cd0d32451008601c80130042023c92180648073008406680cb0186034401c855d109241c201cc021011e008406180cd09ba03440448083005e006c00985d902da01e42028495007205c446088b11196163c219417182e2054e1f6815282e31704333800510f622fc45088ad0d8a1b94269858b030100e646288e10072054a03cc013004203440b68667000a032c35f85d9109a157c3c880df076a2b9498e80790d0e23e440d85130b821f342708f2f0d2e1f2c145827504321b14166416d8d7e222447188f3119e229c2e086e5064e139c46c884d118e16241f6808a81a303340658089005e021c11c92590c7a105c89b862081171524153408189c615249c6407f8c5a27ba023c66707ad0086010807f008e0fb400982c0808f01fc0238021011605c416c83ed0aba08ec1f3801302da03445f081bf1012199c35f8299247a134c2e08343055a020415142998cce1afc1a0923c82db2f8414c84d3154205b457e429985320bca0b8c08b00fe011c010801302e20b641f6832d97c20f9c5e684d30d7e199c318836117d61704362807b0552199c57e8bd717de0cb40c04361868217042c0858d0c62134c1b089dd178602949b99251089a2f240df82a286c301ec1a1c58d13d621cc4028b66868318c44f28a9909a602949b99251089a2f9c0df85c305450b6603f83ed00422fc20b8c07f07da0084023807f01162f8445b83e7002605c457e82f30c620b62179c6310cce2a7457c82190612134c6eb925282e318c414c82f315e205c454a42f385b2185c3c2807b164e1d1c179407b80f61eba179d251041e111426f42d982e22a8214cc6310cce2a7457c8a990432134c7fd88030fc61da42ef8ed10ffa16fc4808be685171704383427b89c64de41b0417189a605b610c87491ff5022e1c0804680ff004c03f808b0b424bb40e588bc811701fc3778021008e004c04580a905820bcc2ba87e90f820b6482e839d160102a636782390531022e3768013198a332c0b8827a80ff0084023808b070202a403f855d047603440b6866705161b1c1a08789033630b21a0cc2518261092145c6670b1204e461485750fc6200c34d83b1193905b62ae823b02da1b1c61f416d8e5e27a405281cb1a0503462ae81990e5e0d0203fc021008e022c1c080a90026034433381530c6205b4363828b0f121b8c372843317e62ffc03f8b7085172c4c5fe84e30a9241744f787bf0f821a8c350828a82db1ba46148c030aea1fa43e087e10b821afc27185490d8a1bdc2828343162d054e33386bf0b12066c410880d0f821f9429786a90c624b02068c0470702054c00980210116011c1c080d102da30f2153c4e30d8a128a0b6c5c11652303427186c507ba4172068c6eb0dd216246008c27162a3dec27186c50b8218b431283870cb102a600980a90aba08ec0b680d108ae1b1c61487890dc630541dc8c2c81a316242c182a70fc6200c230887f15aa13c406883171859118655b8c0f0a6a13c418b813882db30bc61e8a9104422ca2054c013015205b422b86310cce11842198c0288c32c4c5fe8ab70432225a22bc6310cce1afc0cd880d0f7a20443f392c10d5214ba0b6c6310cce05b2153c6670aea17946598219156d05b62c486e9193a21fc56a8c29162e300c43c821909c61b145bd83270de502a600980a90dd619bc0b68389054e2aa42a885c10c5a138c3628cf907bb1efc3e0828b8fce0a2a054c01307ba02a435186a502a617743f487c120ba14bc60043dd8dd2162455d8c01184e2c547bd862d09c61b1431282190de60e1e3f483430f82) (q (ReplayFast.packedGroup 6 0x176400880950dbe19040e485d3026201343678035066a08f410581dd06c901360b585d900221b3c2af86df0c8200e404a81350262174c4bd8845134a4e4c28980ad009a0f548b8860b23320d8a04ac55f0d9e1b7c32085d303921d9c28d86bb09de13b404a801f047a448c1b282ff076a153c89f8825063e491a04ac845009e012c16a82d3012a064a13ac3ed24aa09d2145d21d0d52240a142c3ed24aa134c13ac7a31366112a0b5d14b0559056e1bc894082a30ae4151413b92420dd451240cf850a04ea03fc6bf02b500e68a5807f02a200e4006c0110d9e0d4c006855d0dbe033c1458319087e2ebc52c85810b1228ec184871b09a63bac88d8a06819f18a400880cf02d608361b98b1682d7004431480cf050a0c6435f837302d63bb4630855119a24b7457d416b861a0c0c53940cf94b204ec66a8dd710060c640678551147e3a4450840cf8276319c77680cf20760c24438400d8632003436f816b041a09d41b98d4315ea0c0c9808eec84eb0dcc83c87f11a85083652c820d0b12152c51c416b8c520c640b58285059a09d4149c37320f105ae314813b02d5003618c85d9058e0a4c1668a59001a18d41b9878515c6350c30b8b1515ea21e41818add0c9246143398586859b0b3431a83731602225c57a42cd947a291452b8631112d0b1e2a28319041a0a1431a827505170dcc27d428586e60e2213ac37304ea0e7c1818c61110509d6534889714cd083609d8cd51e7a1afc0b58631041900362ec86411cea485c31a8ef104d633c48748187031236840068e331bfe45cc74f403980fe1b3c00885d90abe1b7c320822100fe1764367855f0dbe004432081c9063205442d2803914b20dcc3af8b1514da0c24777403980fe1764367855f0dbe004432081c90b4a0c640a880390b020a142d68eef04ea11ac52742858b4a0c647768f0702020c24190403980fe1764367855f0dbe004432081c90b4a0c64314815100720a141b9875f04e90a1635f813b19aa1cd434b903b1cca203435583e70eee144c28d86bb09de13b408b81350a6e0d241be823d05da2c9a13ac0c10d2218741d140398b4a176400886410ba60c6431486bf18ce3bb478381010cce134c781869109aa33b44bd866504d608f48098cd5007108862748459095d07262af85d309d647348df906d08b24e4c5448efe82e3163418940cf8d7e10fc0e48a1080ff088403f80cf04ea1afc2ec8379037a05c44998967189a111c1cf855102b505c62ec81bd0c660c342698f110d3e338c1f6880312561f8c3b4839f27ae177c3fe8dd702e216fc1428581002a2572067c07f0442033a106c87102b628fa067c01114b2249409d86bf0aae033c50e8baf10e228fc1cf815a819f155c0f7863109a6083440b80cf14810836269843f2252284203fc01104420ab403f820d04eb0de44bc420d802201fc1c1832b0d9e0de42ec81bd041a18d449a827510063a444c542758fc6375c2ef85810b1a16fc4dd890e80ff29641c18925109607e42ab827500fe18c453042758ab23a6a03fccaf027624942ab807f0b1a09d44cd407f8aae212c6eb8e650fb2431414585b9146e134c2ca810100fe297a156c2ad05730de41b98944855b0044151cfc912490a36146837906e624f2146c91d06ea2882145d0ab0b7909d60fc83191096313c74b82750b1a1d3213ac6bf262108868a581518022054209ec13d09a907261f6815a82d7292c44b8a408277199c3378a1c825304a40e9411b8d9e29e41b140c19dde09ac67740af9dce09ac6734021804234243e98ce08043097c126826519e5004600880af0026023c0109263135902be00880cb011e02bc1da813a815f0084008802b0026006c06181fd244605042ec80cd0112020c017802d24de13740578405106a125423e88b904ea20ca057c011019a213414585a7277d0266199918b23520ebc0b58609062a0262008c0110042004c05782ad199102be00880c10236072411082c900262c9c0e483330dda0084976894502da18ac33a83c30d36200c3f187f30c3202bc92583e7050a11349b9839115de06942278ad684430e7400841c9802622f209dc23906c5046e06080110042004c08d8333231646a414f83af0276002c0b592ec827708e4922863d0276173c296933282d7068440c809f02d5046e00988bd0021030600880130b4101fe8d286b30d6e1aec41183668033046c15c4017838e0b42008c0170032048401080130182004413a81c9059a0d045f682c70aa601fa008c013002e030400880190ab213a411d851307ce1b1c40e40c18022005c00c81210042004c2ec85f3054605b4060862b044225a2060c967130e030414642a38ab208ec3b583e70d8e26220e4c5d906ea2c6a0e0c04707da066a00cc017002204840108013038200640e48275868606020e4c2cd0b120d0200cc6eb0d9e0084009855909d21dac11d851907ce01e400c86250fc6200c0e482990b161ebc5df41c9859a162c17c407992b6199403c8893046248441b2937b004e44f486d88f6838304840e48021189a004c0b6862b0042004c0e083ed12d1072601080130ab21dac11d83e71316070637581c10fc6200c0b689790f5e26220b8c9650b1225d2068c375164e03445804011851600440b841a386ea185a0b8c2d904e900460b880170026004414c86bf055a199c2698375164a) (ReplayFast.packedGroup 6 0x1de40f48595177630cc96a87ac8303134c0c08beb18122b245918489061209cc50291c5174230ec3728c8f0b2a2e046d184d48303134c41b86e5191e3c54644840b15562dcc1848333043631e2090c9c1251646cc96840af8b4a02bc36086c30ebe2be43178c94815f134c2d081210c5e02ba090cc1905523022057c4d3106e1b8c5588b77191e2fe45598cbd0666086c20583091edd00e60068c230066048492c8feb001a27e400680330242157492c8feb00ca0e3c7f5823b001a30dc00680af00720602057c923077202ba0c0c4d3238a09542a883090e2d048600681a7184600344fc86cf001a06040908c37001a00e4006838f1586134c0e4806503662a3458f8c0518622f9419983090c5e102c24482011742320c500859509aa368c49141b390221bfc50d8c308303003461b800d039201941c786cf09a6060431e823903de19c419d82c9036507be60282a9182d060601c8180839315445e34181815e0e3c84b8d770301069e0068c2300660f6400681a70b1a157c0f784eb239a07243b68aaf0d0a27f44f689fb07c241aa0f7c581182d069e019855f0d9e069c275876d12b60a3c4bd8d4d0f6d069e00681a7186d07262af84eb237e1db44ad839b051d069e269800d034e152c60241a780661e44314855f001a019c01c8181815e0e3c5868ac2815f1b8c60b40678b4a1b0c3af8c92807319ac561403382a200e4367816d0c7e019c0578605004e007401985ea82e31354342813915162fd43178a348067234c2f8886f094e012c43b401d803a00cc321888e815f00e40b680670d9e18fc57540678d9e18fc36f80af098a0ff41fb814700ce21da0b6c00d1ccd00e60b6924f0072046614c8978807305440b681f90c7e066410a85590bd605142e48039039207bc0c0403982da046436783330c7e08542f585c90d6e37140cc855902e205142a2928b03f242ac2e485cb0d6e088401c81a711a617c4437804b09aa05ec42892de807306ac558801d23e248e426485950a86106482b80c900e21c2c01c421582da18fc0cc82150ac218fc05785c915e62a3a10ac16d0c7e06642b08119066605b431f81990a8a4a2c36780af0d6e17246e281a3034e173446941a39562085208cc16d0c7e06640fc81a30ab2051408c81c9030218140f7c1ef08a906066fa8bc50acd0466855816d0c7e06640d1855902e205142a2928b03f21b3c0c092570b2a16e43ee822110420464625422198ba2f140d6418182da18fc0cc81a30ab2151494581f90c0a06b40c085ea835b1a1436081bf18bd06065bb8171104247c43e081ad02e205140ac85f110de0f9c42881070301068e0d1816c8393221c3358112834718fc0cc81c90ac105c60d18170842f1b0c48341c9839202ba10ac215274a16042c68692842b42ac2d281f9042a1b0c3af8c5a842b48e4988810083934d041719376815f18fc0cc80af0bd105b600681c902da0034090859e83932c441ba897082db003410a822112224a2c0fc821702da08f4032814512c2312c2ce8285136a0e4c58e416d8666003410a891103f21b3c100829302da072210ac58d042a26d20e4c00d039105b6629816d08163012149c6c318a22c642058b02850b0dd4988897c847b156428c4217801a085c110cc1b0379085e0068a8d12224a2c58f86c3042a07262ce81c8842b0dd465a41c9a62230da0b5c6c3144502b650080ad163d037e36080cf8d862bf2060c3f307f6224a057c6cf07fa142c1fa891e815b047c5f240658d821b0c57b404d914a125a01cc17b10a100461f39250801b452c006803902d6025402680111a9207840324095819a032c04480850aba438c047867a801b01342ec8011007205ac06580c3063e35244298dd50019019606685a30bb2006c0178405018601cc4ab8215015e030447383ed117d0136008803902d6032c06186bf109a157c9218483011e4c7418f80cf00ca037c04a804d10421f441b987ca812b2134002885510a60f941504039a29600e4056404d86e64e9201cc04d0b1200e4151804d0b12088201cc6cf042e1b7c0088039009a0ab42ec823d012a013400885d906e607249d2423d8b1a160411e8095a0de04c404a423d932a07260e48640842f004402682ad0b12157c105c2a31e7901368a5804c8337151c520404d809a02b60088081841a2962026c6cf02d602042ae86df009a066c0ee816b0102157436786df0c5202b40b5804d0102157436786df0546066e008862914c2004452080ad8aa20fb492a836b09a61e8c2ca8409089102060268039002202b40cd8285047a0a1410586350cce0b3410b825f16024c041f692f7010246ec3df87bd164e200c3f3869b044a19cc9c7933a850b2ea451e8a4514ae0fb431892f70cce1efc3de87e70449066e0cd86350572077414982848573066c151c37315f90a2e1b98af0833700441108551145229841f68631073a199c0cd828a84430044520415383364872056c04d002202b40a98221047b0dcc58a42218416199c1668217160210cc589420b86e62bd20a9c5d90022190402680ad0c6a1b3c36f854502a60a140eec3731651054e008804d015a054c1b98afa82a70134160804d002202b431a8039068a0cb414e40ad815a28f452a8a450866295a056ca4114c2054c1ce8a28809b05ac36780110bb2157c36f864104421b3c01c816b0abe))))) (q (q (q (ReplayFast.packedGroup 6 0x6d46c38dde80a7464c697400f8d9e0044007833306d2485c917838a801f00cc008801d00a619fc36785ef23261ae400784f70221014e01980110d9e014c19982af06d1014e008801d0126014c045864d0132062c307885e813309741208b74811700cc008801d0d9e0264045854100cd022e051808b05aa126c178914880cf224c033409987e603041fd806680a7014c2af87670a260fd429b409380220542045d3890ad101e619e89f680cf00dc49d922f06cd014e35b8df910890076008800d0271004600880670ee200cc0088067003a3f9436a863f262618142f586df07ce172c2a28559028e100428b804f062a014c0fe81d280a704640fc84d525da014c30a86770956047c0008079215637c203cc8510902134c17c405380f207e44e984d500a6022c8558c54811742ac8f8407983f2085c0d6405393a62144269811317da09841a0401d80660044033809d0daa18fc989860500a6191c36f886f25aa0f9c1fd8545003a223c03889a103fa0c1c3b18145034e05ec0ca87d502324dc4558898b25da01e4269865f12262c9c4f3848c80f324dc40686f10f7a041c3ca890a80cf00cc008816d0aba49640cc8067039601e40f9808b062e02ac96990a9098221242d992bb21c608d40e38363070a0b42045c6530f8501e63978191031a01ac13c8277043e0b3c0498363062e0e12033d2591fd6157434c806704ba2ae443087d680cf0644382818c80a71b5427485590ed60b0c922869912b63fac16280790281004601980111fca056c367863f262618149cc85eb0f221b7c6ae89af07ce1a1435b85bf0a8a019c9a184d500d6013c0b882811a060b4c11184ad03664b44976805317822ca45f88121181a30f4261818080cf15142df83e710de24ec1118053185e2ca45f68bf1181a30f42c4840b01161b1480783270b2a04049a98b8480a7014c6018b09179a30242848c0b0b1218bc26986c3073a197c5bf922880a7014c271806718522c8c6098c3b0b120e7432f921c80cf014c36280990fde18bc033409989c61b043c08cf90a0a1ba440784fa80cf1b1420585fe80a72f845f5807b17dd00460068c3700a600440068c05001a0f2c1ff84d51272026465f8323174a2f64301854909c6019a04cc00d07960ffc26a89390a962f9458f8bb50cf2138c1ce83e900cf31fc3bc40538022056c01983d90abe135402981310a061db40e891bf22462abc276884501321694239809f0d0a0b54263847880a700340298c05186e019c2a58c2280cf019c33c8c231402037c60b405389d6256c1474011801a30dc0068c05001a308c0198053001a056c1bd80a9014a07242698c3117ca27e4317807b081602bc61a87010022305a029c00d00a630dc0068c231402301458f8be509a61222029c6cf001a00cc0ad80530abe08ec4bd8585105a48441678301186e00346118a01163e0e7461a858d0d8609ca0adc03302da056c367863f26261eec2f586df1086172c2b083fd268204541da415b82b605b401984d51fca1b3c31f93130c0a1eec2f586df0d0a4d542e58561062a0ff48bd80371a0625ac1d089a1036716942ad415b82da1b3c31f93130dbe0fdc2b0413b82760dcc0ad41a7866e48320cbc74f07a617ba06fc6e307c502be2cb84e50d8a14a420587c70f9202bc80740cf98f231dc8e2407b8c5e01ea028c4d3106d00e615d8f3a806700cc01c81dd14c100ce01c8081007200cc36781a700a2160406785450a961b7c31c80df1fd606cc57f83731485033e02881a7019e037e02885890072082a067c58109a600e418c80330d9e157c36f863903663fac06783091ee2135478a869107ee1c0a067ca1506e629aa028c1a709a600e401986cf03de037c2ae86df0ff618a42f783e708e2045c02882150402154438b8cd1032e0c2433580cf2389080631484d3040a0c641008309073e31c463991c48403080466a873504c2284210ac6cf09e2228c1e9853e81bf07bc0d38039249e085406f82058cd6081210ac5510a960a2c51c40df8632081406f86370c5e297206fc39f06123a4440180df09a647146378f1518da1a44621842708d20a8c5204205943e08061b98a7483df069c01c831900661b3c2af86df0c5218e47f581b30b4a07bc33582010a96287c1b9830d0ebe3dda0f7c5a509a60c640f7854b04023fec184839f0dfe081440886c30ebe31d2102c6e317f108065348373142507be269831900ce168441b86e318e60c2455941b389d647344ad83f5112608120d3c00d007204e699c8b1e815f0f9c3e787db079900e601986cf00721dc431f924f0f221b7c2a280af1aba30bc0d38c031852102c8c6862f0d0a04e47eb41a7938a2f846018c29162e2af4360840b0d8a138c317866b1912069a057c033007218fc3c8924f0ee202bc0d9858917e106ce2c48beb179a4634317807b16cd069e90e8c9704f502be01980390ee218fc92786cf0dbe1e4405781a7231a159a0d3c121194a15145f88c0d165230f48c681818d8a2fb461f85c504f5048636086c315f502be01c863f00661e449278771015e19ac090862f1591048632f866b09a604845648aa10ace102c8a183e70e0104868c68aa6815f00e431f80330f22037c01980390ee218fc3c8924f0d9e1b7c2a280af0242134c9cc81810c5e2fac6048b230912138c50281a7231a304a0d3d1f1212e) (ReplayFast.packedGroup 6 0x3b40e94171908e009a0abc6d102ad042e28d8049021505be06390e082db13c47ff416b89ea14fa0b2d271219a146a0adc813155e05ba015c02b2771051e1ab83591f1e0ba479441418836107401a821c8277330c69e85271a5504e635f816a826f0c341818aba825b0c2450b402b806200ac4bd910a82430db404a40e1861a038208bc94500262492085c10b0a350426002829080071a0400140e58d8211a2070c66909a101563c087cf00a90366517836d144103063a88a60816320540f681b8803302c400c40a7800a0dd41bc80a715b1025604a800506ea2b6404a8379000a029e0098a30812b00144a54083a22e020a043c0c1129101f62bb8ffe80ab1394353403ba082025401f805523223c6c0438d1501b203940538f5d00fa00ea06cd04100aa464404a80871a2a00fc75e817d007604bc1aa891a810f410402a9191012a00fc84f8ebd06aa021c48d812f0077025401f904100aa464401d8d15213e3af41aa8077932207b4517403b812a00fc820805523223c6c01d8f5d01ca3f6a01dd04100aa464408b8095007e0c0401d81e9038a0d547248e8d137a264448d90a3079204dc823878f14561c2439d859101b2070a01dc095007e410402a91911e360cfc75e80771b760c640a582b1244a00ea03bd3af1dee0ac403b80e081cb038c16d81c51c9236bc746407d825e456202ac095007e042486b83792082025401f81211156049409783bf025a06a402a825d2291015602a824d04b233b202ac3bf025a03ec1b783791e6233dc7438e3901ca015403e81df2146429c49387251e6504b6754825919b5048678d82591a290426129909f1fb502561d990410521024e5b0862716b900fe01f806385f60eda01fc09500c64ea4049833f2312464477b9183059e283c1b88fdb123200fc8088d15131a26dc84f834f22ca382a049c09500c64ea40499183059e0422049c09500c64ea48c88121012643a41678ee1021104869d48fd8821328341b68a0e8127025411f8243018e034c816861109ba0ef45d6403f807e3d1c1018f5d230605dc8344063812a018c049409585de23bc084831881270254096826704be3de40ae8f6d0d223dc4210812110be024c5858fda825b4ea4776826d1e1209bc7858eed21d20b546d586911e061a541b78a76812b343412f8cec80c7018c135826504e23bb496282ef1e1218448a480948243048469182651df5048677d825f1c763d9a08cd0410765044e0028b3706da0dbc57a80131479044646b926a821f1944805410d8ac611d2085c1450282043c289410783761d1494241018202041c1b684fa820f004c080836f113504060028b3b0b122d4a06fc1eb0b5503462cb8581104248e43e881e90569032e34282fd1fee002a028c0510f4103061b68942815f08bc104822880cb1afc03240ab803e4f32051c5630b49027e3658d82813314842938e6a812b357c6758443085233a2049c0f510bd023e79485231c6d021e0b081e9219a059a041c1d3039e042c9d040678a7e14ec27889cc809f013c697405d804e0aaa029c63726bd014638a805c80670c344d5401d803a284c1848a48804345640e9401d861a34d200dc985081625b2007d30f03a5003635f83ac800b003c00e8095001a1b4c007801d000a41fc2b8832b0026033406580c3003611fc18f84dd00e6094401091130131008600d9135050d003600780cd000a1d4c19580130196030c9329364800b00740028095001d001600e800f019a032c017800d000a00cc88984170132003c00e80050186032c00d8073010e05940104033910a0dcc42e4005801e00bc00286d30472020c029400580ce0014007801b0c7e2b949a14005801e0334017841f00ce0014061800d110a233446f88ed11d2230c032839d0b12151c26e80330816134c64180508107171c31d874080cf014c31f879080a7003c00688f0806723b457288b2803b452c00e924f001e007488980cd0196030c0068689006604ec18f8613051a07f426e84d300a619d441e8b2706ee0e5a029cf75078e3b4a019c00f003a444c061802b003618fc931819903fa0784572808f170605044d68033021a1514144805311f20b0c0d186c311c6034441c4053916616dc33188fa8043030c06680cb24ca219c18d8020806700140618083010a07dc41a8df5000206dc6f1401d801e003441d837506f22214009885c802307b4970400fa296019c36a8011001e1b7c2ae8150801f019c00e86d50066003c00886390126157417580a300a648cc09681971125019e00e924f003a019c2f880670126007400891b3001e027c05580af05e20c7c0f9913d0bda17e49c940af8066007403380930d9e1b7c2af8ca7001d02ae04f801d00ce1b3c3238364813f00cc00882ae80cf02ac0498033003a003c00886cf0dba019c04f82f1063e452493d80c9083a031204fc0930d9e00440558033003a003c0339389245e24ec2f785d105a9019e2f382af1276019c178831f076a20940f9853106660b942f6879e80cf101c16a82cf013e0bdc1da83330536019c8ab40ab80660044157836281531524522406787ea0ff403340a38daa0cd49cc86390145003e00e924f001e0cd4019801d00221b3c051c2af1fbe0d9414d82950769003e00e924f001d0266345931680a748cc19983370d76135c2ae90e909fe014a045c1b51cf6)) (q (ReplayFast.packedGroup 6 0x69a0c2c1c301e60494710801300a6030c4929231030a00ec0cd8a4a8387014c0098a5881e703cc0dec1e90026014c0618925028b01240c5812f028a29620cec1ed1325051600981ed133903ce009805314620514009805301862494092835501e605b60c28350828b0514009805301862494918812502da03cc009805301862494918816d157216a442c852314721544522416d945a28bc2a38a2a828b004c02980c320222492061c05300260dc451840a980264f62034c0690152344421e8f8e8153108c2138d1480d33e0c68784311ef90126009804901f201a2024c69d2022004c0248069985601ca024c04900d202a42ae80c306520d2a061d041195a1b3406480c321c6080c083806707b60cc47f840a98a62051407a9231002600140b6819d0226014c054803a833b001482083b30026055a0cbc05100a629120b6c0f5031a051607a8187069a061c002801321d241041d99165024a35fc029899c824b41040028013035501261a882bd208200140098049024a061c03986df205a032429886b3065e0fbc0d4841d03a2068a060c16d239d02fe85580a703f20304009814518b2315c9458309120a24b42b789290d9206f426980be828b05146f98309110d05ee0aa84231fb502261d9808882af06ac8e1414f8d7632c2081d073020504fe00c85a9032e082209cc55107ad04d667c93910257102c3178448824f13840f74111a06e0214248404f809e44d2042c1c309a901de187851280330b0c11386cd0ab2389c3b5817b003202140a884e90ab21b3403b853c816308cc31e827e80ef156433286cd1c4e4914913401989d2156400c83110ab201dc00c83d91a92049c09a84e90eda1b34209853d016215cc445876a816313a436685590a7a089c03b801907b235242098537082a4844871876b08a20b4a044c1ab04450066274876d010a1b342ac801909d2089c366855901121daa03bc4e9044e1b342ac876b00ee02260bd853e80ef156427480850d9a01dc92c876d003300649b0408196ae2c7203bc3190ab20dfc0298085044e049c09a84e90eda1b342ac80050ed602043208a61136e1be403990190876055c29f80c3018e2c2c93985370222222c9089191029e287c03b80b11b363b52040c4e90d9a156429e82270c8202042748559062102062ca8559044e014c04284e90eda298420886410ed604e49458135000a13041e9860d0322067444881e904ba050c40383b50952464404084d30f1a3d6c6dc8ef5057e103a042c0850ab21b3490940858ed6156436682c31c4e1054274812b027e124c042808921c614f2113d24f0ab21dac1fa84e90d9a4d82111d1c3010100de0188035006d08860ca86ad024100de2eb803680c3160c9934037806e0a946b1865b097e018210fc54b0d5908767d98fbb0ad63a3a0edc12103b5086e08381ee84332c2c05b84dc842f0db458c421586da2c8a106c1f70a29082e7ae884f1f4108260fb81ee8407158c2d341b18ac606c20d1c57b0345076e2be81a2836f15fc0d141a588ba068a0cbc465034504860d281a2820f13c40d1404f803e013a02ac58300a900ee009803a815f081c05740db81b6041a01fc0a7024100be002803e803300bc00c4087800a021a08bc36d022d058e12593e281a31b8c06841118222076a057c231015d041e0b18106810f029c0434099800a4ed2046c08d0eb100e610180391b520acc6d84039832e00e2047c1b70132023c73040998bea02620dbc1b71cc2148c7e8408f811e148c2fb8fce840b1fdc23d882b251e14ca101cedf1b3a0adc7744019806a0062100d007034507f6052883f013a04f20fbc4eb034504561f8811483df15e40d14137a562068a096cabb026e04b20f0cb1f0026296a0efc6c3073a206a08ac3f9022905660ac88d2823f29cc08f8a9e83bb3d5c1e38eb683a30ecc0be87f705be22d42cb8898839749f413441c386be12d447e41ab80a64642090c1211289045e0298371022d00562eb8031054a070c00a81aa8393025458b41c386721e5a014c02919f106e66348c910bf6320a0dbc5210f5105f602881b500bf05f402f415582aa0ef41df8eae836b06dc00981b5160906de0298a46836b00141b68b4082fb093c336410582fa041202bc17d00ad06ce0be8226834f05f437d414d82fa34ca072c17d0e7d03860be87de81830304184830d143d02562698d3080a70dbc029807b800a2d82029c00506e6014c0d3809480a70254002805300f615445a9407b800a2cea029c14d0202001459d83730c6e01ec02980051665014e31b8249000a133c33483e901ca0c340708053167a485440140e5800a15740d940e18cd20394070414d82020dcc31b8005041a2b4c269855100f62b44070866907d20396401880b01ca1f741e292e080f701ec002814d034f48c456c414d800a2d4c0028b3b034e2d6203dc00500f6053456c407b8492001403d855d15b206ce01d835080f7493c0028b45000a2cec0d9840b00f506ce0028b5c80f700145a9800509a61c0433e807a835b3c1c1a38e1a834f134c31b855104e901fe10c807e834700145a581a306de29420d1c013161e00148e84197856e0afc76f418181f6218a0bec17d03022234009836f10c906061b6817d800a2272053c371014d01ee5b08b4516a601ec5af417b87a60c3a0bbc0a5027a20fa038d11900e2) (ReplayFast.packedGroup 6 0x2bc02b408b87823db203ec435085216d41d480490062007c02e81130aaa02240a4807c811300d4016801f015101f60ec807d01120f04702408983b2036c1e08db080fb39446b78dd1182211dc0f8405780ae0f04721405780ae0f04789405783b20b9c1ae80571b86385440f84cb0209015e1ae82e703b2128402b80e5020a424c2058dcd02c6381a03bc42900ba3abc7128ea70166092c74c405d8a92152c08940399ece0f047644037806e3e3c7cc84211f0500de01b8f8d08463e0201bc43508523df200ac015030a03e403d804900a6036200ac18501f201ec00580ed009202c40648035006200f403692450f624e840078419093606a400a8036803b002c0c280f901620324063803506fe40b436f84170b521ad436781750f6200f4992822900f9002e0c280f701f20124063800b041a0074055806d00f600e40cc902d048a39d406c4039806a007c0168031030a002c106801d003203242d481370352224402480ab00da08240fb8513018e00e446988db013e1dea01cc031005a007c320848520490076005820d026200640c280f90162059400280350192105c09a81f70a2603b407b80c70b522c2c1008209003a01dc09f840700ba022423d8039115d022602891c31b4e2a9203cc17d116a1fdc0478898803b18fc8c688da801706140058079003a04c40b2863f2731007603c818501da03e400592e9009202ac036807b0392014c00e930680fb031c89e811b02ae02f203cc18501da03e400592e9019202c400c8035082e14540e98787002a01ec01bc079099a134c4ed401588a6176c214808a8017007c0168031019200d40c280f9006e448c0768497021a206405880192532105c07b80c7011a022428a81d305aa005403e8d630016182c93c407da27a01f401a80c9082e061407680b1040e043c9a38f2f0c8204cc036805102ce35fc486408d803e00b4018881901924a64063902d0dbe1a3400586cf011a081c0e84089806e143c00f802d0062032401a818501f2448c0768497021a2064063808911220a940c986010015022601b850f030a03e400f802d0062032401a912301da125c08688190162006494c80490111039e0538087128a134c3254089806206c407c80ed0dae073c35e80ab066a01b404440378192061407c80b100324a6407680490062144c24d8037227a06c40e7810b00da039c044403781ee03b416a802d003e062c01b8027029e081c2064193806200b400f88190e8505460c88150831700d400f802d1122031c01891cf04524f1c152805c830b02c40b8c1910289036653084d301b1057e16f8551105502c6058810281df165c07940b181fa03d401a80c90162006420b80c5003e04d40ad863f080603bc19784970b52001407a80fb01922c2c39880350062007c6b18881021a08340fb81c5034505761b68b3c816303f407a80fb019200d401e879b018a02c420c403d8c7e00f209ac6cb0c7a11ba084c17b03b902f61d982df032d02be42f80c700961c8412286390f3502a639c817080f701ec061814502060f642af80e3003202bc1b68013161202a459140af820601ec0a28005018600642af83d9168a038c0548b5c80ef07dc03b820c8153102c0a58fc680f713f4080807b00a6004c1b68a29002601ec1b68005028a13f40298b290152491492c863d0a8a2c2458b84e3015e07841f6863102a63ee492e85a1117a0ffc0788b26815f493c054c01300f60db4594814500a62c8c31780a903c21dc431f8b090a92102c0ae813481530014009807b06da2ca4591862f07da199c2e085750c9e02f43f18ae10ce619d44018b271ff61a7c53a83c3231e0a7c95989030baa10e405781b880f7004c0028ad9002604240c284e300f60e7427e80050a9202a408080f302a6493c5ac415387da199c0a940a9830a13f403d8101015218fc0c285490a3a01ec002815f16b902a627e81010a9200145ae8b5907da02a20c2c00502062d1403d839d0d8213f40a28005057a15743b881010c5203cc5ac85510cce322c41b416d800a085c5aa415f881604d4317815d9f960f9c1e885e8815f0ecc05782e88297152c0794145802600fa0a0c15d057a06640a0412f84b6057a095c4d31e6d049601a811991220a6c1c5403b8192034c25b803a8207004c08440f38026026604c8b1681c700645578ccc8187004c00287fe815333e43df87a50fce15d40d7812a812f0fb401440418206028c090838d0d7606da01ec22d234500ee4758208805f25cc26a401d89a60e62009c0050026014c52c802f03d200740098053014e24942ae80190092064c01d812f0aa20672017c0530026007400c802f0aa22902017c0530026007405389250aba298482083b3024a00ec75e923b0d9a134c04b8f98803b046402980130186249401e801d005e05b400980530186249401e80492752462407981250316334c09780a91c42034c16b907305de0bf40a58ebf1d5a3b0c0ea8e7301c612c424f81a71d7201048988eb6803b004c02980c3124a00f49d480f3024a02a4063907305de40440fd8ebf1d5a388429182cf003903ce0f4801300a6051201ec1bd0386004c09280c300a62494918810101e638d40c290751b9e38840298925146228cc5258a4106b6151c2718e49031232e401e819b0f8a14aa0cdc3950b3616640d983c903ca1e4c17087dd2706))) (q (q (ReplayFast.packedGroup 6 0xb4922807b006a2994854845f001500d60068017006a00b400981c9053a2cba01ac3e9099a044a00bc0130046005a018c1c906da2cc2011c0f309a62ca41b68b60802f005c000800d020207a403d911b0966030c07992e10fb21e0494f81270a01005e011800d800a000405b8031002e006400680131caa00d4106818f014609dc02083550a42216201ace5502622ae2018c005002e491400c80130082102c5ae40178032004c00b80050296010200bc00d248a038c0008629005a004c6428c87000a02dc7c78049002e01ec88d84b300763f347e1856516b22d8456c839d077a4c2200bc00d248a038c0028001016e3e3c0538019093a2ae472a8131031e083413c8277014600e2000d245002e038c00c8031000a0514009931b0b5201ec01a8fcd000203bc60681f509a60572000c1f7026e0824836886d000207ea01ac0e3003210b402b8041006a04ec0c1820d01de06b200bc031000a00b49228013002e4c6c03d931b00b20f9c029841907b60f7c248830b03921a14097836d0eae2cca02cd31b00b2014c80e841907b612441b681c880b3014c80e841907b60f7c185868501263efa029c6cd0a7e14ec1018106802f4c6c00b40499cb60d5c1ac8f8f00c63ca200bc049002649140028031083a005c02b8e5b028e00b4002804900f600c4029405788160102029cb610202134c0898b3d012e2d32024c031000a0034314802d248a004c0da816d01860fb498d810100f633e43df87bd0fce00d41ce836d044a199c5ad4035962e134c5904031800a004c0a580410032008e07985510185007659f836d1605005600a8b42802f00d420c801c801b003472a931b001a39541bf924502b6107407a92a302e90036011800d0dbe1acc0cc837f005a491400b815b09aa3c5489580fd2636050c028817701a612e43b6879b048e074200bc6df0046066435a800d002e1acc1bf802d248a03d40c185150092017401880a301de3e843b98fe880631b7c359819906fe00b4922805100f6014c0188533116a11ec3168fce80a740dc8e481ee80a344ac26e84b303dd01261bf81990087004c020cb4506da2c22011c1990dbe1ad400680170d660dfc01692450026462c1c6838b0d0a065414b8ff705360a0407a930f00d6060c0fd87610a2a01040d081c702420404371803d06be12d473e807b0392077c3e680230256300a011c0ef004500f6080837f005a49140be803d099204f41f380490776010a024c1b5043e30a2021c6e3113203bc6068789180900f60ba8d2907fd005e1d98b0b016e21ac50491cf002e07ea006c6df0d62066401e800d07662c2c05b886b0f5607ea006c03d0dbe1ad40cc9245001a0e2c7fb827d08b6060201ec6df0d6206649228091019609f2006c19906fe4914006845b01f61e6487785a9083a007a006c0131382051436f86b10d6606640f4802d248a0a0c13e80f50306050480485150cae0404032833b170620843ee800d006200f4813807a801b2e0c4e0853302fe22d4316800c807b040436f86b10cae0dfc018805100f613742598c030b7a00dc019403986aa3f347948e5b1eda38540f382e701d6041201bcd1f085e084a019cf8f1f163e547a186451a3d00c6018844108523e4a018cfa308563e3a016c63f1c321b7a00fc3b300f1007601a801f005a00cc4488001003a1e6c01e803111a600dc17a80b710d6084201bd0410002007c01e8073011207ec0a84033803a1e6c000801f007a01cc1d9807b0066110c21481ab1a2100ce1d980532322016200ec001003e03140ba807304f200f413b801d0e660ecc01b817f02be0ef47b3401d818a05d403d827704f20124342800b003a33f47df8fad1e4617ec5ad836d1641007634284291ec63ec434a81bf0aa21caa00ac36d160d002e3428421086a04bc7e84001800a061407c807b030a03b400a800b00b6012400e8043007200cc0008057085216d402e81791ade2c5c08981d709164a1200ec0b1030a0054005805b006a007c00e80c9083218f40c6807480b700c40c2801f009205245858088808700cc0c28035003e002c01c80570b6a0174214843500861ec401e847100e9010e7288e0d03ae036a019c039030a03e40198b0b006d00ce01c80570062061400a8035003e00b4448801d001603b407b804901ae032406381ff0f6230442ec88d3007a18e423b8075015e058439982110d120a6c01381490086016c6e180331e01010e7038f5d1b66390c0dd8043074e1cb4744405b8942016c6e48d9f1b4a35d42fd81d70299016e0198f0b1db237ec2fd8695140500ce15f8711025a092c01984d3023e380a02bc01d0016061407680f70162015c5858ebc80af07fc01a843508523b147578d930f6230442ec803d08ee3a64057871104963a9a01cc0310162061400a8035003e007400580f7009207fc1d48089029200e402b843508523b147128ded0f6205a401e80af00ed015e005818501da03dc05880d71d9e3ac47148d9900b6108425082dd03c63b240708c110e1a11dc06e8e9a807300c4005801f030a012400a83a9016200d401680890292046400e80ed01ee01f404684d3162e044c01c8161023a02fc7034039830a03dc07680310162005401a801f0752022400580490292007403e808b0842035c01c87b1007a015a046c0f701da022c21080d701be07ac036803900af) (ReplayFast.packedGroup 5 0x18f4000818903e61c7422d90ef0501003631e80010a8a20fc83283e70f36442c2268d2919f602743c58761032a06943dc8bf08017004436581030c7a03cc0008545002601ec0b7800d014a00ac0ca801b0aba02148958407062a01bc0bb88eb09b6002c11586ad03a62cd40f492e100aa1f62006c07b02de0044081863d0002004c022800d0aba43040418282801b01ec0b78045002601940808011020618f4572800901e600042a28085002a003406a84b900060eac01386b71706014419d9097002e03bc3188c04802f033c84b80ef06122aaa00ac013000215145948bf1186e2b3c1f6866f00fd00460798013002e00b4080801d0102030c1f6801f00021514009801519f21e043ec8011141500760798009005a04040008545003a00943528153018500760098001007e157400e802f0c0e07b41b689c2805f030c000854500264b843ec8781015a475a016c0010abe0512012c1010002151402380c2803f0004009855d010d002600992ed020618f4079802509a601ec1ce801f15ca004c004810301e60094269839d002622f4000801f00f600ac0b7854500262f4459c8221000e1574584400795ca000400990c123be001c1e78257003204441d5402b814a36fc86088fe804b0e740098b28803f004c26a809500f5006e86080068013270455f85cf04c60024006c0f90505001e3b181fc8003040c0028001001a086403d4001801a01ec922801b0002407c00f40018036003403d84d506fe1b3400c8001005a49140158025019212cc25b813d04364c8429c816b25fe001c0d8802f00d209e4084402f82be05fc10e40078d7603040448006804b003403d8001004a13747ed817b02aa03e40ee8431033d00ae25a90a9005d007e3668067204e14ea00dc00d00f6006c07c9027001a01ec00092451e2a007c0aa8fdb0086149429084f91c55006e0008191003e0004006807b248a3c540aa80b50035007e006807b09aa003403d80ff0602491478a802d006a09e425e86df09ba1acc358806f0176033406984b308b6014432a803900d6007c24782cb0a262344102803300be00dc56d820a803f003403d86df0d66014426e84b3019a1ad49228f15005a1264015801f071a04940ca93c712f600f201cd017086d00d600081708047045c4a540178026008a006c013000a008a000c0050001002e0f781db0d6e1aec32a804e800300040699245002e0f9c005868522a61dd401a807a8017005c1f38001157202dc006802d248a002c25984b509aa4dcc01d812f004e00e40bf84231f2900ee26a84b326e6032432a898f041e04f42eb8006807304bc013817f1f49002e00b8001001a)) (q (ReplayFast.packedGroup 4 0x1c1ce800100060024602855d12fd002607985450012157c2ae8101179a0704606400981e625b44c580190cce04044b481390d4a054a001c0010006157c0114003800600042a2810100122d6459d83ed00522d82004c36d000f000c000854500262c7c05389450abe15740808afd16120fb40148b288007000c009821516b9000e07980130006135403d84cd09a600c2001c6cb020618f40008ae50022000c00c855f001202941af8135000e20fc83281150a22072c0109246800f1b2c081863d000600640088009014a0d7c000855f02de430400391df02522ce425c8de50a1a03c405c40098002157c31e800902de43040228765050605cc038875a801300042af801301ce01ea001c01101e6040c000801300161324269800d0006157400480c70136420412b800f10ea1c72004c0010aba18f4009800925461ca412b871d046e21d2004c0010aba132431e849b222e028438e831d05de1c3a001c10301e60024008800b0992134c006801300ca18f457280010a8a158400a8755002e04d400d801d003e0a0c0c3806d039a0654012849101aa113400181a5004e0cec5c1806101a22f2a012c6cb0f6244d49d684db0d06009a00fc45b10ea0c7425d8123009a420200ec63d04fa0a0407b831c803718f411b88310c41005e8728110802b) (q (ReplayFast.packedGroup 2 0x191c00085450abe061c036915715ca05640ca8007099205bc10c912b00a2091c07786ad10b222645a740078002157c0808003020618fc2f883e70bd616fc8c6924f00121514009807b0132134c5f88b2916c230f45f680068013004c020800100260022005c305048d00262ae803e800f0c941534003814e) (ReplayFast.packedGroup 1 0x1408180030c7e493c9cc85f101d2000400587288003040c001863f0bd61ac42f8924f273203a402586b7001214746ae918d0d0a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30478 : (runProg 6 (evenMask 217) (s30478,get4 s30478 0) p30478).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6637 := (m.poolC false [34, 43] [57] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6687 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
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
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h63 h64 h75 h79 h82 h94 h96 h100 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u128 (R u126 (R u124 Z3291 124) 126) 128)
  have u120 := (R u128 (R u126 (R u124 Z3301 124) 126) 128)
  have u112 := (R u128 (R u126 (R u124 Z3302 124) 126) 128)
  have good : Claims4 f s30478 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3826,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z814 1),(R (R Z5046 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1760 u100 100),(R (R Z5799 u112 112) u120 120),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2640,Z7098,Z2640,Z2640⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4286 u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1020 u82 82) u92 92),Z5231,(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨Z1940,Z6615,Z1940,Z1940⟩,⟨Z2863,(R Z7309 u82 82),Z2863,Z2863⟩⟩,⟨⟨Z386,(R (R (R Z4728 u63 63) u120 120) u127 127),Z386,Z386⟩,⟨Z1182,(R Z5383 u112 112),Z1182,Z1182⟩,⟨Z2157,Z6820,Z2157,Z2157⟩,⟨Z3341,(R Z7548 u82 82),Z3341,Z3341⟩⟩,⟨⟨(R u28 Z566 28),Z4894,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1469,(R (R Z5580 u63 63) u127 127),Z1469,Z1469⟩,⟨(R u62 Z2351 62),Z6924,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3589,Z7771,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3876,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z890,(R Z5081 u112 112),Z890,Z890⟩,⟨(R u36 Z1819 36),(R (R Z5840 u112 112) u120 120),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2662,(R Z7193 u75 75),Z2662,Z2662⟩⟩,⟨⟨Z291,Z4384,Z291,Z291⟩,⟨Z1060,(R (R Z5276 u63 63) u127 127),Z1060,Z1060⟩,⟨(R u7 Z1984 7),Z6719,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2938 57),(R Z7410 u82 82),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z466,Z4763,Z466,Z466⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5409 u120 120),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2194,Z6858,Z2194,Z2194⟩,⟨Z3422,Z7604,Z3422,Z3422⟩⟩,⟨⟨Z631,Z4923,Z631,Z631⟩,⟨(R u62 (R u32 Z1516 32) 62),Z5728,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨Z2438,(R Z6957 u82 82),Z2438,Z2438⟩,⟨Z3651,Z7791,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4046 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z966,(R (R Z5156 u63 63) u127 127),Z966,Z966⟩,⟨(R u36 Z1835 36),(R Z5975 u82 82),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R (R Z2715 u100 100) u120 120),(R Z7239 u75 75),(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4564 u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1090,(R Z5300 u120 120),Z1090,Z1090⟩,⟨(R u71 Z2021 71),(R Z6759 u75 75),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7459,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z487,Z4794,Z487,Z487⟩,⟨(R u28 Z1290 28),Z5476,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R Z2240 u75 75),Z6881,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3456,Z7652,Z3456,Z3456⟩⟩,⟨⟨Z677,(R Z4959 u112 112),Z677,Z677⟩,⟨(R u32 Z1614 32),(R (R (R Z5751 u63 63) u120 120) u127 127),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u57 Z2509 57),Z7014,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3713,Z7817,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4176,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z982,(R (R (R Z5191 u63 63) u120 120) u127 127),Z982,Z982⟩,⟨Z1902,(R Z6359 u82 82),Z1902,Z1902⟩,⟨(R u62 Z2777 62),(R Z7277 u75 75),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4656 u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1141 7),(R (R Z5339 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2083,(R Z6793 u82 82),Z2083,Z2083⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7508 u82 82),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z546,Z4862,Z546,Z546⟩,⟨Z1385,(R (R (R Z5507 u63 63) u120 120) u127 127),Z1385,Z1385⟩,⟨(R (R Z2290 u100 100) u112 112),Z6898,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,⟨Z3521,Z7704,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z720 7),(R Z5014 u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1703 65),(R (R (R Z5773 u63 63) u112 112) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2584,Z7064,Z2584,Z2584⟩,⟨Z3775,Z7843,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3830,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z851 65),(R (R Z5053 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,(R (R Z5810 u63 63) u127 127),Z1765,Z1765⟩,⟨Z2645,Z7125,Z2645,Z2645⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4304 u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1038,Z5260,Z1038,Z1038⟩,⟨Z1951,Z6647,Z1951,Z1951⟩,⟨(R Z2874 u120 120),Z7349,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u1 Z398 1),Z4737,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1197 32),(R (R Z5389 u63 63) u127 127),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2162,Z6832,Z2162,Z2162⟩,⟨Z3355,(R Z7562 u82 82),Z3355,Z3355⟩⟩,⟨⟨Z590,(R (R Z4900 u63 63) u127 127),Z590,Z590⟩,⟨Z1487,Z5709,Z1487,Z1487⟩,⟨(R u62 Z2360 62),Z6928,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3611,Z7775,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3881,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z941,(R (R Z5087 u63 63) u127 127),Z941,Z941⟩,⟨(R u36 Z1823 36),(R (R (R Z5846 u63 63) u112 112) u127 127),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2666,(R Z7198 u75 75),Z2666,Z2666⟩⟩,⟨⟨Z295,(R (R Z4418 u63 63) u127 127),Z295,Z295⟩,⟨Z1072,(R Z5282 u120 120),Z1072,Z1072⟩,⟨(R u7 Z1992 7),Z6726,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2945 57),Z7419,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z473,Z4773,Z473,Z473⟩,⟨(R u57 Z1248 57),(R (R (R Z5416 u63 63) u120 120) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2210,Z6864,Z2210,Z2210⟩,⟨Z3428,Z7614,Z3428,Z3428⟩⟩,⟨⟨(R Z646 u79 79),Z4933,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1553,(R Z5734 u112 112),Z1553,Z1553⟩,⟨(R (R (R Z2452 u79 79) u112 112) u127 127),Z6975,(R (R (R Z2452 u79 79) u112 112) u127 127),(R (R (R Z2452 u79 79) u112 112) u127 127)⟩,⟨Z3661,Z7796,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4064,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z970,(R Z5162 u120 120),Z970,Z970⟩,⟨(R u36 Z1839 36),Z6083,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2741,(R Z7261 u75 75),Z2741,Z2741⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4586 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1102,(R (R Z5306 u63 63) u127 127),Z1102,Z1102⟩,⟨Z2030,Z6764,Z2030,Z2030⟩,⟨(R u57 Z3034 57),Z7464,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z491,(R Z4810 u120 120),Z491,Z491⟩,⟨Z1313,(R Z5485 u120 120),Z1313,Z1313⟩,⟨(R u36 Z2244 36),Z6885,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3471,Z7657,Z3471,Z3471⟩⟩,⟨⟨Z683,Z4968,Z683,Z683⟩,⟨(R (R u32 Z1630 32) u64 64),Z5757,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u121 Z2538 121),Z7033,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3719,Z7824,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z178,Z4192,Z178,Z178⟩,⟨Z986,Z5199,Z986,Z986⟩,⟨Z1909,Z6431,Z1909,Z1909⟩,⟨(R u62 Z2786 62),(R Z7285 u75 75),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z343 7),Z4676,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1148 7),Z5368,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2112 121),(R Z6799 u82 82),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u62 Z3182 62),(R Z7515 u82 82),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z550,(R (R Z4867 u63 63) u127 127),Z550,Z550⟩,⟨(R (R Z1391 u75 75) u92 92),(R Z5544 u112 112),(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,⟨Z2304,(R Z6905 u75 75),Z2304,Z2304⟩,⟨Z3528,Z7710,Z3528,Z3528⟩⟩,⟨⟨Z758,(R Z5018 u120 120),Z758,Z758⟩,⟨(R u36 Z1723 36),(R Z5780 u120 120),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R Z2607 u118 118) u122 122),Z7073,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3782,Z7849,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3840,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z859 u82 82),Z5063,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1803,(R Z5819 u112 112),Z1803,Z1803⟩,⟨Z2649,Z7147,Z2649,Z2649⟩⟩,⟨⟨Z267,Z4316,Z267,Z267⟩,⟨Z1047,(R Z5265 u120 120),Z1047,Z1047⟩,⟨(R (R Z1971 u110 110) u118 118),Z6687,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2884,Z7387,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z430 65),Z4745,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1205,(R Z5397 u112 112),Z1205,Z1205⟩,⟨Z2177,Z6849,Z2177,Z2177⟩,⟨Z3375,Z7581,Z3375,Z3375⟩⟩,⟨⟨(R (R Z597 u75 75) u92 92),Z4906,(R (R Z597 u75 75) u92 92),(R (R Z597 u75 75) u92 92)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5713,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u62 Z2367 62),Z6938,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3616,Z7779,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3988,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z945,(R (R Z5101 u63 63) u127 127),Z945,Z945⟩,⟨(R u36 Z1827 36),(R (R Z5856 u63 63) u127 127),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u36 Z2678 36),(R (R Z7204 u75 75) u82 82),(R u36 Z2678 36),(R u36 Z2678 36)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4528 u112 112),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1076,Z5288,Z1076,Z1076⟩,⟨(R u7 Z1997 7),Z6733,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2955 121),Z7440,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z479,Z4780,Z479,Z479⟩,⟨(R u121 Z1271 121),(R Z5461 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2221,Z6868,Z2221,Z2221⟩,⟨Z3445,Z7623,Z3445,Z3445⟩⟩,⟨⟨(R Z651 u79 79),Z4944,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R Z1600 u79 79) u96 96),Z5739,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2461,Z6985,Z2461,Z2461⟩,⟨Z3668,Z7802,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4120 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z974,(R (R Z5171 u63 63) u127 127),Z974,Z974⟩,⟨Z1885,Z6321,Z1885,Z1885⟩,⟨Z2761,(R Z7265 u75 75),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4618 u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5316,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2044,Z6778,Z2044,Z2044⟩,⟨(R u121 Z3058 121),Z7472,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z499,(R Z4852 u112 112),Z499,Z499⟩,⟨(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R (R Z5491 u112 112) u120 120),(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122)⟩,⟨(R u36 Z2253 36),Z6889,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3498,Z7668,Z3498,Z3498⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z4978 u63 63) u127 127),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u1 Z1672 1),Z5762,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2547 121),(R Z7046 u75 75),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3739,Z7829,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4244 u120 120),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u28 Z990 28),Z5204,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1921,Z6517,Z1921,Z1921⟩,⟨(R u62 Z2792 62),Z7295,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4692 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1163 71),Z5373,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2121 121),(R Z6804 u82 82),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z7520 u82 82),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u28 Z554 28),(R Z4883 u112 112),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u32 (R u28 Z1400 28) 32),(R Z5552 u112 112),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2320,(R Z6911 u75 75),Z2320,Z2320⟩,⟨Z3545,Z7723,Z3545,Z3545⟩⟩,⟨⟨Z780,(R (R Z5035 u63 63) u127 127),Z780,Z780⟩,⟨Z1743,(R (R (R Z5787 u63 63) u120 120) u127 127),Z1743,Z1743⟩,⟨(R (R (R Z2612 u82 82) u118 118) u122 122),Z7077,(R (R (R Z2612 u82 82) u118 118) u122 122),(R (R (R Z2612 u82 82) u118 118) u122 122)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z882,Z5067,Z882,Z882⟩,⟨(R Z1814 u100 100),(R (R Z5831 u63 63) u127 127),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2658,Z7164,Z2658,Z2658⟩⟩,⟨⟨Z287,Z4350,Z287,Z287⟩,⟨Z1053,(R Z5270 u112 112),Z1053,Z1053⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z6714 u75 75),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R Z2899 u64 64),(R Z7404 u82 82),(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z452,Z4751,Z452,Z452⟩,⟨(R (R Z1230 u96 96) u120 120),Z5403,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6854,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3386,Z7598,Z3386,Z3386⟩⟩,⟨⟨Z615,Z4915,Z615,Z615⟩,⟨(R u62 Z1509 62),(R Z5722 u120 120),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2406,Z6942,Z2406,Z2406⟩,⟨Z3644,Z7787,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z35,(R Z4024 u112 112),Z35,Z35⟩,⟨Z952,Z5148,Z952,Z952⟩,⟨(R u36 Z1831 36),(R Z5863 u120 120),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u124 Z2694 124),(R Z7223 u75 75),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4544 u120 120),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1081,(R Z5294 u112 112),Z1081,Z1081⟩,⟨(R u71 Z2013 71),(R Z6755 u75 75),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2962 121),Z7454,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z483,Z4790,Z483,Z483⟩,⟨(R u121 Z1279 121),Z5467,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2236,Z6875,Z2236,Z2236⟩,⟨Z3451,Z7634,Z3451,Z3451⟩⟩,⟨⟨Z657,(R Z4949 u120 120),Z657,Z657⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z5744 u120 120),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R Z2477 u64 64),Z7004,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3707,Z7810,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4136,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z978 28),(R (R (R Z5177 u63 63) u112 112) u127 127),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1897,Z6335,Z1897,Z1897⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7273 u75 75),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4640 u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1132 7),(R (R Z5326 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2079 u100 100) u120 120),Z6788,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u128 (R u124 Z3103 124) 128),(R Z7497 u82 82),(R u128 (R u124 Z3103 124) 128),(R u128 (R u124 Z3103 124) 128)⟩⟩,⟨⟨Z515,(R (R Z4858 u63 63) u127 127),Z515,Z515⟩,⟨(R u28 Z1349 28),(R (R Z5498 u63 63) u127 127),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u124 Z2271 124),Z6894,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3505,Z7698,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z713 7),Z5008,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1695 65),(R Z5768 u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2560,Z7060,Z2560,Z2560⟩,⟨Z3759,Z7833,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z194,Z4272,Z194,Z194⟩,⟨Z1015,(R (R Z5221 u63 63) u127 127),Z1015,Z1015⟩,⟨Z1925,Z6527,Z1925,Z1925⟩,⟨(R Z2847 u63 63),Z7301,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4708 u63 63) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1171 71),Z5377,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2128 121),Z6815,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3322,(R Z7536 u82 82),Z3322,Z3322⟩⟩,⟨⟨Z559,(R (R (R Z4888 u63 63) u112 112) u127 127),Z559,Z559⟩,⟨(R u32 (R u28 Z1411 28) 32),(R (R Z5569 u112 112) u120 120),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6919,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3568,Z7728,Z3568,Z3568⟩⟩,⟨⟨(R (R (R Z807 u79 79) u96 96) u112 112),(R (R (R Z5041 u63 63) u112 112) u127 127),(R (R (R Z807 u79 79) u96 96) u112 112),(R (R (R Z807 u79 79) u96 96) u112 112)⟩,⟨Z1756,(R (R Z5795 u63 63) u127 127),Z1756,Z1756⟩,⟨Z2623,(R Z7088 u82 82),Z2623,Z2623⟩,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3827,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z817 1),(R Z5048 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1761 u100 100),(R (R (R Z5801 u63 63) u112 112) u127 127),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2642,Z7103,Z2642,Z2642⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4288 u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1022 u82 82) u92 92),(R Z5232 u120 120),(R (R Z1022 u82 82) u92 92),(R (R Z1022 u82 82) u92 92)⟩,⟨Z1945,Z6635,Z1945,Z1945⟩,⟨Z2864,Z7323,Z2864,Z2864⟩⟩,⟨⟨Z387,Z4733,Z387,Z387⟩,⟨(R u32 Z1193 32),Z5384,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2159,Z6822,Z2159,Z2159⟩,⟨Z3351,(R Z7557 u82 82),Z3351,Z3351⟩⟩,⟨⟨Z583,(R Z4895 u120 120),Z583,Z583⟩,⟨Z1470,(R (R Z5583 u63 63) u127 127),Z1470,Z1470⟩,⟨(R u62 Z2354 62),Z6925,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3596,Z7772,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3877,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z917,Z5082,Z917,Z917⟩,⟨(R u36 Z1820 36),(R (R (R Z5842 u63 63) u112 112) u127 127),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2663,(R Z7194 u75 75),Z2663,Z2663⟩⟩,⟨⟨Z292,Z4392,Z292,Z292⟩,⟨Z1064,Z5277,Z1064,Z1064⟩,⟨(R u7 Z1986 7),Z6720,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2942 57),Z7411,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z467,(R Z4765 u120 120),Z467,Z467⟩,⟨Z1235,(R (R Z5411 u63 63) u127 127),Z1235,Z1235⟩,⟨Z2196,Z6859,Z2196,Z2196⟩,⟨Z3424,Z7608,Z3424,Z3424⟩⟩,⟨⟨Z632,Z4927,Z632,Z632⟩,⟨(R u62 Z1518 62),(R (R Z5731 u63 63) u127 127),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R Z2449 u79 79) u112 112),Z6964,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,⟨Z3653,Z7792,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4048 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z967,Z5157,Z967,Z967⟩,⟨(R u36 Z1836 36),Z5987,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2719,(R Z7244 u75 75),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z318 71),Z4568,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1098,(R (R Z5302 u63 63) u127 127),Z1098,Z1098⟩,⟨(R u71 Z2022 71),(R Z6760 u75 75),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7460,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z488,(R Z4796 u120 120),Z488,Z488⟩,⟨(R u28 Z1291 28),(R Z5478 u120 120),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R Z2241 u75 75),Z6882,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3458,Z7653,Z3458,Z3458⟩⟩,⟨⟨Z678,Z4960,Z678,Z678⟩,⟨(R u32 (R u28 Z1617 28) 32),Z5753,(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨(R u57 Z2512 57),Z7018,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3715,Z7819,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4186 u63 63) u127 127),Z141,Z141⟩,⟨Z983,Z5194,Z983,Z983⟩,⟨Z1903,(R Z6375 u82 82),Z1903,Z1903⟩,⟨(R u62 Z2780 62),(R Z7278 u75 75),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4664 u112 112) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1143 7),Z5363,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2086 57),(R Z6794 u82 82),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7510 u82 82),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z547,Z4863,Z547,Z547⟩,⟨(R (R Z1388 u75 75) u92 92),Z5532,(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨Z2295,Z6899,Z2295,Z2295⟩,⟨Z3524,Z7705,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z722 7),Z5015,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1704 65),Z5775,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2585,Z7066,Z2585,Z2585⟩,⟨Z3776,Z7844,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3831,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z853 65),(R (R (R Z5055 u63 63) u120 120) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1773 36),(R (R Z5813 u63 63) u127 127),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2646,Z7141,Z2646,Z2646⟩⟩,⟨⟨Z247,(R (R Z4310 u63 63) u127 127),Z247,Z247⟩,⟨Z1041,(R Z5261 u112 112),Z1041,Z1041⟩,⟨Z1954,Z6675,Z1954,Z1954⟩,⟨(R (R Z2875 u120 120) u127 127),Z7362,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z418 65),Z4741,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1198,(R Z5390 u112 112),Z1198,Z1198⟩,⟨Z2164,Z6834,Z2164,Z2164⟩,⟨Z3357,(R Z7563 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R (R Z593 u75 75) u92 92),(R (R (R Z4902 u63 63) u120 120) u127 127),(R (R Z593 u75 75) u92 92),(R (R Z593 u75 75) u92 92)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5710 u112 112),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u62 Z2362 62),Z6933,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3613,Z7776,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3976,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z942,Z5092,Z942,Z942⟩,⟨(R u36 Z1824 36),(R (R Z5847 u112 112) u120 120),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2667,(R Z7199 u75 75),Z2667,Z2667⟩⟩,⟨⟨Z296,(R (R Z4420 u63 63) u127 127),Z296,Z296⟩,⟨Z1073,(R (R Z5284 u63 63) u127 127),Z1073,Z1073⟩,⟨(R u7 Z1993 7),Z6730,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2946 57),Z7433,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z476,Z4774,Z476,Z476⟩,⟨(R u121 Z1265 121),Z5454,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2212,Z6865,Z2212,Z2212⟩,⟨Z3430,Z7615,Z3430,Z3430⟩⟩,⟨⟨(R Z647 u79 79),(R Z4934 u120 120),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u32 Z1554 32),(R (R Z5735 u112 112) u120 120),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R Z2453 u79 79) u127 127),Z6978,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3663,Z7798,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4068,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z971,(R (R Z5164 u63 63) u127 127),Z971,Z971⟩,⟨(R u36 Z1844 36),Z6111,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨Z2744,(R Z7262 u75 75),Z2744,Z2744⟩⟩,⟨⟨(R u71 Z325 71),(R Z4596 u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1105,(R Z5307 u120 120),Z1105,Z1105⟩,⟨(R u36 Z2031 36),(R Z6765 u82 82),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u124 (R u121 Z3046 121) 124),Z7466,(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩⟩,⟨⟨Z492,(R (R Z4812 u63 63) u127 127),Z492,Z492⟩,⟨(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),(R (R Z5487 u63 63) u127 127),(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122)⟩,⟨(R u36 Z2247 36),Z6886,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3489,Z7658,Z3489,Z3489⟩⟩,⟨⟨Z689,Z4969,Z689,Z689⟩,⟨Z1659,(R Z5758 u120 120),Z1659,Z1659⟩,⟨(R u121 Z2541 121),(R Z7038 u75 75),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3722,Z7825,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z181,Z4200,Z181,Z181⟩,⟨(R u28 Z987 28),Z5200,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1914,Z6457,Z1914,Z1914⟩,⟨(R u62 Z2787 62),(R Z7288 u75 75),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z344 7),Z4680,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1149 7),Z5369,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2115 121),(R Z6801 u82 82),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 Z3191 62),(R Z7517 u82 82),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z551,(R Z4869 u112 112),Z551,Z551⟩,⟨(R (R Z1392 u75 75) u92 92),Z5545,(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨Z2310,(R Z6906 u75 75),Z2310,Z2310⟩,⟨Z3530,Z7713,Z3530,Z3530⟩⟩,⟨⟨(R u32 Z770 32),(R (R Z5020 u63 63) u127 127),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u36 Z1724 36),(R (R Z5782 u63 63) u127 127),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R (R (R Z2608 u82 82) u118 118) u122 122),Z7074,(R (R (R Z2608 u82 82) u118 118) u122 122),(R (R (R Z2608 u82 82) u118 118) u122 122)⟩,⟨Z3783,Z7852,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3854,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z875,Z5064,Z875,Z875⟩,⟨Z1805,(R (R Z5820 u112 112) u120 120),Z1805,Z1805⟩,⟨Z2652,Z7150,Z2652,Z2652⟩⟩,⟨⟨Z268,Z4330,Z268,Z268⟩,⟨Z1049,(R (R Z5267 u63 63) u127 127),Z1049,Z1049⟩,⟨(R Z1972 u110 110),Z6689,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2885,Z7396,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z431 65),Z4747,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1209,(R Z5398 u112 112),Z1209,Z1209⟩,⟨(R (R Z2183 u110 110) u122 122),Z6851,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3382,Z7584,Z3382,Z3382⟩⟩,⟨⟨(R Z598 u92 92),Z4911,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R Z1499 u125 125),(R Z5714 u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u62 Z2368 62),Z6939,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3618,Z7780,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4008,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z947,(R (R Z5114 u63 63) u127 127),Z947,Z947⟩,⟨(R u36 Z1828 36),(R Z5857 u120 120),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2679,(R (R Z7213 u75 75) u82 82),Z2679,Z2679⟩⟩,⟨⟨(R u7 Z306 7),Z4532,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1077,(R (R Z5291 u63 63) u127 127),Z1077,Z1077⟩,⟨(R u71 Z2007 71),(R Z6748 u75 75),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2956 121),Z7441,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z480,(R Z4781 u120 120),Z480,Z480⟩,⟨(R u121 Z1274 121),(R (R Z5463 u63 63) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2223,Z6869,Z2223,Z2223⟩,⟨Z3446,Z7629,Z3446,Z3446⟩⟩,⟨⟨Z652,(R Z4945 u112 112),Z652,Z652⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),(R Z5740 u120 120),(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨Z2463,Z6988,Z2463,Z2463⟩,⟨Z3670,Z7804,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4124,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u28 Z975 28),(R Z5172 u112 112),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1893,Z6323,Z1893,Z1893⟩,⟨Z2764,(R Z7266 u75 75),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4619 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),Z5317,(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨(R u36 Z2047 36),Z6784,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z3059 121),Z7482,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z500,Z4853,Z500,Z500⟩,⟨Z1341,(R (R (R Z5493 u63 63) u112 112) u127 127),Z1341,Z1341⟩,⟨Z2255,Z6890,Z2255,Z2255⟩,⟨Z3500,Z7672,Z3500,Z3500⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5002,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u65 Z1689 65),Z5763,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2548 121),Z7055,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3756,Z7830,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4250 u63 63) u127 127),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1002,(R Z5205 u120 120),Z1002,Z1002⟩,⟨Z1922,Z6519,Z1922,Z1922⟩,⟨Z2825,Z7298,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z364 71),(R Z4700 u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1165 71),Z5374,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2123 121),Z6807,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3318,(R Z7531 u82 82),Z3318,Z3318⟩⟩,⟨⟨Z555,(R Z4884 u112 112),Z555,Z555⟩,⟨(R u32 (R u28 Z1405 28) 32),(R (R Z5558 u63 63) u127 127),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2334,(R Z6912 u75 75),Z2334,Z2334⟩,⟨Z3546,Z7724,Z3546,Z3546⟩⟩,⟨⟨Z795,(R Z5036 u112 112),Z795,Z795⟩,⟨Z1744,(R Z5789 u112 112),Z1744,Z1744⟩,⟨Z2613,Z7078,Z2613,Z2613⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3873,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z883,Z5069,Z883,Z883⟩,⟨(R Z1815 u100 100),(R (R Z5834 u63 63) u127 127),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2659,Z7167,Z2659,Z2659⟩⟩,⟨⟨Z288,(R (R Z4366 u63 63) u127 127),Z288,Z288⟩,⟨Z1054,Z5271,Z1054,Z1054⟩,⟨(R (R Z1976 u110 110) u118 118),Z6715,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R Z2900 u64 64),(R Z7407 u82 82),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z453,Z4753,Z453,Z453⟩,⟨(R Z1231 u120 120),Z5404,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6855,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3388,Z7601,Z3388,Z3388⟩⟩,⟨⟨Z620,(R Z4918 u120 120),Z620,Z620⟩,⟨(R u62 Z1510 62),(R (R Z5724 u63 63) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2408,(R Z6950 u82 82),Z2408,Z2408⟩,⟨Z3645,Z7788,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4028,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z954,Z5149,Z954,Z954⟩,⟨(R u36 Z1832 36),(R (R Z5865 u63 63) u127 127),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2696,(R Z7224 u75 75),Z2696,Z2696⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4550 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1082,(R (R Z5295 u112 112) u120 120),Z1082,Z1082⟩,⟨(R u71 Z2016 71),(R Z6756 u75 75),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2963 121),Z7456,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z484,Z4791,Z484,Z484⟩,⟨(R u121 Z1280 121),(R (R Z5472 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2237 u75 75),Z6876,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3452,Z7636,Z3452,Z3452⟩⟩,⟨⟨Z663,(R (R Z4951 u63 63) u127 127),Z663,Z663⟩,⟨(R u32 (R u28 Z1607 28) 32),(R (R Z5746 u63 63) u127 127),(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,⟨(R Z2478 u64 64),Z7005,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3708,Z7812,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4156,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z979 28),(R (R Z5182 u63 63) u127 127),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1898,Z6337,Z1898,Z1898⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7274 u75 75),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4646 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1135 7),Z5330,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2080 u112 112) u120 120),Z6789,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u124 Z3105 124),(R Z7499 u82 82),(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨Z517,Z4859,Z517,Z517⟩,⟨(R u28 Z1350 28),(R Z5500 u120 120),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2272,Z6895,Z2272,Z2272⟩,⟨Z3506,Z7700,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z714 7),(R Z5009 u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1698 65),(R Z5769 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,Z7061,Z2576,Z2576⟩,⟨Z3760,Z7834,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4276,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1017 u82 82) u92 92),Z5225,(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,⟨Z1928,Z6581,Z1928,Z1928⟩,⟨Z2848,Z7302,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z368 71),(R Z4712 u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1172 71),(R Z5379 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2131,Z6816,Z2131,Z2131⟩,⟨Z3325,(R Z7542 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u28 Z560 28),Z4890,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R u28 Z1418 28) u60 60),(R (R (R Z5571 u63 63) u112 112) u127 127),(R (R u28 Z1418 28) u60 60),(R (R u28 Z1418 28) u60 60)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6920,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3569,Z7729,Z3569,Z3569⟩⟩,⟨⟨(R (R (R Z808 u79 79) u96 96) u112 112),Z5042,(R (R (R Z808 u79 79) u96 96) u112 112),(R (R (R Z808 u79 79) u96 96) u112 112)⟩,⟨Z1757,(R Z5796 u112 112),Z1757,Z1757⟩,⟨Z2632,(R Z7091 u82 82),Z2632,Z2632⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3828,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z823 1),(R (R Z5050 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1762 u100 100),(R (R Z5806 u63 63) u127 127),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2643,Z7121,Z2643,Z2643⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4292,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1023,(R (R Z5234 u63 63) u127 127),Z1023,Z1023⟩,⟨Z1949,Z6637,Z1949,Z1949⟩,⟨(R (R Z2872 u120 120) u127 127),Z7325,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z389 1),Z4734,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1194,Z5385,Z1194,Z1194⟩,⟨Z2160,Z6826,Z2160,Z2160⟩,⟨Z3352,(R Z7558 u82 82),Z3352,Z3352⟩⟩,⟨⟨Z585,(R (R Z4897 u63 63) u127 127),Z585,Z585⟩,⟨Z1484,(R (R (R Z5585 u63 63) u120 120) u127 127),Z1484,Z1484⟩,⟨(R u62 Z2356 62),Z6926,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3609,Z7773,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3878,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z938,Z5083,Z938,Z938⟩,⟨(R u36 Z1821 36),(R Z5843 u112 112),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2664,(R Z7195 u75 75),Z2664,Z2664⟩⟩,⟨⟨Z293,Z4400,Z293,Z293⟩,⟨Z1067,(R Z5278 u112 112),Z1067,Z1067⟩,⟨(R u7 Z1987 7),Z6723,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2943 57),Z7414,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z469,(R (R Z4767 u63 63) u127 127),Z469,Z469⟩,⟨(R u57 Z1239 57),(R Z5412 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2198,Z6861,Z2198,Z2198⟩,⟨Z3425,Z7612,Z3425,Z3425⟩⟩,⟨⟨Z635,Z4931,Z635,Z635⟩,⟨(R u62 Z1519 62),(R Z5732 u112 112),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R (R Z2450 u79 79) u112 112) u127 127),Z6967,(R (R (R Z2450 u79 79) u112 112) u127 127),(R (R (R Z2450 u79 79) u112 112) u127 127)⟩,⟨Z3656,Z7793,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4056,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z968,(R Z5158 u112 112),Z968,Z968⟩,⟨(R u36 Z1837 36),Z5999,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2735,(R Z7257 u75 75),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z319 71),Z4572,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1100,Z5303,Z1100,Z1100⟩,⟨(R u71 Z2023 71),(R Z6761 u75 75),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3032 57),Z7461,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z489,(R (R Z4798 u63 63) u127 127),Z489,Z489⟩,⟨(R u28 Z1299 28),(R (R Z5480 u63 63) u127 127),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2242,Z6883,Z2242,Z2242⟩,⟨Z3469,Z7655,Z3469,Z3469⟩⟩,⟨⟨Z679,Z4962,Z679,Z679⟩,⟨(R u32 (R u28 Z1618 28) 32),(R Z5754 u112 112),(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,⟨(R u57 Z2518 57),Z7028,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3716,Z7822,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z4187 u63 63) u127 127),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u28 Z984 28),Z5197,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1905,(R Z6383 u82 82),Z1905,Z1905⟩,⟨(R u62 Z2781 62),(R Z7283 u75 75),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4670 u63 63) u112 112) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1145 7),Z5365,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2089 57),(R Z6795 u82 82),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7513 u82 82),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z548,Z4864,Z548,Z548⟩,⟨(R Z1389 u92 92),(R (R Z5541 u63 63) u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2297,Z6900,Z2297,Z2297⟩,⟨Z3525,Z7707,Z3525,Z3525⟩⟩,⟨⟨(R u7 Z723 7),Z5016,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1706,(R (R Z5778 u63 63) u127 127),Z1706,Z1706⟩,⟨Z2586,Z7069,Z2586,Z2586⟩,⟨Z3778,Z7846,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3833,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z854 65),Z5057,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1791,(R (R (R Z5815 u63 63) u120 120) u127 127),Z1791,Z1791⟩,⟨Z2647,Z7145,Z2647,Z2647⟩⟩,⟨⟨Z262,(R (R Z4311 u63 63) u127 127),Z262,Z262⟩,⟨Z1044,Z5262,Z1044,Z1044⟩,⟨Z1957,Z6677,Z1957,Z1957⟩,⟨(R (R Z2876 u120 120) u127 127),Z7366,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z421 65),Z4742,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 Z1200 32),Z5393,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2166,Z6835,Z2166,Z2166⟩,⟨Z3372,Z7571,Z3372,Z3372⟩⟩,⟨⟨(R (R Z595 u75 75) u92 92),Z4904,(R (R Z595 u75 75) u92 92),(R (R Z595 u75 75) u92 92)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5711,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u62 Z2364 62),Z6934,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3614,Z7777,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3979,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z943,Z5093,Z943,Z943⟩,⟨(R u36 Z1825 36),(R (R (R Z5849 u63 63) u112 112) u127 127),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u36 Z2669 36),(R Z7200 u75 75),(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨Z298,Z4516,Z298,Z298⟩,⟨Z1074,(R Z5285 u112 112),Z1074,Z1074⟩,⟨(R u7 Z1995 7),(R Z6731 u75 75),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2947 57),Z7435,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z477,(R Z4777 u112 112),Z477,Z477⟩,⟨(R u121 Z1268 121),(R Z5457 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2217,Z6866,Z2217,Z2217⟩,⟨Z3441,Z7617,Z3441,Z3441⟩⟩,⟨⟨(R Z649 u79 79),Z4938,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R Z1579 u63 63),(R (R (R Z5737 u63 63) u112 112) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2455,Z6980,Z2455,Z2455⟩,⟨Z3665,Z7799,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4084,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z972 28),(R Z5165 u112 112),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1871,Z6151,Z1871,Z1871⟩,⟨Z2757,(R Z7263 u75 75),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z326 71),Z4600,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1123 u82 82) u94 94),(R (R Z5309 u63 63) u127 127),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R u36 Z2041 36),Z6767,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u124 (R u121 Z3047 121) 124),Z7469,(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩⟩,⟨⟨Z496,(R (R Z4825 u63 63) u127 127),Z496,Z496⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5488 u112 112),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2249,(R Z6887 u82 82),Z2249,Z2249⟩,⟨Z3491,Z7659,Z3491,Z3491⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4970,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u1 Z1663 1),(R (R Z5760 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2542 121),(R (R Z7039 u75 75) u82 82),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3733,Z7827,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z184,Z4220,Z184,Z184⟩,⟨(R u28 Z988 28),(R Z5201 u112 112),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1919,Z6507,Z1919,Z1919⟩,⟨(R u62 Z2789 62),(R Z7289 u75 75),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4684 u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1158 71),(R Z5370 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2117 121),(R Z6802 u82 82),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 Z3192 62),(R Z7518 u82 82),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u28 Z552 28),(R (R Z4875 u63 63) u127 127),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5546,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2316,(R Z6909 u75 75),Z2316,Z2316⟩,⟨Z3531,Z7714,Z3531,Z3531⟩⟩,⟨⟨(R u32 Z774 32),Z5023,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u36 Z1726 36),(R Z5783 u120 120),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R (R Z2610 u82 82) u122 122),Z7075,(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3861,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z877,Z5065,Z877,Z877⟩,⟨Z1808,(R (R (R Z5822 u63 63) u112 112) u127 127),Z1808,Z1808⟩,⟨Z2655,Z7154,Z2655,Z2655⟩⟩,⟨⟨Z269,Z4334,Z269,Z269⟩,⟨Z1050,Z5268,Z1050,Z1050⟩,⟨(R Z1973 u118 118),Z6701,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2888,(R Z7398 u82 82),Z2888,Z2888⟩⟩,⟨⟨(R Z436 u75 75),(R Z4748 u120 120),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1220,(R (R Z5400 u112 112) u120 120),Z1220,Z1220⟩,⟨(R (R Z2185 u110 110) u122 122),Z6852,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3384,Z7586,Z3384,Z3384⟩⟩,⟨⟨Z599,Z4913,Z599,Z599⟩,⟨(R u62 (R u32 Z1504 32) 62),(R (R Z5716 u63 63) u127 127),(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨Z2401,Z6940,Z2401,Z2401⟩,⟨Z3619,Z7781,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4012,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z948,(R Z5141 u112 112),Z948,Z948⟩,⟨(R u36 Z1829 36),(R (R Z5859 u63 63) u127 127),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u36 Z2682 36),(R Z7218 u75 75),(R u36 Z2682 36),(R u36 Z2682 36)⟩⟩,⟨⟨(R u7 Z308 7),Z4536,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1078,(R Z5292 u112 112),Z1078,Z1078⟩,⟨(R u71 Z2010 71),(R Z6749 u75 75),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2957 121),Z7443,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z481,(R (R Z4783 u63 63) u127 127),Z481,Z481⟩,⟨(R u121 Z1276 121),Z5464,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2226,Z6871,Z2226,Z2226⟩,⟨Z3447,Z7630,Z3447,Z3447⟩⟩,⟨⟨Z653,Z4946,Z653,Z653⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R Z5742 u63 63) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨Z2472,Z6990,Z2472,Z2472⟩,⟨Z3675,Z7808,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4128,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z976,(R Z5173 u112 112),Z976,Z976⟩,⟨Z1894,Z6331,Z1894,Z1894⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7267 u75 75),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4624 u112 112),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),(R Z5320 u112 112),(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z6785,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨(R u121 Z3060 121),(R Z7489 u82 82),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z503,Z4854,Z503,Z503⟩,⟨(R u28 Z1346 28),Z5494,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u36 Z2257 36),Z6892,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3501,Z7681,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z707 7),Z5004,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1692 65),Z5764,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2550 121),Z7056,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3757,Z7831,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),(R (R Z4252 u63 63) u127 127),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1003,(R (R Z5207 u63 63) u127 127),Z1003,Z1003⟩,⟨Z1923,Z6521,Z1923,Z1923⟩,⟨Z2826,Z7299,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4706 u63 63) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1167 71),(R Z5375 u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2125 121),Z6809,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3319,(R Z7534 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R u28 Z556 28),(R Z4885 u112 112),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u32 (R u28 Z1406 28) 32),(R Z5559 u112 112),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2336,(R Z6913 u75 75),Z2336,Z2336⟩,⟨Z3550,Z7726,Z3550,Z3550⟩⟩,⟨⟨(R (R Z805 u79 79) u96 96),(R Z5037 u112 112),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨Z1746,Z5792,Z1746,Z1746⟩,⟨Z2619,Z7080,Z2619,Z2619⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z885,(R Z5070 u120 120),Z885,Z885⟩,⟨(R Z1816 u100 100),(R (R (R Z5836 u63 63) u120 120) u127 127),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2660,(R Z7173 u75 75),Z2660,Z2660⟩⟩,⟨⟨Z289,(R (R Z4367 u63 63) u127 127),Z289,Z289⟩,⟨Z1056,Z5272,Z1056,Z1056⟩,⟨Z1977,Z6716,Z1977,Z1977⟩,⟨(R Z2902 u64 64),(R Z7408 u82 82),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z456,(R Z4761 u112 112),Z456,Z456⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5405 u120 120),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2189,Z6856,Z2189,Z2189⟩,⟨Z3390,Z7602,Z3390,Z3390⟩⟩,⟨⟨Z621,(R (R Z4920 u63 63) u127 127),Z621,Z621⟩,⟨(R u62 (R u32 Z1513 32) 62),(R Z5725 u112 112),(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,⟨Z2412,(R Z6952 u82 82),Z2412,Z2412⟩,⟨Z3647,Z7789,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4036,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z958,(R Z5150 u112 112),Z958,Z958⟩,⟨(R u36 Z1833 36),(R (R (R Z5867 u63 63) u120 120) u127 127),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u124 Z2701 124),(R Z7225 u75 75),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4552 u63 63) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1087,(R (R (R Z5297 u63 63) u112 112) u127 127),Z1087,Z1087⟩,⟨(R u71 Z2018 71),(R Z6757 u75 75),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7457,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z485,(R Z4792 u112 112),Z485,Z485⟩,⟨Z1282,(R Z5474 u112 112),Z1282,Z1282⟩,⟨(R Z2238 u75 75),Z6878,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3454,Z7639,Z3454,Z3454⟩⟩,⟨⟨Z675,Z4952,Z675,Z675⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z5747 u120 120),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R Z2480 u64 64),Z7006,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3710,Z7813,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4168,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z980,(R (R Z5186 u63 63) u127 127),Z980,Z980⟩,⟨Z1899,Z6341,Z1899,Z1899⟩,⟨(R Z2771 u125 125),(R Z7275 u75 75),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4648 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1137 7),(R Z5333 u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z6790,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R u128 (R u124 Z3114 124) 128),(R Z7503 u82 82),(R u128 (R u124 Z3114 124) 128),(R u128 (R u124 Z3114 124) 128)⟩⟩,⟨⟨Z518,Z4860,Z518,Z518⟩,⟨Z1358,(R (R Z5502 u63 63) u127 127),Z1358,Z1358⟩,⟨(R u124 Z2278 124),Z6896,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3517,Z7701,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z716 7),Z5012,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1700 65),(R Z5770 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2581,Z7062,Z2581,Z2581⟩,⟨Z3762,Z7839,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4280,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1018 u82 82) u92 92),Z5229,(R (R Z1018 u82 82) u92 92),(R (R Z1018 u82 82) u92 92)⟩,⟨Z1931,Z6603,Z1931,Z1931⟩,⟨(R Z2850 u63 63),Z7303,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4718 u63 63) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1174 71),(R (R Z5381 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2136,Z6817,Z2136,Z2136⟩,⟨Z3326,(R Z7544 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u28 Z563 28),(R Z4891 u120 120),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1447,(R (R Z5576 u63 63) u127 127),Z1447,Z1447⟩,⟨(R (R Z2345 u110 110) u125 125),Z6921,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3570,Z7769,Z3570,Z3570⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),Z5043,(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨Z1758,(R Z5797 u112 112),Z1758,Z1758⟩,⟨Z2634,(R Z7092 u82 82),Z2634,Z2634⟩,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3829,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R Z5051 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1764 u100 100),(R Z5808 u120 120),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2644,Z7124,Z2644,Z2644⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4300,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1032,Z5258,Z1032,Z1032⟩,⟨Z1950,Z6639,Z1950,Z1950⟩,⟨(R (R Z2873 u120 120) u127 127),Z7328,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z392 1),Z4735,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1195,(R Z5387 u120 120),Z1195,Z1195⟩,⟨Z2161,Z6831,Z2161,Z2161⟩,⟨Z3353,(R Z7561 u82 82),Z3353,Z3353⟩⟩,⟨⟨Z587,(R Z4898 u120 120),Z587,Z587⟩,⟨Z1485,Z5708,Z1485,Z1485⟩,⟨(R u62 Z2358 62),Z6927,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3610,Z7774,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3879,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z940,(R Z5085 u120 120),Z940,Z940⟩,⟨(R u36 Z1822 36),(R (R Z5844 u112 112) u120 120),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2665,(R Z7197 u75 75),Z2665,Z2665⟩⟩,⟨⟨Z294,(R Z4412 u120 120),Z294,Z294⟩,⟨Z1070,Z5281,Z1070,Z1070⟩,⟨(R u7 Z1990 7),Z6725,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2944 57),Z7416,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z470,Z4768,Z470,Z470⟩,⟨(R u57 Z1242 57),(R (R Z5414 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2207,Z6863,Z2207,Z2207⟩,⟨Z3427,Z7613,Z3427,Z3427⟩⟩,⟨⟨Z644,Z4932,Z644,Z644⟩,⟨(R u62 Z1520 62),(R Z5733 u112 112),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R (R Z2451 u79 79) u112 112) u127 127),Z6973,(R (R (R Z2451 u79 79) u112 112) u127 127),(R (R (R Z2451 u79 79) u112 112) u127 127)⟩,⟨Z3658,Z7794,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4060,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z969,Z5160,Z969,Z969⟩,⟨(R u36 Z1838 36),Z6067,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2740,(R Z7258 u75 75),Z2740,Z2740⟩⟩,⟨⟨(R u71 Z321 71),(R Z4580 u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1101,(R Z5304 u120 120),Z1101,Z1101⟩,⟨Z2024,(R Z6762 u75 75),Z2024,Z2024⟩,⟨(R u57 Z3033 57),Z7463,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z490,(R Z4806 u112 112),Z490,Z490⟩,⟨(R u28 Z1302 28),(R Z5481 u112 112),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2243,(R Z6884 u75 75),Z2243,Z2243⟩,⟨Z3470,Z7656,Z3470,Z3470⟩⟩,⟨⟨Z680,(R (R Z4965 u63 63) u127 127),Z680,Z680⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5755,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R u121 Z2535 121),Z7031,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3718,Z7823,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4188 u63 63) u127 127),Z162,Z162⟩,⟨(R u28 Z985 28),Z5198,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1908,(R Z6387 u82 82),Z1908,Z1908⟩,⟨(R u62 Z2783 62),(R Z7284 u75 75),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4672 u63 63) u112 112) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1146 7),(R Z5366 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2095 57),(R Z6798 u82 82),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 Z3181 62),(R Z7514 u82 82),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u28 Z549 28),(R Z4865 u120 120),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R (R Z1390 u75 75) u92 92),Z5543,(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨Z2299,(R (R Z6903 u75 75) u82 82),Z2299,Z2299⟩,⟨Z3527,Z7708,Z3527,Z3527⟩⟩,⟨⟨(R u7 Z725 7),Z5017,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1712,Z5779,Z1712,Z1712⟩,⟨Z2589,Z7070,Z2589,Z2589⟩,⟨Z3780,Z7848,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3835,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z856 65),Z5058,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1802,(R Z5818 u112 112),Z1802,Z1802⟩,⟨Z2648,Z7146,Z2648,Z2648⟩⟩,⟨⟨Z265,(R (R Z4312 u63 63) u127 127),Z265,Z265⟩,⟨Z1046,Z5264,Z1046,Z1046⟩,⟨Z1963,Z6683,Z1963,Z1963⟩,⟨(R Z2877 u127 127),Z7373,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u65 Z422 65),Z4743,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1201,(R (R Z5396 u63 63) u127 127),Z1201,Z1201⟩,⟨Z2171,Z6848,Z2171,Z2171⟩,⟨Z3373,Z7577,Z3373,Z3373⟩⟩,⟨⟨(R (R Z596 u75 75) u92 92),Z4905,(R (R Z596 u75 75) u92 92),(R (R Z596 u75 75) u92 92)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5712,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u62 Z2365 62),Z6937,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3615,Z7778,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3984,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z944,(R Z5095 u112 112),Z944,Z944⟩,⟨(R u36 Z1826 36),(R (R (R (R Z5851 u63 63) u112 112) u120 120) u127 127),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u36 Z2672 36),(R (R Z7203 u75 75) u82 82),(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨(R u7 Z304 7),Z4524,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1075,Z5286,Z1075,Z1075⟩,⟨(R u7 Z1996 7),Z6732,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2948 57),Z7437,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z478,Z4778,Z478,Z478⟩,⟨(R u121 Z1270 121),Z5458,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2220,Z6867,Z2220,Z2220⟩,⟨Z3443,Z7622,Z3443,Z3443⟩⟩,⟨⟨Z650,Z4942,Z650,Z650⟩,⟨Z1590,Z5738,Z1590,Z1590⟩,⟨Z2459,Z6983,Z2459,Z2459⟩,⟨Z3666,Z7801,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4096 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z973,(R Z5169 u120 120),Z973,Z973⟩,⟨Z1879,(R Z6295 u82 82),Z1879,Z1879⟩,⟨Z2758,(R Z7264 u75 75),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z328 71),(R Z4612 u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z5311 u63 63) u120 120) u127 127),(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,⟨(R u36 Z2042 36),Z6772,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u124 (R u121 Z3048 121) 124),Z7470,(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩⟩,⟨⟨Z497,Z4849,Z497,Z497⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),(R Z5489 u112 112),(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,⟨(R u36 Z2251 36),Z6888,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3495,Z7667,Z3495,Z3495⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4976 u120 120),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u1 Z1666 1),(R Z5761 u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2544 121),(R Z7044 u75 75),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3735,Z7828,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z188,Z4232,Z188,Z188⟩,⟨Z989,Z5202,Z989,Z989⟩,⟨Z1920,Z6515,Z1920,Z1920⟩,⟨(R u62 Z2790 62),Z7294,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4690 u63 63) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1161 71),(R (R Z5372 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2119 121),(R Z6803 u82 82),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z3193 62),(R Z7519 u82 82),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z553,(R (R Z4882 u63 63) u127 127),Z553,Z553⟩,⟨(R u32 (R u28 Z1399 28) 32),(R (R Z5550 u63 63) u127 127),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2318,(R Z6910 u75 75),Z2318,Z2318⟩,⟨Z3534,Z7716,Z3534,Z3534⟩⟩,⟨⟨(R u32 Z777 32),(R Z5029 u112 112),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1729,(R (R Z5785 u63 63) u127 127),Z1729,Z1729⟩,⟨(R (R (R Z2611 u82 82) u118 118) u122 122),Z7076,(R (R (R Z2611 u82 82) u118 118) u122 122),(R (R (R Z2611 u82 82) u118 118) u122 122)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z879,(R Z5066 u112 112),Z879,Z879⟩,⟨(R Z1813 u100 100),(R (R Z5827 u63 63) u127 127),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2657,Z7158,Z2657,Z2657⟩⟩,⟨⟨Z270,(R Z4342 u112 112),Z270,Z270⟩,⟨Z1051,Z5269,Z1051,Z1051⟩,⟨(R (R Z1974 u110 110) u118 118),Z6713,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2897,(R Z7400 u82 82),Z2897,Z2897⟩⟩,⟨⟨Z440,(R (R Z4750 u63 63) u127 127),Z440,Z440⟩,⟨(R Z1229 u96 96),(R (R (R Z5402 u63 63) u112 112) u127 127),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2186 u122 122),Z6853,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3385,Z7597,Z3385,Z3385⟩⟩,⟨⟨Z609,(R Z4914 u112 112),Z609,Z609⟩,⟨(R u62 Z1507 62),(R Z5718 u112 112),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2402,Z6941,Z2402,Z2402⟩,⟨Z3620,Z7785,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4022 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z950,(R (R Z5147 u63 63) u127 127),Z950,Z950⟩,⟨(R u36 Z1830 36),(R (R (R Z5861 u63 63) u120 120) u127 127),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u36 Z2685 36),(R Z7220 u75 75),(R u36 Z2685 36),(R u36 Z2685 36)⟩⟩,⟨⟨(R u7 Z309 7),Z4540,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1079,(R Z5293 u112 112),Z1079,Z1079⟩,⟨(R u71 Z2012 71),(R Z6751 u75 75),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2961 121),Z7453,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z482,Z4789,Z482,Z482⟩,⟨(R u121 Z1277 121),(R Z5466 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2232,Z6874,Z2232,Z2232⟩,⟨Z3449,Z7631,Z3449,Z3449⟩⟩,⟨⟨Z654,Z4947,Z654,Z654⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),Z5743,(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨(R Z2475 u64 64),Z7001,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3677,Z7809,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4130,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z977,(R (R Z5175 u112 112) u120 120),Z977,Z977⟩,⟨Z1895,Z6333,Z1895,Z1895⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7270 u75 75),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z334,Z4636,Z334,Z334⟩,⟨Z1129,Z5321,Z1129,Z1129⟩,⟨(R (R Z2078 u100 100) u112 112),Z6786,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u128 (R u124 Z3102 124) 128),(R Z7490 u82 82),(R u128 (R u124 Z3102 124) 128),(R u128 (R u124 Z3102 124) 128)⟩⟩,⟨⟨Z514,(R Z4856 u120 120),Z514,Z514⟩,⟨(R u28 Z1347 28),(R Z5496 u120 120),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u36 Z2260 36),Z6893,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3503,Z7697,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z710 7),(R Z5005 u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1694 65),(R (R Z5767 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2551 121),Z7059,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3758,Z7832,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z192 u100 100),Z4260,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1006,(R Z5219 u120 120),Z1006,Z1006⟩,⟨Z1924,Z6525,Z1924,Z1924⟩,⟨Z2838,Z7300,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4707 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1169 71),Z5376,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2126 121),Z6814,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3321,(R Z7535 u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u28 Z558 28),(R (R Z4886 u112 112) u120 120),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u28 Z1408 28),(R (R Z5565 u63 63) u127 127),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2339,(R Z6918 u82 82),Z2339,Z2339⟩,⟨Z3566,Z7727,Z3566,Z3566⟩⟩,⟨⟨(R (R Z806 u79 79) u112 112),(R (R Z5039 u112 112) u120 120),(R (R Z806 u79 79) u112 112),(R (R Z806 u79 79) u112 112)⟩,⟨Z1755,(R Z5793 u120 120),Z1755,Z1755⟩,⟨Z2620,(R Z7084 u82 82),Z2620,Z2620⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z887,(R (R Z5072 u63 63) u127 127),Z887,Z887⟩,⟨Z1817,(R Z5839 u112 112),Z1817,Z1817⟩,⟨Z2661,(R Z7179 u75 75),Z2661,Z2661⟩⟩,⟨⟨Z290,(R (R Z4368 u63 63) u127 127),Z290,Z290⟩,⟨Z1058,(R Z5274 u120 120),Z1058,Z1058⟩,⟨(R u7 Z1981 7),(R Z6717 u82 82),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2904 u64 64),(R Z7409 u82 82),(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z459,Z4762,Z459,Z459⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5407 u63 63) u127 127),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2190,Z6857,Z2190,Z2190⟩,⟨Z3413,Z7603,Z3413,Z3413⟩⟩,⟨⟨Z625,Z4921,Z625,Z625⟩,⟨(R u62 (R u32 Z1515 32) 62),Z5726,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨Z2423,(R Z6955 u82 82),Z2423,Z2423⟩,⟨Z3649,Z7790,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4038 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z964,(R Z5154 u120 120),Z964,Z964⟩,⟨(R u36 Z1834 36),(R (R (R Z5870 u63 63) u120 120) u127 127),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u124 Z2707 124),(R Z7227 u75 75),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u7 Z316 7),Z4556,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1088,Z5299,Z1088,Z1088⟩,⟨(R u71 Z2019 71),(R Z6758 u75 75),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7458,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z486,Z4793,Z486,Z486⟩,⟨Z1288,Z5475,Z1288,Z1288⟩,⟨(R Z2239 u75 75),Z6879,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3455,Z7641,Z3455,Z3455⟩⟩,⟨⟨Z676,Z4955,Z676,Z676⟩,⟨(R u32 (R u28 Z1612 28) 32),(R (R Z5749 u63 63) u127 127),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2507,Z7012,Z2507,Z2507⟩,⟨Z3712,Z7814,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4172,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z981 28),(R Z5187 u120 120),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1900,Z6345,Z1900,Z1900⟩,⟨(R u62 Z2774 62),(R Z7276 u75 75),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4652 u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1139 7),(R Z5337 u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z6791,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨(R u124 (R (R Z3121 u92 92) u122 122) 124),(R Z7505 u82 82),(R u124 (R (R Z3121 u92 92) u122 122) 124),(R u124 (R (R Z3121 u92 92) u122 122) 124)⟩⟩,⟨⟨Z519,(R Z4861 u112 112),Z519,Z519⟩,⟨Z1378,(R (R Z5505 u63 63) u127 127),Z1378,Z1378⟩,⟨(R u124 Z2284 124),Z6897,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3519,Z7702,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z719 7),Z5013,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1701 65),(R (R Z5771 u112 112) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2582,Z7063,Z2582,Z2582⟩,⟨Z3763,Z7841,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4284,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1019 u82 82),Z5230,(R Z1019 u82 82),(R Z1019 u82 82)⟩,⟨Z1937,Z6611,Z1937,Z1937⟩,⟨(R Z2851 u63 63),(R Z7308 u82 82),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4720 u63 63) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1175 71),Z5382,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2145,Z6818,Z2145,Z2145⟩,⟨Z3335,(R Z7547 u82 82),Z3335,Z3335⟩⟩,⟨⟨(R u28 Z565 28),(R (R Z4893 u63 63) u127 127),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1461,(R Z5578 u120 120),Z1461,Z1461⟩,⟨(R (R Z2346 u110 110) u125 125),Z6923,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3582,Z7770,Z3582,Z3582⟩⟩,⟨⟨Z811,(R Z5044 u120 120),Z811,Z811⟩,⟨(R Z1759 u100 100),(R Z5798 u112 112),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2637,(R Z7093 u82 82),Z2637,Z2637⟩,Z3825⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30478 ok30478)
